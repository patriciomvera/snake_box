import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s37133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 10773132750418941878276) (lf 9298276029010826690656) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 35738221944865) (lf 8117234003248553295886) (lf 35738221944865) (lf 35738221944865)) (node (lf 110621361578709332567638062) (lf 8707709976285125509168) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 114909770817677) (lf 702645114417414168) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992677) (lf 990876586591281178) (lf 12684992677) (lf 12684992677)) (node (lf 132506252353743) (lf 8707908115977032499214) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056419) (lf 8781695135152958406748) (lf 2056419) (lf 2056419))) (node (node (lf 102814874558611) (lf 8855139800492854706200) (lf 102814874558611) (lf 102814874558611)) (node (lf 434227) (lf 1153057306910392380) (lf 434227) (lf 434227)) (node (lf 105785658228184424664186958) (lf 8707583863400931000346) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153060608667254972)) (node (node (lf 86441664369572614550798358) (lf 8855220868584682405918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 8117261023746805940236) (lf 1548349) (lf 1548349)) (node (lf 1941737) (lf 8191201133424225517600) (lf 1941737) (lf 1941737)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1112485874379390988) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 6051252710184853962766) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202605) (lf 8781650074967428808752) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161240211) (lf 810734804009386014) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 1112503467907874848) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 6936696429023057936404) (lf 14832787605) (lf 14832787605)) (lf 2039929)) (node (node (lf 33537051025421) (lf 7084261378811794538524) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996881045) (lf 1153057308252569680) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843297) (lf 8707655920994969059354) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 122608365592719) (lf 8855247897879028072492) (lf 122608365592719) (lf 122608365592719)) (node (lf 33538661785629) (lf 6493992581253686394892) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121032807) (lf 8707863089876363362336) (lf 8121032807) (lf 8121032807)) (lf 3244315))) (node (node (node (lf 1206988891270258698) (lf 3391859) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15637749925) (lf 806225706689396750) (lf 15637749925) (lf 15637749925)) (node (lf 15436792014) (lf 8707601871202370748430) (lf 15436792014) (lf 15436792014)) (node (lf 70926084153393) (lf 8707854098070271393852) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339658901) (lf 1135001673762045996) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226767) (lf 999889283538378788) (lf 12819226767) (lf 12819226767)) (node (lf 1794139) (lf 8117360107336654782484) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 121506840682651) (lf 9150359765465805717532) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 1071984262045827123) (lf 2023615) (lf 2023615)) (node (lf 70925010313249) (lf 8560280126788628873242) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 88521357631633) (lf 7084387492795500675124) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557073053) (lf 9445525676248111906828) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 7674692301558441803812) (lf 8255283307) (lf 8255283307)) (lf 3178801))) (node (node (node (lf 113260302041231) (lf 3539327) (lf 113260302041231) (lf 113260302041231)) (node (lf 128655344124066) (lf 1112485874916261908) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 9445579720543152078862) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 9445723872015111913552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954929301) (lf 1080981567977685078) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333678120) (lf 1153019922709741616) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1810525) (lf 8781587009179482718228) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 121508719730829) (lf 9150548916650155622428) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 8559928838321111941132) (lf 12416524441) (lf 12416524441)) (node (lf 1013431976714698912) (lf 8117306070738196004896) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141303956250849)) (node (node (lf 8264866511433774596240) (lf 8855446067257749012544) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228341791) (lf 8707854071681992327180) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 8781641061171104284708) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522875)))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 9372063014101892137072) (lf 11611185315) (lf 11611185315)) (node (lf 70922862469153) (lf 8781316789903305113614) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192058031) (lf 8191291214212866113584) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 711654512695427100) (lf 14027202705) (lf 14027202705)) (node (lf 15906349229) (lf 1062947928685772826) (lf 15906349229) (lf 15906349229)) (node (lf 131956429430990) (lf 9445795893325266255886) (lf 131956429430990) (lf 131956429430990)) (node (lf 1728691) (lf 9445804943405474496604) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 8855211858086892765208) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482931) (lf 1112510068198965328) (lf 1482931) (lf 1482931)) (node (lf 123710025195735) (lf 7674584209669826576410) (lf 123710025195735) (lf 123710025195735)) (lf 115457138711704186634616894)) (node (node (lf 122606352326811) (lf 9150593953745941037086) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 8781343810401557757964) (lf 68723839311931) (lf 68723839311931)) (node (lf 129757943185572) (lf 8117504229121800667168) (lf 129757943185572) (lf 129757943185572)) (lf 3211535))) (node (node (node (lf 11342651537) (lf 3178861) (lf 11342651537) (lf 11342651537)) (node (lf 57728186064937) (lf 1112503466565697548) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197695649) (lf 8117288046444081840142) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856913489) (lf 9445777897618454413360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83417800140907063963435012) (lf 1080950781652107294) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 999887084515123232) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 8781370836397368541204) (lf 1761367) (lf 1761367)) (lf 140754200477928)) (node (node (lf 33537319477269) (lf 6420223628153316507676) (lf 33537319477269) (lf 33537319477269)) (node (lf 846776247694688404) (lf 1071977664975962163) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690051105) (lf 8117414153830718210074) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 8191210140627843104910) (lf 8855274919476792344620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95507501207548606221221916) (lf 8191093036038052151308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8121032745) (lf 8781695102167609573408) (lf 8121032745) (lf 8121032745)) (lf 3490079))) (node (node (node (lf 11543904397) (lf 3424633) (lf 11543904397) (lf 11543904397)) (node (lf 15637881001) (lf 936847138313863182) (lf 15637881001) (lf 15637881001)) (node (lf 876623) (lf 8117360104038119899150) (lf 876623) (lf 876623)) (node (lf 132507192107217) (lf 8707863105269526151228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 810733705035423890) (lf 837768496401563700) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131404458745999) (lf 1112519960850972708) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 8781442893991406600212) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 103914386186381) (lf 8855220867485170778140) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515577) (lf 1153052355081388083) (lf 1515577) (lf 1515577)) (node (lf 70925010214945) (lf 8560289133987883630618) (lf 70925010214945) (lf 70925010214945)) (lf 70926621089857)) (node (node (lf 106113677910161) (lf 9298023803242437673012) (lf 106113677910161) (lf 106113677910161)) (node (lf 7084401006900703232156) (lf 8560136003903971360780) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941739) (lf 8707709969688055742500) (lf 1941739) (lf 1941739)) (lf 3326257))) (node (node (node (lf 9731956877) (lf 1080947480969371672) (lf 9731956877) (lf 9731956877)) (node (lf 59926672416805) (lf 1071938082557026324) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 8707800029585975410702) (lf 14966989007) (lf 14966989007)) (node (lf 132506789224625) (lf 9445732879214366670928) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715631349909) (lf 1144037460319125600) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783057) (lf 936852084572684348) (lf 106114751783057) (lf 106114751783057)) (node (lf 12839492374438441861148) (lf 8781641052375011262484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224768189)) (node (node (lf 8117414157133615939724) (lf 9150666010240467468316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (node (lf 1153045214430625952) (lf 8781388857392947822624) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482770506747171569856)) (node (node (lf 8265006124671490523280) (lf 9150666030031676768320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 8707863078881247084556) (lf 12953575599) (lf 12953575599)) (node (lf 16980517101) (lf 8781650068370359042084) (lf 16980517101) (lf 16980517101)) (lf 3375425)))) (node (node (node (node (lf 548871) (lf 3195229) (lf 548871) (lf 548871)) (node (lf 810742502202319010) (lf 806222408020246540) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115691421873) (lf 6493947546356924235790) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773452463) (lf 9445669811227397324848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 810733704497758236) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 1112519960179884058) (lf 103915728511117) (lf 103915728511117)) (node (lf 12470404365078690807826) (lf 6493947549655459119124) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389566517) (lf 8781713150650979549278) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 1062963868517138483) (lf 1482805) (lf 1482805)) (node (lf 140202833862863) (lf 8707601877799440515098) (lf 140202833862863) (lf 140202833862863)) (lf 141304358985919)) (node (node (lf 122606352326799) (lf 8855211866882985787432) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 6936696424625011425292) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777063) (lf 8781587015776552484896) (lf 131407277777063) (lf 131407277777063)) (lf 3178773))) (node (node (node (lf 1376408) (lf 3309933) (lf 1376408) (lf 1376408)) (node (lf 11342766245) (lf 1112511163147206668) (lf 11342766245) (lf 11342766245)) (node (lf 9445602264933595480224) (lf 8781370833098833657870) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856716849) (lf 8117504244514963456060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931262867980292) (lf 783718703803252776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702671) (lf 1112518861070893088) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553951382) (lf 8117306064141126238228) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315186360)) (node (node (lf 51131384602653) (lf 8855193845887406506012) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 1153057309057876060) (lf 1515687) (lf 1515687)) (node (lf 70925010329681) (lf 8781496940485470027802) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345)) (node (node (lf 35736342749213) (lf 8855401020266358947884) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 9445471633052583362572) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638257833) (lf 6936768495413189017636) (lf 15638257833) (lf 15638257833)) (lf 3277089))) (node (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15772016813) (lf 1062947927880466446) (lf 15772016813) (lf 15772016813)) (node (lf 1794255) (lf 8781442890692871716878) (lf 1794255) (lf 1794255)) (node (lf 132507192074417) (lf 9445777904215524180028) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546515) (lf 864793392700719162) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 936845487502917680) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846135515) (lf 8191201126827155750932) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026)) (node (node (lf 103914654638229) (lf 7084387479601361141788) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543145) (lf 5682236762817187397644) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490641) (lf 8781695098869074690074) (lf 141302345490641) (lf 141302345490641)) (lf 116061638501487749844697152)) (node (node (lf 123705863938201) (lf 9150666023434607001652) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298010295745849426076) (lf 8117504218126684389388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1925347) (lf 8191291207615796346916) (lf 1925347) (lf 1925347)) (lf 3522869))) (node (node (node (lf 10805715087) (lf 1080950779504255006) (lf 10805715087) (lf 10805715087)) (node (lf 33538124849165) (lf 720660606197432346) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 8560280120191559106574) (lf 1958095) (lf 1958095)) (node (lf 8892402629997261095088) (lf 8781713142954398154832) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 1135043455203901560) (lf 1269787) (lf 1269787)) (node (lf 132503030800529) (lf 999902483382517820) (lf 132503030800529) (lf 132503030800529)) (node (lf 16980353243) (lf 9445795896623801139220) (lf 16980353243) (lf 16980353243)) (lf 141304224653533)) (node (node (lf 18144022454287) (lf 7084306415907579953182) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 8117234002149041668108) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 8117360113933724549152) (lf 15772475619) (lf 15772475619)) (lf 3162371)) (node (node (lf 1368227) (lf 9372062987713613070400) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 8781695091172493295628) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399415980) (lf 9445777891021384646692) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375433)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 806232303625043980) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 8191048001141289992206) (lf 141300197744801) (lf 141300197744801)) (node (lf 9372026984762097385646) (lf 8781641067768174051376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403094675) (lf 1134992877669023772) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884133) (lf 1112485875721568288) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 8707556838504631844884) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 9445795942803289505896) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521691) (lf 9298239960631389061144) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025198314593337364) (lf 1071971072536854608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9371954918371161194702) (lf 7674638252865355120666) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 105014032031887) (lf 9298239969427482083368) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 8560009903114404757516) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 8707854082677108604960) (lf 16040911015) (lf 16040911015)) (lf 3293461))) (node (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 101716705222821) (lf 1071955127001006092) (lf 101716705222821) (lf 101716705222821)) (node (lf 811075) (lf 7674584203072756809742) (lf 811075) (lf 811075)) (node (lf 70926084186193) (lf 8781587031169715273788) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268876947) (lf 810742500590780460) (lf 10268876947) (lf 10268876947)) (node (lf 131404458762415) (lf 1112485875990003748) (lf 131404458762415) (lf 131404458762415)) (node (lf 991329) (lf 8781388850795878055956) (lf 991329) (lf 991329)) (lf 8523833451)) (node (node (lf 51131384569869) (lf 6862963500321660567580) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466535) (lf 1071978769118249054) (lf 1466535) (lf 1466535)) (node (lf 8657838173) (lf 8560226083593100328986) (lf 8657838173) (lf 8657838173)) (lf 70927023743073)) (node (node (lf 10625756967207516225564) (lf 8855247898978539700270) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021037) (lf 8191147079233580695564) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117024664621465768) (lf 8560081973902582349860) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3227941))) (node (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102266259734690) (lf 1112519959374577678) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695823) (lf 8191201123528620867598) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 8191345275000580702288) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 1080969473349779520) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 1112518862144634928) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070875) (lf 8117504222524730900500) (lf 14967070875) (lf 14967070875)) (lf 70926889492541)) (node (node (lf 121508719763613) (lf 8265006121918684200988) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 6936615359831718608908) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 9445804907121590779930) (lf 123709890896033) (lf 123709890896033)) (lf 141304358772929)) (node (node (lf 123705863905425) (lf 9298167921729048674362) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592303) (lf 8781587004781436207116) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478765) (lf 9445669804630327558180) (lf 68726792478765) (lf 68726792478765)) (lf 3522871))) (node (node (node (lf 10805715085) (lf 1080987063388209163) (lf 10805715085) (lf 10805715085)) (node (lf 11879686309) (lf 1112485875318915098) (lf 11879686309) (lf 11879686309)) (node (lf 16040714383) (lf 8560289127390813863950) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 8707863122861712195676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 6346382606463792283672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855301943827497320592) (lf 1071960072789655603) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16980353181) (lf 6936696432321592819738) (lf 16980353181) (lf 16980353181)) (lf 1153060609606910172)) (node (node (lf 52229017165839) (lf 8264916051025648255006) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 6051225687487578062860) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638225061) (lf 8781442900588476366880) (lf 15638225061) (lf 15638225061)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 9150666042126304673878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9445804899425009385484) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574767) (lf 7674692308155511570480) (lf 69826572574767) (lf 69826572574767)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 95119098552483) (lf 9372063005305799114848) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 8191020979543525720078) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332299202606) (lf 8781496952580097933360) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 114910844559501) (lf 774702708455473176) (lf 114910844559501) (lf 114910844559501)) (node (lf 11611185293) (lf 990890334647713818) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573265) (lf 8781695092272004923406) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056403) (lf 9445777921807710224476) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 8264852997332330070040) (lf 102815008776339) (lf 102815008776339)) (node (lf 483379) (lf 990906273405468723) (lf 483379) (lf 483379)) (node (lf 105784551419033653416149022) (lf 8781370839695903424538) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2089087)) (node (node (lf 88521357615255) (lf 8265006123018195828766) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 8191048000041778364428) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906709669) (lf 8707709967489032486944) (lf 15906709669) (lf 15906709669)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583082487970) (lf 846775145632071692) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 141300197728417) (lf 6493974567954688507918) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856946257) (lf 9445732861622180626480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 837756401773658142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 990879885126164512) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728661) (lf 7674566191972782178324) (lf 1728661) (lf 1728661)) (lf 8658034793)) (node (node (lf 51129237069837) (lf 8264852999531353325596) (lf 51129237069837) (lf 51129237069837)) (node (lf 846777897163571364) (lf 1112516666074136668) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510338141) (lf 8781442897289941483546) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 7010483411371519295630) (lf 9150395803058917769260) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 6936714439023520940044) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274537) (lf 8781650066171335786528) (lf 7047274537) (lf 7047274537)) (lf 3277083))) (node (node (node (lf 9887652997285959254020) (lf 3539315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416589993) (lf 806232303759261710) (lf 12416589993) (lf 12416589993)) (node (lf 860241) (lf 8781388847497343172622) (lf 860241) (lf 860241)) (node (lf 62129454063665) (lf 8781641074365243818044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537345173) (lf 1144008873016803372) (lf 10537345173) (lf 10537345173)) (node (lf 16040583343) (lf 1044933530847346724) (lf 16040583343) (lf 16040583343)) (node (lf 6376104027) (lf 8191147083631627206676) (lf 6376104027) (lf 6376104027)) (lf 16980599003)) (node (node (lf 86322065875085) (lf 9297933718055750565916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 1071986461069115443) (lf 1368215) (lf 1368215)) (node (lf 8657838161) (lf 8707854079378573721626) (lf 8657838161) (lf 8657838161)) (lf 70926889525345)) (node (node (lf 88521357598865) (lf 8264979113515059462196) (lf 88521357598865) (lf 88521357598865)) (node (lf 139101174472877) (lf 7674692288364302270476) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040960235) (lf 8117414159328276348964) (lf 16040960235) (lf 16040960235)) (lf 3211569))) (node (node (node (lf 113261375783055) (lf 3211649) (lf 113261375783055) (lf 113261375783055)) (node (lf 1417261) (lf 1112492471986126868) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 8117504219226196017166) (lf 6375989263) (lf 6375989263)) (node (lf 132507057660081) (lf 8560289163674697580624) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 1080987065535823968) (lf 10268893333) (lf 10268893333)) (node (lf 11216124835161333661736) (lf 1153057306105086000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725718605853) (lf 9445669795834234535956) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658288700)) (node (node (lf 6936696433977169445004) (lf 8855446047466539712540) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622825) (lf 8707502790911056789516) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 8191093047033168429088) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141303419248833)) (node (node (lf 8265006124671624773784) (lf 9150593972437638709312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 8781641047976964751372) (lf 8523341883) (lf 8523341883)) (node (lf 1639378441399517228) (lf 9445723847825856102436) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3277117)))) (node (node (node (node (lf 90119) (lf 3162451) (lf 90119) (lf 90119)) (node (lf 12148056227) (lf 9372081028500401651824) (lf 12148056227) (lf 12148056227)) (node (lf 96718788228421268288241712) (lf 9445399576558056931342) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735759) (lf 8560226095687728234544) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844690577) (lf 756690508969213980) (lf 114910844690577) (lf 114910844690577)) (node (lf 15906218125) (lf 1112518860668239898) (lf 15906218125) (lf 15906218125)) (node (lf 123159329751184) (lf 9445804900524521013262) (lf 123159329751184) (lf 123159329751184)) (node (lf 1126035161941164210) (lf 8707908159957497610334) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981886983952629915) (lf 8855220865286147522584) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532083) (lf 999913478498795600) (lf 1532083) (lf 1532083)) (node (lf 123710025195679) (lf 8117306067439661121562) (lf 123710025195679) (lf 123710025195679)) (lf 115457101795695841518534718)) (node (node (lf 88521357582479) (lf 9298167906335885885470) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 9445426597056309575692) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 8191291205416773091360) (lf 1892455) (lf 1892455)) (lf 3260687))) (node (node (node (lf 11275534480) (lf 3195245) (lf 11275534480) (lf 11275534480)) (node (lf 10920940896786378440740) (lf 990890333708189708) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 141300197630113) (lf 8191075022739054264334) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856913457) (lf 8781713125362212110384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182728842672787832836) (lf 1116979578671136798) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 61027123585039) (lf 1044933530578911264) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376054867) (lf 6493992585651732906004) (lf 6376054867) (lf 6376054867)) (lf 1153058410315186360)) (node (node (lf 51129505521685) (lf 7084306414808068325404) (lf 51129505521685) (lf 51129505521685)) (node (lf 93696104730989123072213014) (lf 1071977669606621276) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510338129) (lf 8191201130125690634266) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 8191210140627843072142) (lf 8265006130714777223212) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919687708) (lf 8560027917512914272268) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13282196226605860044840) (lf 8781713116566119088160) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178785))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 94568470151309) (lf 94568470151309)) (node (lf 8560118009301034123428) (lf 1112503466699915278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745539) (lf 8191147080333092323342) (lf 745539) (lf 745539)) (node (lf 132507192107185) (lf 8781650081564498575420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893331) (lf 864790094165835828) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 846775148047990832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8255135771) (lf 9445525680646158417940) (lf 8255135771) (lf 8255135771)) (lf 17114816699)) (node (node (lf 121506572230797) (lf 6862999529118679597084) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543157) (lf 1153052358504087662) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212113) (lf 8707863086577828479002) (lf 123710025212113) (lf 123710025212113)) (lf 70926620958785)) (node (node (lf 123705863954577) (lf 8855401024664405458996) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697964) (lf 8707709956493916209164) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 8781496945983028166692) (lf 16040943843) (lf 16040943843)) (lf 3375413))) (node (node (node (lf 88520417992845) (lf 774704902311346204) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538393350157) (lf 1071955127537877012) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 8781587005880947834894) (lf 16040730831) (lf 16040730831)) (node (lf 141303419117745) (lf 8707908152260916215888) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393365) (lf 1117024658647875696) (lf 12416393365) (lf 12416393365)) (node (lf 106114751766697) (lf 1112503469786923068) (lf 106114751766697) (lf 106114751766697)) (node (lf 1567320846287716380) (lf 8707863083279293595668) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 139105067180253)) (node (node (lf 8117414155484147122316) (lf 9298239962830412316700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11585104751533025091634) (lf 5903624713299868942348) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1892579) (lf 9445471644047699640352) (lf 1892579) (lf 1892579)) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 9298239982621621616704) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 8781650055176219508748) (lf 12953575583) (lf 12953575583)) (node (lf 16175177901) (lf 9445732855025110859812) (lf 16175177901) (lf 16175177901)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 1112467182681440268) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 6936669404126758780942) (lf 106115691421857) (lf 106115691421857)) (node (lf 9372026984762366017742) (lf 8191345257408394657840) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 837755302262030364) (lf 1812127763) (lf 1812127763)) (node (lf 130304812916909) (lf 1153057304628690970) (lf 130304812916909) (lf 130304812916909)) (node (lf 1761491) (lf 6936669407425293664276) (lf 1761491) (lf 1761491)) (node (lf 991351) (lf 9445795937305731367006) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 8855446045267516456984) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661720085) (lf 1062963869255565392) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245099679) (lf 8781388854094412939290) (lf 122610245099679) (lf 122610245099679)) (lf 141304358887647)) (node (node (lf 122608365609119) (lf 8855473075661373751336) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 7674566187574735667212) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 9445669802431304302624) (lf 15638257831) (lf 15638257831)) (lf 3195157))) (node (node (node (lf 11275534480) (lf 3342701) (lf 11275534480) (lf 11275534480)) (node (lf 11879653543) (lf 1062947927746248716) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933327044768) (lf 9445453619753585475598) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084186217) (lf 8191291220809935880252) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182836931263069331460) (lf 864783497096069160) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16040468655) (lf 1071944679626792992) (lf 16040468655) (lf 16040468655)) (node (lf 794711) (lf 8191093040436098662420) (lf 794711) (lf 794711)) (lf 2056315)) (node (node (lf 33537050976269) (lf 9150341751067296202780) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515671) (lf 1112516666208354398) (lf 1515671) (lf 1515671)) (node (lf 53332689952801) (lf 9445579727140221845530) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808625)) (node (node (lf 53330676293657) (lf 8855446056262632734764) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 6936768482219049484300) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789404841) (lf 7674638258362913259556) (lf 132506789404841) (lf 132506789404841)) (lf 3326241))) (node (node (node (lf 9961593097067773902854) (lf 3375485) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550774947) (lf 1112518859862933518) (lf 12550774947) (lf 12550774947)) (node (lf 1925327) (lf 9445525677347623534606) (lf 1925327) (lf 1925327)) (node (lf 141303419363537) (lf 8781713131959281877052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642899) (lf 1008908580776837178) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 1112503468981616688) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853147) (lf 8707709960891962720276) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 121506840682645) (lf 8264979100320919928860) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526453) (lf 5903597691702104670220) (lf 12953526453) (lf 12953526453)) (node (lf 123710025113761) (lf 9445777885523826507802) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002305)) (node (node (lf 106113677893777) (lf 9298239976024551850036) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808193998979228) (lf 8191291194421656813580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056427) (lf 8560226089090658467876) (lf 2056427) (lf 2056427)) (lf 3359031))) (node (node (node (lf 11879456911) (lf 1080958476085461003) (lf 11879456911) (lf 11879456911)) (node (lf 59927477723173) (lf 806232304564568090) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 8707854072781503954958) (lf 1695887) (lf 1695887)) (node (lf 9445818464107209818288) (lf 9445795929609149972560) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32437673631771) (lf 1144050654458658936) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607889) (lf 1112511166368432188) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853149) (lf 9445804903823055896596) (lf 14832853149) (lf 14832853149)) (lf 141304224653501)) (node (node (lf 52229017165851) (lf 8264898036627138740254) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001528627387) (lf 8707529812508821061644) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504007331) (lf 8191147090228696973344) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 15235080355) (lf 9372081002112122585152) (lf 15235080355) (lf 15235080355)) (node (lf 17114325179) (lf 9445777877827245113356) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999)) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1112477078286237708) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 8707556835206096961550) (lf 106115557171361) (lf 106115557171361)) (node (lf 9372022478413690945710) (lf 9445723854422925869104) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 1144000076923781148) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 1112492472791433248) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 8781343814799604269076) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 9445804950002544263272) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 6198817663272125448220) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916265447589) (lf 1071971068510322768) (lf 103916265447589) (lf 103916265447589)) (node (lf 8265145767599913156766) (lf 8117360110635189665818) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578693311)) (node (node (lf 122606218076303) (lf 6862999537914772619308) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221912093) (lf 8707583855704349605900) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870068535266394278) (lf 8781641058972081029152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326229))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 11879653541) (lf 1071933685114978316) (lf 11879653541) (lf 11879653541)) (node (lf 1753294) (lf 8117306060842591354894) (lf 1753294) (lf 1753294)) (node (lf 70926084186161) (lf 9445669817824467091516) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339626131) (lf 864785696119324716) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221903) (lf 936847139790258212) (lf 131403519221903) (lf 131403519221903)) (node (lf 794649) (lf 9445471637450629873684) (lf 794649) (lf 794649)) (lf 8523833435)) (node (node (lf 88521223397525) (lf 7084324429206577840156) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466519) (lf 1112519964743286878) (lf 1466519) (lf 1466519)) (node (lf 6510321697) (lf 8707800036183045177370) (lf 6510321697) (lf 6510321697)) (lf 70927023743041)) (node (node (lf 10625756967207516225560) (lf 8265006131814288850990) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021021) (lf 8560081960708442816524) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 8707655926492527198244) (lf 1925227) (lf 1925227)) (lf 3260709))) (node (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 128654538801314) (lf 1153019920428040206) (lf 128654538801314) (lf 128654538801314)) (node (lf 6376005711) (lf 8560136005003482988558) (lf 6376005711) (lf 6376005711)) (node (lf 132507057856721) (lf 8560280156475442823248) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 1116998270368809024) (lf 1677910037) (lf 1677910037)) (node (lf 11215908654132681343016) (lf 1071953475719815216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 8191291198819703324692) (lf 14698569883) (lf 14698569883)) (lf 70926889361469)) (node (node (lf 103914386137229) (lf 8855301932278463594524) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 7674485122781442850828) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474209) (lf 6493992592248802672672) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 9150666026733141884986) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 9445669791436188024844) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930605) (lf 8191345250811324891172) (lf 68727060930605) (lf 68727060930605)) (lf 3359035))) (node (node (node (lf 11879456909) (lf 1080987063388209219) (lf 11879456909) (lf 11879456909)) (node (lf 12685025453) (lf 1112492472388780058) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 8707863079980758712334) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 8781650099156684619868) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 6641530511643681980440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827497287824) (lf 1071960073394044988) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1135030266232520860) (lf 7674566195271317061658) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153060609606910140)) (node (node (lf 17044242358287) (lf 8855211861385427648542) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325083) (lf 6493947545257412608012) (lf 12819325083) (lf 12819325083)) (node (lf 1941731) (lf 9445525687243228184608) (lf 1941731) (lf 1941731)) (lf 3178765)) (node (node (lf 10773132750418941878306) (lf 9150666047623862812768) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1581121) (lf 6051198666989325418510) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 8117414165925346115632) (lf 69826438324271) (lf 69826438324271)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 9150666050922397696102) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567457) (lf 8559955861018387841038) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507192090855) (lf 9445579739234849751088) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879587985) (lf 864774701003046936) (lf 11879587985) (lf 11879587985)) (node (lf 15906218149) (lf 1112510064575086618) (lf 15906218149) (lf 15906218149)) (node (lf 132505178595473) (lf 9445777878926756741134) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056371) (lf 8781713149551467921500) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 6641602569237720039448) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 990906279244038224) (lf 417827) (lf 417827)) (node (lf 105785658228184424664121374) (lf 6493992588950267789338) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023726687)) (node (node (lf 88521357615247) (lf 8855301933377975222302) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 8559982881516640485388) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908901) (lf 8781496943784004911136) (lf 1908901) (lf 1908901)) (lf 3326221))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 1112492471449255948) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 6936696425724523053070) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856946225) (lf 8707908134668730171440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 864777999537930270) (lf 1220629) (lf 1220629)) (node (lf 34637904994319) (lf 990890335050367008) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810581) (lf 8117288049742616723476) (lf 1810581) (lf 1810581)) (lf 113643749955258445950943288)) (node (node (lf 51131384569883) (lf 8855148809891132719132) (lf 51131384569883) (lf 51131384569883)) (node (lf 846777897163571348) (lf 1062970470351863900) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332690051153) (lf 9445525683944693301274) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 8191075032088930599054) (lf 9297969755648862617644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 7674584201973245181964) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098345) (lf 9445732852826087604256) (lf 8121098345) (lf 8121098345)) (lf 3293467))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 128105521225897) (lf 1112477078420455438) (lf 128105521225897) (lf 128105521225897)) (node (lf 22012559440) (lf 6936768483318561112078) (lf 22012559440) (lf 22012559440)) (node (lf 70926083956785) (lf 9445723861019995635772) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12147957909) (lf 864786795630952494) (lf 12147957909) (lf 12147957909)) (node (lf 16040452239) (lf 1112516662316040228) (lf 16040452239) (lf 16040452239)) (node (lf 8255152219) (lf 8560081965106489327636) (lf 8255152219) (lf 8255152219)) (lf 16980598971)) (node (node (lf 103914386186389) (lf 7084333436405832597532) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023575) (lf 1071986465699643500) (lf 2023575) (lf 2023575)) (node (lf 6510223393) (lf 8781641055673546145818) (lf 6510223393) (lf 6510223393)) (lf 70926889525313)) (node (node (lf 106113677910169) (lf 8855274923874838855732) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472861) (lf 8117414146134136815628) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726115) (lf 8191201135623248773156) (lf 15906726115) (lf 15906726115)) (lf 3260721))) (node (node (node (lf 927837191354318991) (lf 3309953) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33538393350181) (lf 936847138716516372) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 8191291195521168441358) (lf 7449731087) (lf 7449731087)) (node (lf 141303419314385) (lf 8707863116264642429008) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805780631) (lf 1117015862554853472) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783081) (lf 936852081955274803) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846489067610) (lf 8191345242015231868948) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304224768237)) (node (node (lf 8117288054694580748428) (lf 9298167905236374257692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 8781289767206029213708) (lf 16711622809) (lf 16711622809)) (node (lf 9445746397716005126304) (lf 8560027928508030550048) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9482770506747171700960)) (node (node (lf 8265006124671624773776) (lf 9298167925027583557696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523341871) (lf 9445723834631716569100) (lf 8523341871) (lf 8523341871)) (node (lf 1639378441600868396) (lf 8560289139485441769508) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3309885)))) (node (node (node (node (lf 155655) (lf 3227993) (lf 155655) (lf 155655)) (node (lf 11611218085) (lf 9372081032898448162936) (lf 11611218085) (lf 11611218085)) (node (lf 96718788228421268288241696) (lf 5903651735997144842254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735727) (lf 8707800048277673082928) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850316) (lf 774704907478728732) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915728511141) (lf 1071941381091909658) (lf 103915728511141) (lf 103915728511141)) (node (lf 131955422773392) (lf 5903651739295679725588) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389599349) (lf 8781695136252470034526) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983818403986) (lf 8265105198911463276568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466531) (lf 1112511167710609488) (lf 1466531) (lf 1466531)) (node (lf 140202833862871) (lf 8191093043734633545754) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985967)) (node (node (lf 122606352326807) (lf 9150666011339979096094) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 6051252709085342334988) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257891) (lf 8560226086891635212320) (lf 15638257891) (lf 15638257891)) (lf 3293455))) (node (node (node (lf 1245328) (lf 3244397) (lf 1245328) (lf 1245328)) (node (lf 10920940896786848227366) (lf 1112510063635562508) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7121298999747529801888) (lf 8560009904213916385294) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084202577) (lf 9445795912016963928112) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10182836931263069331474) (lf 1134993977180651550) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879702695) (lf 1112516662047604768) (lf 11879702695) (lf 11879702695)) (node (lf 14967038163) (lf 6936714443421567451156) (lf 14967038163) (lf 14967038163)) (lf 140754200477880)) (node (node (lf 33537319477261) (lf 8264898035527627112476) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 1071977665580089436) (lf 1515699) (lf 1515699)) (node (lf 8657838175) (lf 8560136011600552755226) (lf 8657838175) (lf 8657838175)) (lf 70927023841393)) (node (node (lf 8191210140077751713934) (lf 8855301941074556616748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919622172) (lf 8707601870102859120652) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16175145191) (lf 9445795903220870905888) (lf 16175145191) (lf 16175145191)) (lf 3211553))) (node (node (node (lf 11544002701) (lf 3506553) (lf 11544002701) (lf 11544002701)) (node (lf 11745468579) (lf 990890333842407438) (lf 11745468579) (lf 11745468579)) (node (lf 876635) (lf 8560081961807954444302) (lf 876635) (lf 876635)) (node (lf 141303419363561) (lf 9445732868219250393148) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671562903) (lf 1008905282241953844) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 1112492473865175088) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 7674692292762348781588) (lf 14967087323) (lf 14967087323)) (lf 16846250171)) (node (node (lf 121508719730843) (lf 7084360458003596869660) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639449) (lf 1153057310265835630) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 8781650062872800903194) (lf 141302345490653) (lf 141302345490653)) (lf 70926084087873)) (node (node (lf 88521223381137) (lf 8855446060660679245876) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808194401697948) (lf 8781496932788888633356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 9445579732637779984420) (lf 16846282987) (lf 16846282987)) (lf 3391797))) (node (node (node (lf 97316511015053) (lf 1008892084880957468) (lf 97316511015053) (lf 97316511015053)) (node (lf 59927477755949) (lf 1112519959777230868) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027448463) (lf 9445669792535699652622) (lf 14027448463) (lf 14027448463)) (node (lf 9445818464107210014928) (lf 8781695128555888640080) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416458905) (lf 1135039057157390448) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 990895284127760444) (lf 97318390276241) (lf 97318390276241)) (node (lf 1567320846489067548) (lf 8781650059574266019860) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 139105067180221)) (node (node (lf 8117414157133615890572) (lf 6346436652957855711262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 94905178124558541550665754) (lf 6936642381429482881036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925347) (lf 6936768493214165762080) (lf 1925347) (lf 1925347)) (lf 9482770504547611443392)) (node (node (lf 11208532131) (lf 9372026958916594040896) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 9445732841830971326476) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 8707908128071660404772) (lf 139104396091565) (lf 139104396091565)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3277149) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 806229005090111500) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 7674539167076483022862) (lf 106115691323553) (lf 106115691323553)) (node (lf 8855513644349823500462) (lf 8560280138883256778800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 864776900026302492) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577741) (lf 806234503990509600) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 7674539170375017906196) (lf 1794259) (lf 1794259)) (node (lf 1040503) (lf 9445804944504986124382) (lf 1040503) (lf 1040503))) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 64324987297813) (lf 1112518864292118608) (lf 64324987297813) (lf 64324987297813)) (node (lf 140202699612319) (lf 9445471640749164757018) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887615)) (node (node (lf 87421577519247) (lf 9150620980841263448104) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 8117288045344570212364) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911075) (lf 8191345248612301635616) (lf 16040911075) (lf 16040911075)) (lf 3227925))) (node (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 1112518859728715788) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602263833815416992) (lf 6493992582353198022670) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129722695761) (lf 8560226102284798001212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 1080956279210246184) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 1071955128343183392) (lf 97318524477583) (lf 97318524477583)) (node (lf 991319) (lf 8560027921910960783380) (lf 991319) (lf 991319)) (lf 8523849851)) (node (node (lf 51129237020685) (lf 6420241642551826022428) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023609) (lf 1112518865231642718) (lf 2023609) (lf 2023609)) (node (lf 70925010329633) (lf 8117504225823265783834) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808609)) (node (node (lf 10625612834976808796184) (lf 9150666019036560490540) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665325) (lf 7674638245168773726220) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175145129) (lf 8117360116132747804708) (lf 16175145129) (lf 16175145129)) (lf 3178789))) (node (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550791331) (lf 1071934784022142990) (lf 12550791331) (lf 12550791331)) (node (lf 1925339) (lf 7674692289463813898254) (lf 1925339) (lf 1925339)) (node (lf 141303419363505) (lf 9445795918614033694780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 1135009370343440442) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 1112510066051481648) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070931) (lf 8781496937186935144468) (lf 14967070931) (lf 14967070931)) (lf 68727732019293)) (node (node (lf 103914654638221) (lf 8855274910680699322396) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 6051171644292049518604) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 8781713113267584204826) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904033)) (node (node (lf 123705863938193) (lf 8265006138411358617658) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 8560226075896518934540) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613)) (lf 3408183))) (node (node (node (lf 14026940559) (lf 1080958476085649452) (lf 14026940559) (lf 14026940559)) (node (lf 59926403915789) (lf 1112477079225761818) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 8781641049076476379150) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464106941382832) (lf 9445804936808404729936) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85231410240267290920763402) (lf 1144052853481914492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084346957107568115856) (lf 1062952878165819452) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16980386013) (lf 6051252716781923729434) (lf 16980386013) (lf 16980386013)) (lf 141304224522429)) (node (node (lf 18144022421519) (lf 8855193846986918133790) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107355) (lf 8781316788803793485836) (lf 12685107355) (lf 12685107355)) (node (lf 15906709731) (lf 8560081971703559094304) (lf 15906709731) (lf 15906709731)) (lf 3416479)) (node (node (lf 1859747) (lf 8855446079352376918102) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 8781713105571002810380) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574827) (lf 9445795905419894161444) (lf 69826572574827) (lf 69826572574827)) (lf 3424585)))) (node (node (node (node (lf 1327250) (lf 3211615) (lf 1327250) (lf 1327250)) (node (lf 11745419427) (lf 806234502648332300) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728441) (lf 8781343811501069385742) (lf 141300197728441) (lf 141300197728441)) (node (lf 1974385) (lf 8560289146082511536176) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 774706006990356510) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 936836688792412192) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 6051252713483388846100) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 9445804952201567518828) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025429) (lf 6346391615862070296604) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447573) (lf 1112519963803762768) (lf 103916265447573) (lf 103916265447573)) (node (lf 9371954918371161129118) (lf 8191147086930162090010) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140203773386943)) (node (node (lf 122608365592731) (lf 7084360466799689891884) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311917) (lf 8781370831999322030092) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908841) (lf 9445723845626832846880) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 1206980094170578948) (lf 3342703) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128104984289445) (lf 1112519959240359948) (lf 128104984289445) (lf 128104984289445)) (node (lf 1884366) (lf 8191093037137563779086) (lf 1884366) (lf 1884366)) (node (lf 62129722499121) (lf 8191345264005464424508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312403) (lf 1008900884195442732) (lf 10537312403) (lf 10537312403)) (node (lf 11745419407) (lf 1112503468176310308) (lf 11745419407) (lf 11745419407)) (node (lf 991257) (lf 6936768486617095995412) (lf 991257) (lf 991257)) (lf 8523833403)) (node (node (lf 88521223397517) (lf 8264916049926136627228) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 1062977067421630568) (lf 1564839) (lf 1564839)) (node (lf 70925010313297) (lf 8781587012478017601562) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 10625756967207516209176) (lf 8855446057362144362542) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138605) (lf 8707655913298387664908) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 8781442902787499622436) (lf 7449976939) (lf 7449976939)) (lf 3309861))) (node (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 128655344124076) (lf 1153057303823384590) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449747535) (lf 8707709957593427836942) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 8707854109065387671632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 1135012668878323776) (lf 2214797333) (lf 2214797333)) (node (lf 11216124826914795126824) (lf 1071953476324278320) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846119067) (lf 8560226080294565445652) (lf 16846119067) (lf 16846119067)) (lf 68727329366109)) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 8117206980551277395980) (lf 12953526425) (lf 12953526425)) (node (lf 141302345375905) (lf 6936714450018637217824) (lf 141302345375905) (lf 141302345375905)) (lf 141304224686305)) (node (node (lf 123708011454609) (lf 8265105220901695832128) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523358271) (lf 8191345237617185357836) (lf 8523358271) (lf 8523358271)) (node (lf 1639378441600868458) (lf 8560280132286187012132) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3391803))) (node (node (node (lf 14026940557) (lf 1117024657037197323) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 936847139119169562) (lf 11879686285) (lf 11879686285)) (node (lf 7584096337) (lf 8781650056275731136526) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 9445732885811436437596) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 7084252369413516525592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8855301943827363070096) (lf 1112519962461585468) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826911) (lf 8117288053041151606810) (lf 1826911) (lf 1826911)) (lf 1153060609606779068)) (node (node (lf 34636696870927) (lf 7084333437505344225310) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845856923) (lf 6936669403027247153164) (lf 16845856923) (lf 16845856923)) (node (lf 15906660517) (lf 7674692299359418548256) (lf 15906660517) (lf 15906660517)) (lf 3195149)) (node (node (lf 10773096719422698307588) (lf 9298240000213807661152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356162593) (lf 6493920524759159963662) (lf 35738356162593) (lf 35738356162593)) (node (lf 110621361578709332567834702) (lf 8191201142220318539824) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 11342749859) (lf 9298276037806919712880) (lf 11342749859) (lf 11342749859)) (node (lf 35737953509409) (lf 8707529813608332689422) (lf 35737953509409) (lf 35737953509409)) (node (lf 140203907735787) (lf 8117504237917893689392) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027071633) (lf 1080947483117223960) (lf 14027071633) (lf 14027071633)) (node (lf 12684992653) (lf 1112516661644951578) (lf 12684992653) (lf 12684992653)) (node (lf 132506252353681) (lf 8781713106670514438158) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 9445795936206219739228) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 8264916047727113371672) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417811) (lf 990906275217506384) (lf 417811) (lf 417811)) (node (lf 105785658228184424395685918) (lf 6936714446720102334490) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 115457138711704186634747966)) (node (node (lf 105014166282395) (lf 8855446048566051340318) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 8707556834106585333772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941669) (lf 9445579730438756728864) (lf 1941669) (lf 1941669)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 936847138179645452) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 7674566188674247294990) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084202601) (lf 8781695110963702595632) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 29139004497941) (lf 1008893187614048286) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026184060943) (lf 1112510064977739808) (lf 61026184060943) (lf 61026184060943)) (node (lf 14765670548) (lf 8707583860102396117012) (lf 14765670548) (lf 14765670548)) (lf 141303956185273)) (node (node (lf 18143888187405) (lf 6346436651858344083484) (lf 18143888187405) (lf 18143888187405)) (node (lf 828761849185206420) (lf 1112518865097424988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 70925010329693) (lf 7674692296060883664922) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 7084387488397454164012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 8117306059743079727116) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584161833) (lf 8707908125872637149216) (lf 7584161833) (lf 7584161833)) (lf 3326235))) (node (node (node (lf 10470162573) (lf 3408249) (lf 10470162573) (lf 10470162573)) (node (lf 15637815465) (lf 1112485874513608718) (lf 15637815465) (lf 15637815465)) (node (lf 745551) (lf 7674638246268285353998) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 8560289152679581302844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147990677) (lf 1080959577745129518) (lf 12147990677) (lf 12147990677)) (node (lf 131403384938639) (lf 1071946878650048548) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 8707655917696434176020) (lf 6241869851) (lf 6241869851)) (lf 17114816747)) (node (node (lf 121506572230805) (lf 8264925057125391384604) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 1112519965682810988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838113) (lf 9445723842328297963546) (lf 8657838113) (lf 8657838113)) (lf 70926621089889)) (node (node (lf 123705863954585) (lf 8265006135112823734324) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 8191201122429109239820) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 8560136017098110894116) (lf 16846266603) (lf 16846266603)) (lf 3309873))) (node (node (node (lf 113261375897743) (lf 1080947480969019403) (lf 113261375897743) (lf 113261375897743)) (node (lf 26941055082509) (lf 1112503467102568468) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 8560226076996030562318) (lf 1712335) (lf 1712335)) (node (lf 141303419314353) (lf 8781650092559614853200) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805780629) (lf 1135030261064368224) (lf 10805780629) (lf 10805780629)) (node (lf 97318524493969) (lf 936852088599216188) (lf 97318524493969) (lf 97318524493969)) (node (lf 1567305453124927516) (lf 8707854076080038838292) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 141304224768221)) (node (node (lf 8117414157133615939732) (lf 9150620974244193681436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9150449853405299277976) (lf 9445372553860781031436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564843680) (lf 8707601881097975398432) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770506747171700928)) (node (node (lf 8265006124671624741008) (lf 9371954901322555981888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575611) (lf 8560289126291302236172) (lf 12953575611) (lf 12953575611)) (node (lf 16175177963) (lf 8707863092075386617892) (lf 16175177963) (lf 16175177963)) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3178845) (lf 286727) (lf 286727)) (node (lf 12148088997) (lf 135805658841139) (lf 12148088997) (lf 12148088997)) (node (lf 96718788228421268019740704) (lf 6051225688587089690638) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507191861423) (lf 8781587024572645507120) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1204243) (lf 783712106733486108) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 1071955127940530202) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430928) (lf 6051225691885624573972) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121131061) (lf 9445777922907221852254) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 8855401009271242670104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466515) (lf 1112516665268830288) (lf 1466515) (lf 1466515)) (node (lf 123710025162911) (lf 8560027925209495666714) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985951)) (node (node (lf 105014166282383) (lf 8264916056523206393896) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 6493974566855176880140) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 8707800039481580060704) (lf 16040927463) (lf 16040927463)) (lf 3326223))) (node (node (node (lf 1376400) (lf 3260781) (lf 1376400) (lf 1376400)) (node (lf 97318121824421) (lf 999876089398845452) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545776) (lf 8707583856803861233678) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084202545) (lf 9445804919216218685488) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10182836929063844724740) (lf 1144001176435408926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819243183) (lf 1062947929088426016) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 7674584206371291693076) (lf 14967038103) (lf 14967038103)) (lf 136905708339384)) (node (node (lf 51129505521677) (lf 8486258964412544385052) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 1112519964609069148) (lf 1564857) (lf 1564857)) (node (lf 6510338081) (lf 8707709964190497603610) (lf 6510338081) (lf 6510338081)) (lf 70927023841377)) (node (node (lf 1318945) (lf 9298023798844391161900) (lf 1318945) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 8781388846397831544844) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16712016103) (lf 9445804910420125663264) (lf 16712016103) (lf 16712016103)) (lf 3244321))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 1112510063769780238) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 8707655914397899292686) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192074449) (lf 8707908141265799938108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429659287) (lf 1135006071808557108) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 936845484885434416) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853203) (lf 8117414150532183326740) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 88521223348365) (lf 8855247889082935050268) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639541) (lf 5460875833932270125068) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 8707908122574102265882) (lf 123710025212065) (lf 123710025212065)) (lf 116061638510494949099438144)) (node (node (lf 106113677893785) (lf 9298167918430513791028) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 9445579719443640451084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1958123) (lf 8117504231320823922724) (lf 1958123) (lf 1958123)) (lf 3424565))) (node (node (node (lf 114908697059469) (lf 1080949679992627228) (lf 114908697059469) (lf 114908697059469)) (node (lf 59926672416781) (lf 1153019920830693396) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 8191345238716696985614) (lf 1827023) (lf 1827023)) (node (lf 9445818464107210014896) (lf 9445777915210640457808) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 828750302635278484) (lf 1144046256412147824) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766673) (lf 1112510066856788028) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 8781713109969049321492) (lf 15101305051) (lf 15101305051)) (lf 139105067049149)) (node (node (lf 1302559) (lf 6420223629252828135454) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 7674512144379207122956) (lf 12819341499) (lf 12819341499)) (node (lf 1859747) (lf 7674638256163890004000) (lf 1859747) (lf 1859747)) (lf 9482761497348356702400)) (node (node (lf 1351843) (lf 9298276011418640646208) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 8707908114877520871436) (lf 12819325103) (lf 12819325103)) (node (lf 16980484269) (lf 8781695104366632828964) (lf 16980484269) (lf 16980484269)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3293533) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 1112473779751305228) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 8117261024846317568014) (lf 141300197744817) (lf 141300197744817)) (node (lf 9372026984762365821102) (lf 8707854091473201627184) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10134659219) (lf 1008892088102420508) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 1112479278651703328) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 8117261028144852451348) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8781713156148537688168) (lf 974951) (lf 974951))) (node (node (lf 33537319477275) (lf 9150666008041444212760) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 1071971067906097203) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699579551) (lf 6936768489915630878746) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 122606218076311) (lf 9150666016837537234984) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977629) (lf 8191075021639542636556) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407143526567) (lf 8560280130087163756576) (lf 131407143526567) (lf 131407143526567)) (lf 3277077))) (node (node (node (lf 122891) (lf 3211631) (lf 122891) (lf 122891)) (node (lf 15637749927) (lf 1071933684510515212) (lf 15637749927) (lf 15637749927)) (node (lf 680003) (lf 6936714440123032567822) (lf 680003) (lf 680003)) (node (lf 62129722695729) (lf 8707800054874742849596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190675) (lf 783720902826508332) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 1112519960582537248) (lf 131403519221927) (lf 131403519221927)) (node (lf 712729) (lf 8707601874500905631764) (lf 712729) (lf 712729)) (lf 8389615675)) (node (node (lf 51131384569877) (lf 6641602571436743295004) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564851) (lf 1071978764487606323) (lf 1564851) (lf 1564851)) (node (lf 6510321745) (lf 8191291202118238208026) (lf 6510321745) (lf 6510321745)) (lf 70927023808577)) (node (node (lf 10625756950164884652056) (lf 9298239971626505338924) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399599773) (lf 8117360102938608271372) (lf 103916399599773) (lf 103916399599773)) (node (lf 16712016041) (lf 8191147092427720228900) (lf 16712016041) (lf 16712016041)) (lf 3195173))) (node (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772115107) (lf 1071955127135223822) (lf 15772115107) (lf 15772115107)) (node (lf 15705260238) (lf 8117414147233648443406) (lf 15705260238) (lf 15705260238)) (node (lf 132507191877809) (lf 9445804925813288452156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963857191877664914) (lf 1008911879311720512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62125695672361) (lf 1112511165563125808) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846151899) (lf 9445579723841686962196) (lf 16846151899) (lf 16846151899)) (lf 70926889492573)) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 6493893502061884063756) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474257) (lf 9445795899922336022554) (lf 141302345474257) (lf 141302345474257)) (lf 141304358904001)) (node (node (lf 106113677861009) (lf 8855446063959214129210) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 8707800028486463782924) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930667) (lf 8781587017975575740452) (lf 68727060930667) (lf 68727060930667)) (lf 3424567))) (node (node (node (lf 97317584773263) (lf 1080959575597277230) (lf 97317584773263) (lf 97317584773263)) (node (lf 59927477723149) (lf 1112479278249050138) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 9445723835731228196878) (lf 14966972559) (lf 14966972559)) (node (lf 9445818463007429755056) (lf 8560289170271767347292) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85232590831888008332066826) (lf 5829873772398985314328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320616) (lf 1112518862949941308) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101304989) (lf 6493974574551758274586) (lf 15101304989) (lf 15101304989)) (lf 139104127525053)) (node (node (lf 34636831121423) (lf 7084324430306089467934) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845873339) (lf 5903651734897633214476) (lf 16845873339) (lf 16845873339)) (node (lf 1908963) (lf 8707655924293503942688) (lf 1908963) (lf 1908963)) (lf 3547567)) (node (node (lf 1351717) (lf 9150593984532266614870) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9445795892225754628108) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929839) (lf 9445804912619148918820) (lf 62129856929839) (lf 62129856929839)) (lf 3490121)))) (node (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1112479277309526028) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 9445426598155821203470) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856946281) (lf 8707863098672456384560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 783713206245113886) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 936836691409895456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810643) (lf 6493974571253223391252) (lf 1810643) (lf 1810643)) (lf 2023639)) (node (node (lf 51129237069845) (lf 6641539521041959993372) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 1153035865829670992) (lf 101716973625493) (lf 101716973625493)) (node (lf 9371950412022486253726) (lf 8560081968405024210970) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 122606218043535) (lf 8264952087519248678956) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 9445453618654073847820) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584161895) (lf 8560289137286418513952) (lf 7584161895) (lf 7584161895)) (lf 3195163))) (node (node (node (lf 1206988890263601156) (lf 3359091) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416524453) (lf 1153019920293822476) (lf 12416524453) (lf 12416524453)) (node (lf 1884374) (lf 8560027918612425900046) (lf 1884374) (lf 1884374)) (node (lf 70926084153425) (lf 8560280145480326545468) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12147925139) (lf 1080958478233501740) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 1112510065246175268) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956272664) (lf 7674638249566820237332) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17114833147)) (node (node (lf 103914654638235) (lf 8855211860285916020764) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564823) (lf 1112518865902731368) (lf 1564823) (lf 1564823)) (node (lf 53332555735073) (lf 9445669799132769419290) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590897)) (node (node (lf 88521357631641) (lf 9150666020136072118318) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472885) (lf 8781442889593360089100) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315742819) (lf 9445525689442251440164) (lf 7315742819) (lf 7315742819)) (lf 3375401))) (node (node (node (lf 95668115996815) (lf 3441023) (lf 95668115996815) (lf 95668115996815)) (node (lf 128655344107682) (lf 1112473780288176148) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436465167) (lf 8781496933888400261134) (lf 5436465167) (lf 5436465167)) (node (lf 141303419347153) (lf 8781641085360360095824) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 1144019868133081152) (lf 3825410069) (lf 3825410069)) (node (lf 11216124835161333678124) (lf 1112519961656279088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9224371956933029675162) (lf 8707800032884510294036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68726792364093)) (node (node (lf 121508719730837) (lf 9298023790048298139676) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711688377) (lf 8190993956846249820172) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942032) (lf 7674584212968361459744) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224555201)) (node (node (lf 7084274890716363292816) (lf 9150548936441364922432) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228341807) (lf 8560280119092047478796) (lf 4228341807) (lf 4228341807)) (node (lf 1639371844329750572) (lf 8707854084876131860516) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3506491))) (node (node (node (lf 97317584773261) (lf 1117024657037197379) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906250925) (lf 1112503467505221658) (lf 15906250925) (lf 15906250925)) (node (lf 1513271053890756686) (lf 9445732842930482954254) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023635) (lf 8707908158857985982556) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 8264843990133075312664) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 1153024870713393212) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 8560009910810986151962) (lf 69825364451359) (lf 69825364451359)) (lf 1139548160517701820)) (node (node (lf 52228882915343) (lf 8264925058224903012382) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 7674539165976971395084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859749) (lf 8117414157129253093408) (lf 1859749) (lf 1859749)) (lf 3244301)) (node (node (lf 10773132750418740527108) (lf 9372026976508780085344) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738222010401) (lf 7674512145478718750734) (lf 35738222010401) (lf 35738222010401)) (node (lf 110620845065368920025317422) (lf 8560136023695180660784) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p37133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c16285cf1f2d257e7d6895e9f9b1c4c7e647a9904a1ea27e9d01f19b520ae41588511fa5415e0da84bb0371415629d84e6a0a703347b6505189ce413e7e78802a09b066c7d8504b905621444014fe98ed63fa430b479390a21e4a824c7c50f624062823c33f0859411624f901aa0871e043d881bca083194c244503f893e407281ec07d091540ee06e80aa8feb212c3fa464f8c9e122281cc4bb036940de4228794a06b174422b50338ba640a2818c07500c140be345902d83ea0072815c4572053174434550278cca12223cec79d109e1eaa812c2c51f953d662668f58a04701a4017502190121ece3f387b2a03f01a4782501d88ae406e2e685cb0d15406620081b8a02f208441885dea02b0da4130501381b200c2808c2df03720a840b780669e7313347e08f390a39403e26b85cd08ad403626c810aa01707d41304f958aaa3e52804c71d0a39401e076823f006540162ae8653091d400e2ac848aa0031c4c30b4fff89a6115a7fec07d008d3fee2e78ff49ff301f40244ff7899a3f1a7fac2831e453fce0f782589fe307bc1084fef86ba10b27f6c52709d120564178839102a13aa7f5c0e700593fa615083fb05bd3f9e2a9848a9fcb052c0234fe384c601227f0c22703f93f7e14180489fbb01a40314fc583de3f127edc0751d5d1f8e41c87e29fb31f9c3c24fd78222011a7eac28300991ec641c87b09fa71f0c16f4fd186d23e662e782611f3209727e7c85110213f363268fcb8b9e185a7e4c1250a6e13a27e3c5cf08ad3f1614182109f8313343898fc09f8713347e0c54d0a393efe1628fbd8b9e3c8a7ddc06900c13ee609884e89f6f02647904fb580e201827d9c5cf04c13ec604c8faf89b204227d6c9af008a23727d5c069008d01ae0358f0c9f531f1c4034fa788923e3a7d2c69f0d36147a7d1c69f0d3614627d0c1ef00393e7e11f80309f3b01dc15d80629f370dd408547a390721e8a7ccc1ef053d3e5e0f782609f2b1c4c28e4f938dd21a2a7c8c2271de93e3e7c1803e9f1b0a3417a4f8b8dbe09dc09c85e11d6a01027c4c5e11f0f3d9440b4419883210a41a34f85861e0c3400e4f839d6a17827c0c5370a8a36527bfc0ed00593df629b8bdc9ef70b140334f79844a00c27bbc0d9036600c411282e28c1b1dbc30687689eeb0b1403147c790421f1a7b9cf731eea14ac29b8e7c9eeb3dcc73085231cd13dce29685430a723962756cead068e10f421f821708de007424d84b09ee3092407580309edf00d400f812700793db6017802d06c203ba7b5c18b031e0d1a7b4c01f00863d9e75a85de9ecb20844184f638c16181c22b4f6181a612c2797c69b07e63cba391c69b0e453d7e18480c106ae0c927aecb8f024635c27adc333065e06b27acc54f09f51ffe3ff844e9eaf1e143f388089eab1e247a9c85110551ab634c86ac9ea30d94356443387da1d5c2194f4f825e346a1b6c30306d93d36199832f03451fae3f5840a9e9713240bf80f69e930cfc2194f4783a610c27a2c0f71e873ae43bd4f418686068a42dc81b109e20023e7c84b0f9d1f6e42d87da835306a418c46ab8d3216dc355462f8c8a18ec3178e709e7f1a6435547d1826e2e023bbc7770fa10c661808318908f1a6c35f871e877f0c241df88468eeb1dd43ee836a9e7b17b438048499096212279dcdb91b8e09ac5d5432986120ca279cc6bf0df53cde184884786a60c923e6c5e90df506a63e68846834b069419f81a89e6b06dc799c77d1e6321443d64c939926048c667483f9a822f7c08a8d968ef31de441f86788fd71fac3e6c8570f993cbe36587228fa71de43e9832a9e5b1afc3454f2b86161a6c365868a86470c24191432786120c9a35bc6b706d70c0c1b54f298d7e1c82793c5c91e453c960a981e89e4707bc12d479790721e5a790c4d302113c7e34f80cf092612c278ec6ff1e371a042c44efd8d323bf2207c3d9081e3b261958ec90fd13be634c8ef89e331a7410f85730b3510d634184a6886310d419784309e2f1bc477e876e9e2b279c4ff874914053c4e4f48a070e622822788c1891e1f02640844f0d82ae011a785c14f008d209e0618046884f109c20b83468ee71dcc4134f0985360122783c33d085d3c160ae80468d630d7c3584f038d320d8c3584eff9dfe0cfc3924f01851e012277fc69b09621a0c38f4efd86c61aba77dc3650d613be61b286ae9def08842b5859a9deb0084133803f1de70b74778c77d10a21f0a777c06100c600bc01680d507ea0d847564eed85661852775c7811dd320e440a4ee78b92115a772c1f50d153b8e07380c88f7b20843de4ee186e2061c0834edf854e015276ec4d908ad3b6e10b824a9d670084759803e9db311ac327848c807f00d401f408381063b5276bc28b0091015601b80549dab09f40244ed38562018a768c247005d3b3e017802d1d9b0d84125484190ae2102765c6250bbd3b2642d87d29d8f08ec0174ec58b1e10f2761c241005d3b063248ebf88d6123275ec77b0f0f213c3c34ebb81ca0d1a75cc84f0f393ade3cf88510f113ad641888210f053ace0fe8eb18efe1ee642287b89d5f11b403140b5816a007230cc4750c313ab634e821b068d3aae1f986cb06fd3aa623c80669d4f081c00e4ea5848a3a8e237843c9d430d740e780ee9d3f086c2cd4245819e12c211ac245046a0d1a101c2030039) (ReplayFast.packedGroup 6 0x15c79cc2a11f310aee62a806580ee0aec23c80649d4b38dc43288571d4a37e45738aeb21de349c790801b013a02140f081e501da10542158347204a38ec15b82230b223ce2877cdf90efe40dc04281e101b2039c666801f023643b604880aa9d4b37e471c86211c76218e215808503c9215e752886318aa21440c28d2710ae42ca752c8631d4a3152875ce3921d311e47da50db8b7a177a868c47300cd218e42890dd21b605bc86882cd00761dec3c3805705420a9c71c8f9921d200ec1668f990b9e11c443150e988e22b9c575837f0d9e40fa86dc85121b61e243be90dca1bf1a8c4da50db90a2437486d8e3321a2219471b877b21ae3ae471c90df21c338cc57590e0a1bf38e471982cd10ca00ec57582a11f32402486f50e788e210ea872c4cf09a2438e2bf868aa1c3015c0bf90df88e2349c7908f61087540261b490090992014c00680fca1bb00fc00f90b2a1b738dc42890d121b638e423a8ff6a1b713342a782a708de14743818601106e20f43be878f21b300fc0008054a1af1dec3c38783107600d42de82a70c02015402b84ff00221f5286ac17f1036427600680528c0316f41538600a01305bc078817f0e4638cc2a784cd08ea14727e0cfb518a93da613182fc90cb21940a98ccd0282349c048801f022238dc11e80430ef63ae47b486370c4a38d471c8fc118aa206c71984751d893f06693885720e93da671b8153199a219411e81411a4e37e40428fc11ed231527e0c1110282349c71b8153199a007c432823d00861dec75c8091103638cc266854f1bf202145738aeb20123f040df8193031a40ae01990258466090c1a34fc19f82146a804c1110282349c71b8153199a007c432823d00861dec75c8091103638cc6fc808515d612bc25680a31f4243327e0ce3708ea38e47cac61f215638d27b4c8571e893d2e23980609e8b0ac402f4f398c6638d211ec61d04c609d41378dc11bf207bc84e8e390c42187c71d8e35085608f477fc08505f921960a98ccd10a20504693886518aa215c752c4731f6921960a988510282333400f8d2701220444021877b1d72206c719846f099a33340888e37108a16ec22b485782de064441c84c91c65215622c807700c1214671b826f21a1213e185902a909711d479c4845806a3da2421c4931d4920e600f8f44906b09e441c482588ea3e52410c4752011206e01c8f4a8d4b1a6c77f46938d261a92384c6950e111c2e34a870a8e0f1a5438340fd807203f207ac03901e903ee01c80fa81f300e407c40f7807203da02bc03700ad0c5e180831680a300dc0284059806e0162029c03700a500f601a803c808300d40204043806a010a3f7c47920491f9e23a8fc08fc31fbc3f0432b90960caa3d3c7e70f4d1e6e3f3879a8f1f1f9c3c747d790a21f5a3dbc8510f6d1fde41287f6901b215c42a47dd90ae1f72405c82110c91f9641087e48ffb21144064491909e12423eac84f0fa9006642780188ff7213c41a47f9909e206a33cc8430cf112464058490889f1ff422747d78ff6113a3eac7f9089d0cae3eb832a8ee31f5419540198ee200627a8c6991ea13d8624d8f609e531a6c79446ab86c61aaa77dc6991df51ac634c86b09def1a7477b471f8d361c7a393c69b0e4d1c8634d87208d5f1a6435746a98d321aa2392c69b0e49028e18780a2864b0c241924e9f8d3a3a7a2cdc69d0b35434e2388ec4848b1a7c12244b18d3e12c2163c479058d40c623690309e4f0a1479345b78b6e3bf241cc0770562061403284531e45207e41c881e9e8b00d408d80911e8a010a868cdf915d6021486590cca19f006c129810ca19b00b40178247093e16242b58ea5087d432e0428ec6a19309e479150c795ce098c0f78325042143161a380e921870c7c06450c188e2115a85fc7051411424e2689092a17b1a8c47550bb855e0dec80550b983060d1a85bc0851fd542d61be868aa16712946664795908a1e5405542b5856a0d1a41dc821107542be13190aea16315dc34550af856207bc12c8f2308a6174c1bf8064a15b1c1430050ab810a3b42854c6c504bd429e20a82b905f53c3603c8f0ca14b07bc84e50a382823c82850c01f004232b284fc247006542762e782b304b5426e36f84e890830cac33c88410fa90b1e1638062a13310b41a9835d0191425e24a84de8f0b1e143f3881909d542560ca8346a127133c3454eab9d564092848c4d3207d423e7c385e2849309241a3508d8046422e18980b08fb30cac3f787d88f3f21443cf5089a11204940988cfaa113362408b8d34a01717448054f31868e0af403348119e622042843c7831063208441885e2a10b42145c88b7d02322f12842d085022a04bc69450859afe048c67c477d90a21df2576caed15de0d1a841c54b091542060439002a0ff0204023472386163aaa364c6c90e4541f636f85e0a0f71574247425184a2115a83ccef105bd41de16083468aa7154c2474863820a115a3a8c8630ea10dfe18583f106fd33f667e812d022e04c45c05075858a3aa267eccfd027204945bb4cfd972a048467e507391be235c39a88daa0e31f0c171506f8a8213a2836c4d708ad41ae185837ea0d31ec40da506788020b7a832c5d30d153ec609181351a4e3ec46665063850641860f7825ea0bf3eb4162905d8b9e09723e4c7e70f91416e249868aa0b308fc075802a9f5b)) (q (ReplayFast.packedGroup 6 0x40ba049c36915ca2ba4693872301f603e404a809302fe19e43ec8e3308de20947f4861b09ae19342c5906b1c6a0f9c11487690d4216aa42bce371bf209bc0748e31007600d45728ae90ffe215c693813b013221ac7d0829ea1c3079c6fc8e3704de1e0477487831eca03a471890e10bc243ce22684eaa1c3333400f81e71bf238dc137877b1d721e1c3c187bd0f8e07140748e31007606bc5728ae90dae38ec87085bb081a0a847cc836920be349c879837d21ea370414f893f04b619340f590f79fc238d287acae715d63e8405090e29d931364412440d80ae015416e82df004e00941ed83511d921032879ce37003e07140f38df904de1e0c3de803b1f3204047d08dc1053e096c0f581fd044a089c71a864d117e43a60e68030a1c338dc0f38df904de3d9a0f3c7831eca07140748e311c6e218c7b385bb0566079c0888123026a349c66680991e1e041c22884db0bca1b5c71d86550c2e18542ca8f2a89c715ac2c441e79c62218c7b3844d0f023ba4271886305661e0c7b281e70bc9437636986d71c7610ac32a87158e261daa0f3c08515ce2bac36986d71c7610ac32a876b03ce0bec38a885181ca4092271c52109cd085626084c3104a38ca0e2c0e91c6238dc01a8e390b7a07140b7821510a237e413782a7007e010402b80090f123d4c3eb84e30bc121465738aeb10a2048c09a8d27199a061c0c190d7810a039c81548518b7a00d4863882910a2177a863c16f12ca3cdc693421582de16f401a8ae515d21dec10a8df91e6e349c09189649e6f02145738aeb030e060c752d025005d259675c84c721ba03da428c0850b7a2b9c575826304ea370411d85dd0dae38ec21588511d4a0bd20e2ce371c7216f40748e31006a2b9457481c51bf209bc1538215007e01040008009022201547d887891c66130c3eb4215854e09bc2de87830ef6435c7b287c710761e1c2f082dd05be18042ff805500ae1b5c36a821507b60d443848025109f0cac42f41c59c6e38e40748e31038a25944278f37024604d46938ccd0132021407381df019210942c8823b06453cde79b8043003e00846668dc101ce08ec2c84f37810a09d46e0823b1e6e3d7e07385909e6f09d46e081ef04c608448638f3701da077a427c5bd0f063d942ef877b0f0e16f401a884f05423d7c7d880551c66004426187d49ebf1e047748f5ea14b131c2734f5f8a4242947af484f84ea37040f782630ef600d4791825908aa0da44278ccd1e1e349c0918eb9098e03ec86ec0150fa9213e13a8dc103de098c12c83691e461b3422a84530ef63ae4575813520be349c08480a1109d429629085551c761b5c276505f898e024407d49659c6e04440e881d512ca2144425c0430042212a4b2c1110a4238dc71c85bd01d238c43c187811eca3ba44b285e10dae38ec2aa8f5f9c663aae26184e692cb07540e88e3710a309d4425c8651b8107160748e311c6e212c71b811110a202140e28043003e00846668dc101ce219611d802a90a338e471b85bd0f063d9442885de90af3ae426387d50872005421b80fb0cf21f841b54851838a38da425c08503c20794073842b199a38ec38081350dae14e44b241c5810a098c13a8dc1047607bc1088f5f005503a671b80e908b207144258df90c6e189471a8ec51c71212e42580e908b2214462a81911c6611847ce8e3890a3212c0b780e9088e38dc23284631c7238cc43188569097071407484591c6e212c6fc863b0c4a38ec71c87e71c66118c7bd8c54909703a4432885518aa11942318e391c66153c4258f58838b03a422c8851038a31540c88e3308c238e40388f7490af06246938839216521460748459038a3f0215bc357068d071642880e90892219471b84631c6643743c18f650bc21b4c7ac40e99c6e215c0e2855b1c7618ec6fc86331c6a03a40e381cb213d071671b8eab056e03a442b88651c6e071407488570c3a219471b8ae715d638e4310861f1c7638d421590a49d5703a442b861d10ca38dc01d8ae70ef61e1c8708e3921d2315423c818521e63aac82f50f3a1c2071471c50e982de18740e28df90c6e38d402b82a10b9e11c42c78614838b1874431808521d207142158e3b0c66427c71a50e9810a2b9c57581e9019a039c0768ccd21e2409487450f182de064c0c38e331a4e43be2648838a1c3187431086250c3e38ec6fc8e3508562b9c57590a5810a091c0f482fb1d4b033407683f505770ab41a340e990ae18744328e3715ce2bac15d80e90ab638ec31986210c7638d471c8df9010a091c853859101da076c07290e88b23021401540e981d20ade6fc826f21b903a60748e3915ce2bac431808503c2079407380ed01ca10542158ccd068e409471d801f056e18cc0218e3502361644693822300363c82431c26304ea42946e040e98c42189471d88631bf1038607080e9068d0aee42b861d10ca38dc3bd87f91d4a156c71d86330c4218ec71a8e391bf20aec2a78e330a422b9c57590e11a4e3c8404e8085048e00ac85380ed03b643a61a382b705f543860bf84c90a0612a4804c4710b1e1102752c8571c6e3a943128e39201243a462a500990ae38dc75286251c7218ec71d87e71c6618dc71a82cd10ca1dec3c3803b15ce2bac8048d271e42134c085801b0142173c1be90ef053e096c15090e0a1df15e43455009859a3ae43c3900902fe) (q (ReplayFast.packedGroup 6 0x1bf65e1826300ca43742e185871b82099c6fc82b30c9609742f886fd010a0be237ec6c5082a10ac83581410df943765e190dd21c2370413380851bf143862c38064a1bb01945758581005a00bc2bd8e9f1087210c21f50db87de41aa86bc5871b81431e24b80a2a18b024408f80f6a05f1b3c1bf4fe3868e3f5e068801c9f831e8c3c580529f63024407b4f9d8f6e07f27b4c6d70c7617927afc1eb1f653d1603c80469e6f11d476e4ec5a0d6402a03bc61d0c2d01960328bc300f2012403b828310ab11c4869884b887a16542c448258a46139a3f0c61d0bbd186636b863b0bc116460168f1f087515e606c80aa846b02ac25d84e681d320a42ef40779c7203a403b41c5901e139a074ce370c4a03a46fc407780ca2f0c0e28fd700ed07160328079178501de03b8065008e2f0a03bc065178601e40328bc31c6e38e403b813d1a4e053c66680910b7a01240e28dc1004600b406c85df01561e6c41941e186d61f6438441c580ca0a0c5e1407780ca2f0c03c807681d301945e1809580fe3b5203bc0651fc62f0a032ce3701d238c403b81e108b2019411a8e39012a31547ce8df90c6e434c71a4095846a38e404a816f0892111c30e84631c660624693812300821dec0e287871d7237e407b863b0c6e003471d8e3500a21c4c2c782a10c3108d623084651c66064462a406583c2116403b80e91c6238dc11a8e39012a01947e084630082431471940659c6e01dc0f082351c7211640748e310af231540328df90c6e3b1471a4579846a38e422c844908c638cc2bc81c51bf115e630e863b0c6e38ec71a8713104a163c22a8612838b1e0c7b28095038a178a11ac62508ca37e442a8c54842b048c02041e19c6e03a47188215012a08d40f38ccd03c201dc5738aeb0082048c0738d27030e060c86b8df90c6e38d401f80211b820bee1208030847b40942c84235842a07840b780e91c621dec3f0823c842b38e410a877b00ee38dc3128df90c4238ec215861f1c6a078430e80e91c622b9c57582fb024604d46938ccd030e060c11a8f5e85f7212c04282471ed1085603b8e370c4a37e42de81e101d20854718423d98aa06440c28e331a4e130c7a24215806a431c79b81231a4d078671b80e91c6201dc11e8ae715d608540f38ccd01ce010408881231f62349c78784db09ba1a2c2bc8df9010a0bec2af81e08af318dc71a803f004215e46e042fb810a10ac0ef42159c6e03a4718807715ce2bac3c08ee9042a0bec0888123026a349c6668f0f01323fb626d84dd205d0bee2eb90f2842b38dc01a877b01d238c417d87811dd208543ea8009002e1e0c3de8077047a434c71a86371bf202140178225047607f46e04fd18b0a0a7a10ac4c1098e08546938e3b1f2a1b5c66681350a7213b27cac13b1e1d20d626d84dd21610bee03b8e371c7218947ca8df88127021412382fa80ef03a47188e370076024c62a88351fda111c22c8077032206147198d2708c2048c71c8041030a349c0b7877b1d7203e41628f9d1fa142be2c5843c9fdb38dc0498c55106a03a4718807702de06440c28e331a4e130c0918f450ef6010241ac26f106a37e27a2c0e91c62048c71b803b006a3ae44b280f90b7a0da471c82c508f23e747cc4077812631540748e311c6e01dc6fc826f1e8a079c6668fe980e23faa7a2ce370126315487587831eca315403b8df904de436a03bc0771e893ce623982a100cd20d603b82751b8220d4857409381d238c471b803b0126111c224846508c638e471980951fd23fb40b781891a4e048c020877b0f0e3ae407c80f706d2003479c80509fdb119471c84631c6602547f68041218b04447d84fed8892119471c80951ecd3fa604a81c50bc220cc7ec81e7216e33320e2c6d721ba155471d409381d238c471b8ae715d6071404a80930fc2079c666803f0082008408881231b82349c0c381830132431442bc1ed0039212e04281e7199a039c42547e182de03a4718803b1c6e2b9c57587830ef61e043de87871d723ba442b8ccd0fc2015c1508f9906d22b94693812315d3131c07c4ae581320df400e886b83ea218e251868a8fc3039c7188ae715d602143f081231a4e061c0c1902a8fc305bc04280e71d72025401a8ae715d6431c22685bb056643246e0802110c6349c0c387e090c703dc009802b10c308940fe485782de1dec3c387811dd23ae43c187bd1c6e02540748e31007604d400f88571bf2015c02982a1001e3e641b4905f1a4e040c7d08dc121a643da42bc09521e204d40b7803515ce2bac04290c7089a20e469382b30fc306240c18e33204a1f8471d86d71fd91f86215865505f5024e71b81c5012a03a47188ae715d6024c0f38ccd007e010401081110246370469380991e1e041c36784db21c51c2e385836b0fb31f8443041e7826a007c021409584de218c6fc409381d238c40498135199a04440918d271e1e026408386cf09b62b9c575902e812738dc0f38df904de1e0477487831eca03a471880930a42025433cc5e1081b113427440958126148471b87811dd207140748e310dae38ec10a84e68127079c6fc8e3704de1e0c7b285e521c2079c6fc8e3704de1dec75c87870f061dcc3e38fd9038a03a4718803b035e2b9c5728ae915d61b4c36b86d50dba38ec206821505420a8c15285cf1f32215c2df809302760264787837d09b6) (ReplayFast.packedGroup 6 0x66481251718ada127c8324249846e09228b4c4c7212a14a48b1ceb903890ad66e09163223e0ad28b1cbc3199a007c8a5824318aa11cc6e082b5093e458a15ac24318aa11cc6e08bc300ca35f45738aeb1a4e04548b482b51bf245c43c0804104de45ca8b8d1711c6201946be853b1a4e131c5e181151dd2139a8b9c5871c6d45c62529168a2df1334773516d88c21f5215ac073056a45b28b4cbc300ca35f46938115199a007c8b48f6e8f371e6c40c516d80e6219283bc2bd20ed067e0cf81a1068d0ad6030806301d6038c1fa82b4a2c72b9c57590e309ba458c22b516b8a523aaa8a5cbc31c6201946be812f007a1e0477487b10efe40dc29d8ccd01ba139c0db84c1098e05bc8a58d269da701cc76951698efe40dc69380651afa333406e90eca2cf051c8b2c0990219458e5738aeb0ba6438a8b0c0651afa05bc0cd81b70a5238ca8aec0d9036d082e105801ca1af442c345509582e6132407b431583324252121cbc30486435c1218bc300ca35f418a8e31025e00f43c08ee922b301946be853b15ce2bac41284e71c661304237843b095a453688e845684872f0c0328d7d062a38c4097804f15ce2bac29d82430002001400f8021199a37048a880d922ae38cc8528d270132456426c801d021e06748a650a5898e05c407b879d036d090e18a8e3100ca35f429d8bc3025e38dc027803d0f021ec477490a522ba026400e81eb048645840b781b701b245440188dc1044a09d475951619c6201946be812f22be2094719515f95ce2bac23784d9087610f408784af043e0dec1a3424381d600b40188243011945765e183151c6201946be812f007a1e0477487b10efe40dc29d8ccd01ba139c0db84c102de452a852c7811dd20c5471880651afa14ec5e1812f214a349a8accae715d60df48a7c4a321c53f0626381711f8203da8a5cbc300ca35f4718812f02da42cc666422d8fa61efc1164f37a0363cda859d14b02110c560328315178635f409390b2862b0c540328d7d17862b9c5758587094a435c6e08ccd01ba15ec24f9093223a1a2c3759159229e40dc3bf87af0086098c13385f11bf219847738e3b08de151c719915b82f206da8accaeb15ce0c5424f911d0af6424c2528ccd00ca35f406e9157228e38ca8abc1790a5e45563f981b722a71ec43c5514da2a207b4075914ca2a300b4018823b0119453607183468fe7118c8a8431597861294666801f00ca35f40938e371ede1dfc81b87831eca13845738aeb229a38d406e844521a616142bb87f3093e38e46e0880d01661a2c2de8275062a1acc2ef85e30c421b8a8a8c17900a545360328d7d094a33347b7877f206e049c00f859d01ba45328a7c4a5199a01946be800d20754536055808f003a15bc7d085889d7b014c75e803ca297023c81d514986fa043a8a3c46f08ad435e01090d6a28b173c79b423384b6097c10c83ef0595062e29384e480cb01940c5823322870a2c02651418536013289fc03d227b1e5c3c0513b8b2610fa89cc267007d08ce032858104654386263812301f5427e0bf88388f2b021484f42338f2a44e407380ed01ca08cc8708071005e092c10c821700be00740c290c684672bac5738795227203b4892806515d608ca89cc795226f01c4016513586b6092a899c2ad04b544c6231817f00ad44a604c80c9040a00723cac79518a90dfe362837e8f2b38d45e1818b00ca2b9c57585871b82008489480d901ce333438e8df904ce089c8988e31026a079c759877f00261e52898c57b093e424c34586eb1eb213ec12281d9087e10ec01784711d3d1c7638e8232a2532f0c03285871b82008471a818b15ce2bac89484a5094638c488e912b1bf2099c113803f1d661e0c3bd80130f7a3ae41008311019202646938123103638cc897c46f0df944a65e180650b0e370471a8ccd225244ac6fc8267044e3acc0f5801d225b125c253512b810a00b2894c0650b0e37042bd8e351786062c5738aeb093e424c88e868b0dd63d6427d855b1c761aa4351802d006202140e58df904ce1904894811b1a4e3c8422b8f6108e23a7c21f512992d217ac4a05127832211dc7da512580e211e41638f6b1f693dd623c8f74a247156c27d512186aa0c8a88fc0991f4144762e385c50d15446e19180c8a233024408d881aa22f0c9410851158de217c2889c099221544467ec87fea21f424c34585c708ad44361628260a21713741be810ca1ff118c87f510986b21ab2883c5c321814416131803ea207136c345510182363ec287fc17f00a5062e032818b205701e476b4ead903a140a37ec457056315ec24a84d70d15062e0328ae715d6161c0c580650b0238d42bd8bc30b0e370401085c90dfa04445738aeb056211c438e84571bf21254113868b0086135c26e877b1d6638cc6938eb90026206a158c0650b0238d401086fd02222bac71c82331bf20a9c113862b1de6010a0c5cc55031601c4016802f0b0206fc076805f057a092a0c5c0710562062c02f48438efa010a0c5c071037e063c0c5902a8e3b192c23885c3010a00b4017843b01da039478f8ead0e3a0ae430b4233810a00b4017857b0b0208cc2cd8842a1fb0a5402450fb8ef6010a87cc76f0eda43de35f8726a1eb0fcc3658726a1e715ac2cd50f1892612c237ec2630dfa43ae03c80489d7703b475d48258986209286ecfd90079)))) (q (q (ReplayFast.packedGroup 6 0x9c46dd491584d6099c6e4491184ca2eb2214c42909a61334488891507e2094c7eb81ac922b244421484d3099a26540d6834501a247bc126801c922310a426984cd08aa2444817825f04ba0c340fa82c3035a0d14849491189a6133421186f507a60f3c18483f1035a0d1406891f090bb0fd41f88fb2901b1ad48d486e3101a2172486c91513ee243425c891093ef12f425d89f6922b12cc25a84b7122926561a083f523dd103e1678213081d216622f80568eef09bc134826d1745113e347844e8b4b1ddc42c459f8b3e16942d38994a3e7092c0184a638ad610f2530c45508a2297e34e869b0c2528c652f82df0f861f043be878714622b9c5308a629463284c8988a3094c304840204a5f95ae2984523909f1441182653c8a5f14f62a2c1368f4505be285c3e1877d15cd10a62148608a3e340b4849460988a210f2214c1e3085213c426984d1084646ac34e91ef0c1216bc3574eb7a2623adc40d51ef9f66402c18690928c1318443048764a00b021c802504188d641028f6d1db008147ae2de845d0fa947a631e847ea3cf05bc2548506a3cb09bc31285e0a3c702448ee84bb0155478684e80f6a3bf01e401651dd826a46ec8edceeb09cd1f5e261845b0fad47661628deea3af04541378040a3ab04bc0db87ad0f5647063be8787238200f28e9c0cd0059474640784e8a39f11b424551cd8522012a7c1cf830085431626390c4a397172412f51c988ce122a7ddc4771f75471e3d38818884b039c20a841f084a446c04b823ca38b3d5c23f431d81d60c7406451c38f061e3401f91c18002014a8dfc10d237b006c12f51bb803e04d401e5025805a00bc0669024a37302648dbc37502193f7623c8fdca36b18248d9c2210b35087600e8f85043a0d1a361c6c10d86115a8d8c1c300b606aa8d7c3e50e0d46b677e876c98ab008462a50c98b9e43228d5c3e720d546a635a8706a34f170c2f851a5899a468e23a8456a34311d47e3519f804209d401f519d800200f28cdc4490bbd46661fc8726a32f1f5441485e0832b0654787519582ba01327aac1431e1d3c46097803c9c73134c0864e339dd21392718c13b1e21064623b819100c137e62e385c5093e1a2a6e0c42b05f935f63c788089a4f05c40294ccd9eae00f262ac5df1d6a00fa575c4c70fad2b9e00f803e84870b7402b806d8f0e1f02032c24300da0444023806918aa01ec6fc804d05163f5457591930b12434c71c8465054e01946668e3300ae3d546e04065848601b4088804700d201340328d7d15ce2bac089812b1a4e38c4269849f219e1a2c00e85d306fa027422b8261021611bc1fa81aaa32715bc2b5801d087e10f42378f609f3f03ac7cf51918a9a13ea8c7c46f1e3d46362c98346a317444c345518989b206aa76fc0991dbd461e21d9185893e12c2886c5cf221945fe366845680db090c036917f00d2460e413802c9d5b135c7564e3380ca35f40b88d270486050c0328d7d02de05e478784d91c6545fe121806d15ce2bac8bf90d78286026400e856f0946435a8bfc0651afa45fc719806d18aa14bc0bc81a5094a158449180c30062240c2db9181897a26228bfcc55048601b48bf8d270286026426c8edf009945fe0328d7d02e201b401b8ae715d611bc252843d087638c42b584ad098e14ec34584e709ae203c22b85bb0b9a25942328e38a2fb140c254843aa2e711c480e4eef854e015a76fd0cf003938de239843d1dde10ea390c4651dbd1b2e36b854109d9113e1a7869287e713ec360868a858f024484a42958d960fcc390419989a606ac0cac3f1021901b6121806515ce2bac14a8e31089e01a4023804902ce45ec719802f005a08341b0806d08f20b1c7dd9173049606540cc824880db090c034804900ca35f41318e3900da37e48be828b1c6d45f67658f8722d516462398590a2f711dc0cd8fba889f113c14a847122f3457c21d444f98aa0a5471880651afa38e42538493092e10ec21f801d08de3c647198581089e38da87ec07b21f9113e2618465006e16f47f0916b0022113a8bbc16f036d37062c085851c6e37048b0c2691d95457e24984a6a2b305e42949154a297137426d90cd8af61a2a036c06d0485113e774844ea0a71e247a98eca9fc345ac3f98ed38f1e206214acae715d60a5421e849f0ad6424c3458ead8ba6115a71ac79f1d592f0e829802c84a33f74266825080db01b476a4295848633340328d7d15d61164239847108de315471c8e3302f2037429782951bf20a9c0db915300ad0a5603d8f0100920a5486642b580f63b52121c0651afa2f0c1218c5508e6452c15a8111022a04bc6938e3101323c840cd81950876128425842b5978645e471882b50042090c62a84731da637e401e87811dd21ec43c1883b229610f42c59177013200740f591591fc238dc71a90d31ee2458471c915f00ce16f43128e33054211842ff5177978645e471882b5004201946be803d0f023ba48bb8d26a2f312948a5cbc3056a00848a58ccd178601946be81270486315423982b515ce2bac21d843d1dde15ac24f807321261a2c6fc845704ce16ec2e3901b1c6e38e431288449fc32f0c15a80211da637e401e87830f7a099c7f05177898e41528bac03d0f023ba48b54ecb8b7a3b2a769c2431da631528b0c24318aa2b9c5758195033245841249012a2e701cc030802f032a) (ReplayFast.packedGroup 6 0x1f42339228a623033c21d530f85163fe2986c54508fd4c2e72b85bd054e17fc751c58b1d454c262218e50a02b0a8480a5307816e0072429c4c309d11de63bc88530dc5193e235864e858f044c16350ed822643b2982cfcf1ea6139c22685dea03b127c277901c9ddb173c3288eec9c631364718530388d23b9a980c5c904b54bfe231923aa5fb119c773502f820a40ba93cc17908c614a426192788903021c8e492fd090216b421e52fd810e4bee233848ca5e3152c24441c7a062473c0e3802ca2db130c8b651398b7a187c2ef4ebf8cae3afa82ac02125ea2c0457f81af22721e0c3bf87811eca40dc7748ecb1cae11ac97d90551c8a129424f8cd7248a049c06e8c6101564bc40488e4d1e6e34ca82ac12f20a94bee7658e5709823f1a97cc5870b0a395472886370bbe113482a52f7a5624bd613782671caa161c6e652f384ce010a978c17908c6049c7b7877b0f0e435402b8d33054e134c7e38e56a2ab05e48aa52ef891a1f662da802e8e0f0f8c35e836b0fb21c1a976c099020d4bae06780eea1930acc86450858236047c5f04cfd99fa42123adc7db0d6d0c66348831886bf1d6c1af86aca5d303340d152e782b24b4a972c63517754b8e1fb87248e131ad438452e198c205fc72652df886a47ea11ec18d032608f296ec11900a14b6e3c3801100a54b666be91309d633ac40ff52d78a9e078a96ac47f100620043be878721b1499e26392671e860102969c6f509f54b361aa820f064d03de96680f686570094013832aa5a310d437f435986b21aba967c7e30f014b362238052a5971984964c6f30be14b1e05492c5a27a010a961c6f70be14b06290847ea27f44fc05451d387ea00b401791d3178603ac10c8346a57f119c21d4ef185c63bc402052bd84420b2a95dc7170326147295cc33f09614ade77d8f03006549e693c8502a56b1e3c41152b38a5611fa036c05700da0b7a958c12f00813f761628fdc86370c6c11f8210a55f0b741a882dea55b099483352ab82c24a3a954c14b00994a9e135813900814a960109138a36f134c8db529d899a11a494e4f9b89a605347cd52a3868e41dc1b78258a5430dd408351b9828a46e294fc52123d94a762a5851ca537050c023524784ca491a7f3c4691fcd4a6603682dc80970a1c025529782c24a56143804c9e17020478552938a7e11fa948c3fb07954a3e14b804ca51b11cc7a5843b02de12a4281528b8efa1e7c01e800521294a262e7861aa50f03740db525f900e497c41d844d0bf94a161bd8258a50703640de504fa09e13a2940c02502ea014a93fcf19087949f6233843ca4f7119c801527990461e3c029527784b249d600d810ca4e7131c0b880f8a4e305c40489242a4df0a9c77980409073131c41c51cd82aa4732028c17103721eb43d5879f0f0e015c0288447001a03da0c1c09d03060422936c131203149ae1908210a09b0514826526982a2108c1e941ed846207b41085267824603da932ceeb00813bfe11d8efea4c70a642e492388afb15f43455261a38a46ea92fc473100e200441d87f90a0a14040b784a900ce1104150858b0c054976292925b88b611fa92cc6df24af16f47c1525587861c02929c4790b2a10f2928c45d0c4611fa927c37504b9493632d848ca4970a14830524990be1c22923c40105c5491603a8bc32061490e263811901ed490609885290986426a91fc287009148f682585dea477130c3fc852902f245f291cc1ef246f0dd412f523586860cc40778030a46709bc01f52318ada48be756868aa42b102490a522d889209d42ef522b81aa12c2914c02d0876489e0678f6ca1bb13a486e8818a44b12b425352238aa2197c2445221a3b6010a37ec5c90df9487e0348048a43b3d0c01e5213825e47b2908d2132421486e1898265126d486609981271b05485e09090d4a427101490952158a8e06f2909c4031aed48466c184091c01483e2e790c0a41b049c0948bcaa4170c4c47d520588e610ea241c43b090611bc2b3520389a63e528fec271008547ee27a86f89ef70fe43924ba382c20132518cea3096102e605c801c938318f431c8e04934f11f445e499b87360e841c889c0927324e41c38937070624ea1c3c939070e0e344ce40fb8122007c5d180fa927324e44cd8397134d27de185830924091c8e48a8bbc8c2b05641e7460d8e46185a304c0cd035913c606283268197032c00e442989a6133c21480e701ca028c30a84f309e218343b487650846191c304460d8d363dec00e46098c2a47ec21480e71e1a3e1426884d3099a130422a91fd13ee0a8416292030c1a19f453083fb0c3a19342c481ef04be098c5188608a413117c02a5207857e0b0c1a3520582b2108c37a83cc8c2b10a41b28699099e1abc326861502b2108c37a876b0aee424c7958309079918562148f0d06ca1abc32686991ef6134c22a84510b5e185430982b30e46097c2c08fd0a4070afc1618ebaa1ab3ae43c3846321a948062218bbaa3ff110c70e51fd8e4646ac3b451fb885619543b751f99ba2446468451f7844e0c4c100442989e610a28fad1311d6e1e240028842a3df034c00e4f7b861a07d484949f793ee47ba214c4d308a210a416289f723ea3dec81791eea3eb10a4211807103d147c62ca844097471e8c3c0804293ef1154228869d0d36186a4cac27704ea36c248ac9151c02)) (q (ReplayFast.packedGroup 6 0x200c1828a6908be0eac51b87a51686110c5a0858315b60c1c2528e57048e00c4594847d01b2039c55992b1025e47543c190a502f21f945468b371b0e13648dc8af8860b0eac51b844316820c14180801f15ce1e0c3de858503fe2b1a3d0c58315b6117c3d047a588863c023d0c61d0cc211fc2a18b488b070eac51b83050602160c563802104ce335a2c1cdcd0f42160c5a147a188be0eac51b863d0f421df4401847f0efe40dc3d284a514d2007c1838301097602ba3d0c3ab146e18f41378ae714d2395c40187a11ea63b7e2dd85de9caf117c23f85371c091e9629b8b288f430eac51b826f08be2c0440188010efa1e1c95290d9158e0a8479143ab960201343d08a691cae2b6c5808303060204440a7815b028605745598af9151a2ca4200927302e21e9475c87e50f560eac0dc86d30dbe1b6c29f8b4316922c5c2e48e518cbe17c23d0ce5715b62c041838edf162e117c7288001009a0124088807915661e845948fc10a7e2a340a48af908020c1c18080dd015a06f4770d0370f5d1e86088814b0f422a32728ce5102223b7c58b845f1cae2b6c58083070602012403c8ab301621e5c4028ee116524a4c31e864316863c062c08b409dc304440a58157151a2acc3d0c0dd0f413b7e5808ff89d5f01ec7804e57960201ec0244e558a7e139a728cb01009939160a38fb696032c0456d8e4504f22b1a722cb0115b609f451b802104c60c141808eb116022b6c13e8a3700424412580c26316020a1c145828315f22d0c5638e45004629a42528b291ca204440988f451565394636f830306020ebc3f287e3102e20bc726c4eb089a178a722cb0105162d0c1418ac704c60a1c57c8303060a0c040ff87bb0fc6391436f8b291e1a2acc20083a9022204a408b8a69151a134c76f4e458f7220b43dd87e306060c042f283af0c7a04447fe8b169c7701f493e802f0b664bea580ca3704c60c141808b0115f20a04563802119af3ac49524b0199ae2c5c22f826316021e0c8e18ae7008205bc534812d027204845598b2924062a32702c4a51651361e181830102721b7c1d74b0184c6335c3f28b011566361c3de8305060200c41128e05158e00840fc4e05962e09046e6c4431681361e183830101b2039c534801f02664b1a66bc263141e0bfc66b8d87158d2c061818301025a2c026c3c46708763e8424d820d21c600c4699cead1e3d335e010830506023ac401f4c6189a243325e7c6370bbd2c0620083a88f430c1c1818b01146e1e8407a909502de05c459b8fbb14a91e8618383010f4240dc0564b01860e0c0400f913e95ff04fc7704851805a214401745e9831217a23e6c27b06de0abc12c45e989b204fc084448195fe2c047288e3b0bd20644630907f179e120404380891b0e381497a87cd1c8a129424f8cd7003e049c06e80430ef61dfc3c390370156003404887211c9a34ca3e6d07f179e394471d84810112381497a80871b0e17a42348b0115fe1f3497b87830f023d9477492f91b9a415437e8e549c9b3cdc72b44819c9a41fc5e78e511c7617a4234848b0a9639142908fe71b0e123457f8b0103223184240802d005e03648ea81711a66136422b85e70ada16241038ea7017202842534e4d9ca238ec2f484690916152c72287cd20fe2f3c2908aff16020644630844708ca47b472b92f51d7e38120c8c07520623abc0c891d28bd3394471d907f179e39342f48e450f9a40946c3916b10323f642b192f7007a381400080891fc2473c630524589864772812d02519ae17a472287cd1c9a209483f8bcf0bd2391440c8fd9237540967288e3b2007021c7f547cd9ca238ec83f8bcf022204bc09a81231b0e335c699808701ce026401980c9041f083c89045e99c9a394471d907f179e129466b85e908a2134c277848b1a66021c03a92e1023649122f4ce511c76129466b848120fe2f3c5808aff26460444093811b1b0e34cc04390030ab21f34247846b09f6042c2f48187204a19ba991ce4d1ca238ec992932320624b846308d3302f2361c0a087cd02154c8e7268e51264638ea992ce511c7605bc991d24524f7021c93d5245a0fe2f3c7288e3b094a335c00f8d87248a14bc06e8c61263f45540db931b801a1eb43c980aa8f9b021c2ac848f09f61b143e6531781123b1a985c663091912067288e3b09024c2c7028e511c7641fc5e785810b0a395482a8dcc890312046c34ef5854e3bd2985ce511c764c260448ed09ca34c7c2218e51215638142218e5126121df4401878310764c6c630845f0b0239544e0847f0a563934869930aa6134c2498f907f179e4c5c702879501ce335c9918ae6a62f41fc5e792a51b9a090483f8bcf263e00c40739316a63f361c83f8bcf0a8a110c728858121a6395472b925110061df47b78cd7094a4c7c991c5811caa41fc5e782750b0a3732990c26f263b4a4c7ab92b0a637110c72890d31cae41fc5e7931d1c0a2bfc2c08e371caa01c41378d870a8a4944401877d26364c7e9588e44a63b2bfc039c0731c6d4c6e83f8bcf094a4c5e66b92f515cd4c4e2a29286a0ff4c5c6c38079262638ec83f8467207a4c660e8802ca6274c5c6c38f0d1c8a14dc9895317835e4c54032854526254c5603e8ffd2452030c01653138886394486985850b02395c6e68e5508ba188c2de847f10063d4c2ef826304d2012403d8e04a453) (q (ReplayFast.packedGroup 6 0x43a792c0e71e490bf614682fca0bf04e482f53b9a332078a837c27b05f13bb6238858f1dd91a5e09786958dae41ba2fec6950d2e17f29dbc4d3029a13ea995c32126554ed603a8fdb23a640c29d9c557204d4196130900b20c94ec608d803ca75f118499953ad822a06da429c52910a54eae0a09326a753108c09f81e2a74f04d436b8f82a74b3b2c4198fd924654e8e18a90d0a743189431b8e6ca7374344081801ca43b045490e939aa73f18742f2539d881206f2507c63b141d4e6e08a90949de73bcc919539188ba4e429ccc5d304b54e5e2d98670a72b116c748524b88c2492a9c9c54f099a20829c8c5bd0bfd4e3e7c385e4a71b12a40b78856a71709b436f85e4a71306147cd53878dbe04942744583827e160a9c2c3d3049e0f329c1c6f50edd025e04b801ca7031b7c9a347758eea1dc29bfc16f20e94cde06e9336a6fb1ec43e2537b87da1c929bcc26d1ab94dde04b92a2a3e311e416287ef23e2019a8c8c4cd23214dd61b483aca6e716f42f0467984da1b7c0988678a2cb050c8b2528988f21a6c34e82c52511430e07590c2a6e33d942f2536f813a00729b6c53f1c254dae0348fdea6d3001492153679f520b729b2c645141d4d8e11f8231068d4d860a2810ca6bf03341a3506784da419a9adc1ef26b54d7600e809720ed040e0688102a6b70a04935535982e64d329abc2811f7d4d5631a86231c4d4d4e31a86391c514d4631886431d2d46367b8918d0879416602d9058863f08fc18f4f3982de3ce29a7c01b0421416682c8346a69b045c80c534b88e6329283ec26d20f94d2658b801c9f63044c7d85341898e4d029a3c1bd102213b28cbc5bd0c4a465a7afc3691ebd4cc699885e4a68b05747ea5343802602c29a0c11909cd4cfe066809d1e410b2616481a11d514cd60f79334a67b00e4263929323d6200299dd29312ca200299cc09d021d4cde09481bca66b0dd41408258863f0c7c108533382e613242815331a65a0b8a7c4d2410dbe3e22997c28702920132996cf530f854cae04c814501914ca60a5932789a6042a925c0392495441626c9104a64b0fcc22b41a787d610b2081c3f10206069a991c40905c548f691e91b0a5f304c429492411022406297bc5ff0ff620a297ac12d0371459e2699166a5c3150420281b8a59f04b40998ca2a58f04b409c8d88a58b05b48828168a577131c09184e8a543107c1e94ca58d3a1a7c2204ca1994a04e409a8ca0994b35fc0998ca4a4e7361409c8d9aa4cf117422d8e7a9b4b149429e8da4a4b73e1471b5259825e45aa926c45b249713243ea5239898e130c69b40f982e603e2911c30f06160432901c0d1019a03228fbcd61024633d273ec5330a9239f28f8c16f0e0614128eac4d32371473602192cf0751470e96280b0a13f01d484f51bd89ba440a86dc25f21b6096a8d8c53324b517ee2e485faa327006c083517f900649728b4d1c5007944fe23b8066a20b02640874f6b9ed6018286cc69f01aa0d1a85cc6f702b23d62856c11b01e9429623090aca13f11b4926507f819a03ba183c449060d21460428850a0bf09dc92c5055804647da207c351081d409633e91929f8304647e04fbb823242924b2c03912c93ede22f90d89337048c933438793360e1a7c5c4c9213d03ee08d80fa9ec309d462a4f37823245a2300c6250c013c0601a8f8a9d9304649394e578aaa4aea4cac26f132910a62ad842889230fd48d84437886e12420e3c087038d38160448ebe80ff01fc8e64dcd88d2488a6c3c28124712d2603e923e968711c48f84b4183123b2259bc11f20bd2ca62e4924a89e30d5c2784b178d3e3d8252ac2ff14a92c0622985f095f31c1447ac8f311be1d0447a4ac7810a107c17e4ab388ce28da546c46f22dd29a6269814109f528de044930a941f102416f48b987d20b2a42dc6250bfd215e26185028f4b05bc08745fb86ea46f408343ab8bf21412183c4c30a4a17dc2fd925d10b61412182c16f0b050c0e159924e85ff0c1458b83ab146e2c0417f8303165212945348307024e49ec5594307875628dc1828b1716020bfc1818b29094a29a400f803c860746ec5348303008200f4546802115b62b1c13787a4860704bc8018ab285ff0c1458b83ab146e1dfc3c090371dd2215c594830705fe29a2180c4691d590bfe25183ab146e283c17f846724fa15ac34587a10062030c07380c5156604bc1818301104a2cdc26b917f12951e862b587a0860f0c1c180801f026a02c242bc30706021294534801f015e036406e802d010e2aca3d0c5b11d3d160e04c92a0860b160c56d83051566110c8558b40860b0eac51b830514d2007c18383011ede049c3bf903701ba02a2182ce05075628dc1838301060a2b1c45c8a69003e46ec09a877f206e02c2182c85710060c141d58a3708be2c0413a827116862be42c087a10b922d042f886f3169218fc66bc53d08fd22e6182858315b60eac51b8b011171215e182858315b60eac51b8b010efa2a32070c32110ae03840644a8da37629a450782ff11722b1c010827504e200f45a18af90222048c09785c9151a2acc927809906ea2bfc156831d21724bb245cc23b11722be41908ff0917309dc3d2c58716850c162c18adb075628dc5808301060a1df4573803f008229a40108ac7094a2ca4958813915662be40428321117111f636985e4860b) (ReplayFast.packedGroup 6 0x134c88354c382f2149426184e7101e206477487870f66201402b81b905a6497209ec13d1e89530665a8a631bca49146ee512f82662112531d12f08de298c2c452c58b8e114c8668493087544be2e48ac3158a44ba806d2c52019451e26c9146a97f007c8e7511d893e4472a5ec161290152ee0889142a9731eb47e784e6a96f1e7c3c3909ca96b044402654b388de52c621e87a1005d52be3e382dea95b1624a55c687094d52a62e485d18ba21622025c1610095529e0ad8046a94b16f4312907ca947454c46e508388d2420aa4fc54308fd52760cd851c9f9711d47e547158aaa1c52822d0452349473e2528cb48d2f09bc95887830f023d947748619089a1a5a7a5cf4b187e117c6e984631bca11946f784590876473c6f686490912142488351cf9e9630fc2328def08be374c93e85950baa1622820c55120813d2e7a58de508b6374c8e78fdaa3b3148482051cf9e96379423091d89e9752747a58dd308ba37bc92985889e9701d47a591cf0a1e4812a4ed49d1bca116c2308dd31bde3b04a4e8de508b6527aa4ecac51586527403a8dd308ba37bca50c2b1220d527e03a8dd2a93b280c6e9845d1eea37ba9aec63108ba11fa7f3c0871fcd280e5628ac3288d279e297935892a30524947494b80821e0c3c08f651dd2103620685e2927309dc02087811dd249da3a6c13b013244a43a3cedb00390e560f7935c870f24e41c3839512960e144a64395872a0e2c4a847398e8e1ce44f1873b14051ce639c874d13e11d1e3a487470e66279aa4dc0cd00c152665e28b6d023e2df2a4bd3eb11d1525636b8f8ea927018c1fa8060a9231af41b5548f829e3d129cec1230079126e2a0939c81a7126c06980a2916322d445982d311615236239843ca00311d4800548b828251fa9b2c53723d9491629292449f6f200c400877d0f0e3eda3e7c7cf10bd1c9e39387649f533ea49b254898c863e428e5c289061b0c3418591ca91bb044c989433986720cdc186830b04b2097c2e782ca9197232c468838f11b9470640191c1100150fe011943ea44720049285189866e0cec185830f020e4624911548785d20f2aa42c14d28fd520e23d8560a9030a74026547f89a6488aa3ec275233e3ad675a93bca8f711cc21d9479a4fe4d2299dc1192675002e005801123d551de3d581b6a6c302641bc9360a4ef04c493b54759f261c5e3b7876b0d4e1c5c1a3547388862f7aa38c62324a2201c40487b3107606dc79c93908ae315c42cd546f9cc214a4734484f84f6213aa36ceeb09d951ae13b8d5ca23b44742f85469900a4a4aa33c379021d519629f9260a8c71b4c276538388424e0a630c4cf18c151861ba83caa8bf15343b5849f0e1e1a2aa2ec47722dd4876299921ca8b7127c887545986d2043aa2bc5490c5a11faa2ac19b2209514e04c93608d2b131c08c8694a8a345b4414544f8dae4f7aa26c4210edd512e09b92778dbe13b2427c4d3029a49da1ffc3ff109d4fee00f93faa89320a49de40739f0a01caa23c1c727691e9e3d382c69c6b132471a9100a88b04d40f3924d9dd6209290ec4c902e6045401a8461243a00f400a877b0efa1fe492688030a0a17d48d84823804247f23d3d3330f4e208aa21c965101d51060118129062602a2986c77d10064c32a1fc31303fd3ac609983131d62010aa1ed04b27791eee3cb87baa87714fc2928b96a873117422d8bea9a53046c6945405825e5012a1bc12f23ed50d608a8d44992f10ac2ad81e89927324c0908139192d326608a8127193150ce0b2888ca15b024485654318dee4edaa17c2750b7a187c422542d802607faa15c6f5276d50a6377868aa84f053499f49a7934e22fa73ec53f1cf950962a08e58a84704bc66c542184f6096a4a1c3991285507e8e2803ea83b0d74077541b9eb6077a612cc25185204b462b5285a312043290cd219194e04b46695243855e4a1284ec171213a490aa0cd419025a04e46cc54199b0604bc7204ac782b2107c14986f707a64b34563541786860cc4077527786ea49daa0ac375021d504e09190d4a15342a486d54118f6e07e2a07c27f0be11976123865d05262b1a612c12f02723092a06c3692209502e0a8841f03d150260b98c1490cb117463e442581ce219421254078db613b2a02c1151a85500e04c813b019150066cc81231a014ffe26c91b8a7fb048c69d52cfa59e01929fdc12700853c3e0a28f0e8b731a7434c85b8a7f30a849f753f7855e104417a53f58542015a8dbc23b26b508e60a691b6845f09ec9f9409783de1f349ad822f03de4d6c11c8097068d49d61ba924f04b2115493a52f188d24bc27e5c71305663f2a9f7c66727dd4fce8dc8455249d4fc6146926aa7df108417b53ed8db210141d853eb8e0641cc39b873d11c9024e215866701254fa609c81211a694f9e36c93729f1b107c7c651118b7a44429f2ca8f15220d1a9f1c32707914f8636b9372a6e34dc43c153df8b7a18842ee53dd9e5e0f329edc4c309c94f6622684e4a7af1b6447653d58c4216f436c81331f054dce3109372a7a704cc02142fd883e0bf29e8c11110894f3e34c869b0ed94f360c4813f06ea40329e5d3cb03d141be159906ea79703340f253c98da61dba9dfc66b277d4f1e77c876ea78b1b4c9e1c7030ed54f06805868aa77f022c83d45e18b7a188c2f053bd8b7a188c2ef53bba37a))))) (q (q (q (ReplayFast.packedGroup 6 0x7827aad0eb1b0201bc0328e4b0c461174949880310021e4c3cf8787213a34ac024807b1bfa1c847778001001a002c0b784c11eaa3344943c12b2075479640194b71001392e72591d99c8e01bc802c44300c9392e8698e4a9e7705c449149618886391a45ac1571fa9194e04d90e281173c2c7fe8ff9005e00b410681d10116123c25385b50abb1a1c2c4406f8aba2f1c03e806e8bdb09a40fe406f80de12042f5c46725f6194ca58408b8bd6123a037c55d178e01244b08e3d00de1b5c724855d05162f1a037c06f1c8e022c32087290aba2f1c8028f091b8a089c79d86a3009217b44758f031169401639489610e023cee394806f1c8e1a8c35488f080df3cec0378e4b1db2157403e8bc680df119c2ae8bc7011616047248269200a20bc4198ee90f9201bc240866522c301f4246406f8aba2f1c4b08e3d0dae01bc24580470a42283e08884ec80df15745e3808b010201bc6c08c59054e283a814c2831ff1401604585851b8a16048b08e489e7716146e24ec1881212022aec08b15e62bc42ae8f3b1c8e4014725862b1d82392413791cf0b7a20a47c7878700021c84a238c589d83022c79d8e47200a392c3158ec100ea31641538f910b0e3712760cf3b1d82391a802cf3b1c8e47646c080871d8247646c090050902021c79d8e470aba00ec04582cd12c23924380826f11820a7c8038f3f205147668f291d91c9147964b08e3d025e1574045853b0b0e3714a3692a49e773cec2ae803b01160b344b085d504de47646c08dd3010e1c047e888c0a3b3022c137855d12c238f409792b11c9b1e0c3c08f651dd239328e7c5bd23c915764b08e3d01160b342ae8e470b0a16046e289151c924a9436b878309023d946e98ecb1b02392c097846b0c9e473c7e35159898247b22aecaf315e2511c62c89611c7a022c2ae8d81025e456472485871b8a099c11392a51d661dec00787870e42392c23586491f8e12248e7c4c1253d45664b08e3d025e022c13786d70c6e4ac424087831eca177c765844d1c9647648f6455d92c238f40438ec11c921b5c240855d23913b065798af1288e316404585871d82371472591018c5641ee1538f90a0d31904991408b9bfa02240458e490cc64bea335c5811c8d022e045866b25f5022e2ea808b1b02258471e84810e02150436b856311cd022e233808aa0c309d431085bd2929022e04589611c7a4bec98593bf0cd21aa472484810e02391c36b90298d4623c24b0c96124f636027a1c28b1c9137962328eee92c312946f28d2b1e8631640b88cd101ba044c81481b70a42119c4b0502999a206bc3d6877d1ede48a45e3496199a203746f28d2b1e8631640b881af034a044c4b0903d02c5258649188f70a8e12049d984b309723c7c77c89609e9741a43c54f43835e2bcc57893b49e7716047244de595e62bc4269846708ae37948c3843b0d9a027406a810e9e43027421d80d51e41379624f9028840b007401882052241377628790f0860709ec1814dd3810e199483d4dc7850241826dcc27704d638b20efc0e702a2077a6b2c13910452656010803e922b265448a460987ea1822505c26704de377a4f7c3ef04bd21363448f130e671a24505472d8e5a3c4c344884c8e5b1ccc39d872d13dd28361fa82ca94171d1450646898e921cdc344484d8e661cac4f546898e82282a19dc33b0d1212c23fbc7f71099343e197841307de4f8a61fd29900a9280e297928680d701ac6e9846714052eae09591589407343c61f8a03175601ac9148dd29a1f280c5d5806b1ba632d603e9182987f01ac6e98a0317560204245808126323ff2531d1bb026a4932501cd0f1bba298c6f284c3140630fc0358dd3158a35940438db9196a477429091c89b7301ac8018dd29a1f52fc0358dd324f6280c61f8d65094a32d409384a5196a298c6f28ac382f214bc06e931e940701ac5018dd280d7298c0358f4b175653042518ac3187e01cca3d9205291a12c41228599066647ca561c06b1e962eaca608ddd14c637945628d651fd602145618db8958b49640978fe1103200047ec8f109587013c0358f4b175653046ee8a631bca130c295847b158a2b0c166808d0b96371c41291ed101e3cec86a81511a1d371e0358f4b175653046ee8ac51586044409c81231b8e343e7a18d0e9e97172c87e8db900d637745318de51e960a2c8a18049022201e40348d65298630fa7a1c09901ce1c7418e874d006137b626e93608b9740942c4406b94c637942e58d0f0992129465a879d1aca01ac61f817f1bde3c345d5406b94c637942e58d0f099214ac7a58ded1aca01ac5d584a5196a007c9d8877b0ff201c49464def803e44047a193b09bdb298c6f285cb1a1e473c3cec17311ba1e7416345cb8b96134c5318de51e962b145618ded187e4e245d58fe5027a052c03d804d1aca36e41318179093e40948b985891bde52f41538dc7080201b29c4c4a5196a172c2698a631bca14ac23d8f4b158a2b0c00f847f10061df47b7803f007a127c8128d6504c6044409991730d1616246e385c722461c7433a92c29bdb129465a85cb14c637942958f4b00e637b45d5801f08fe200c3be8f6f007e35949c48f3a9be3049c79a8f6e9bdb01a47f245cb89a637c46f686231bde43042e58588a2471bc48914df18c3a2b1456194c51bde18b43188df11b721bc4962940ea98b) (ReplayFast.packedGroup 6 0x2b8c2c851d984ea211271bc78708b6130c0348e3718a546769978480a3170374876517d8036043a892c537088649447149119a1a638ba887c5871b7d43de24b8495021943ae05c8030a1673ab485849c99e3e26be58b89a59d4e00c21cdcdb926b612021cbc39707360e9c1d089c887370e5c4d783a513390e5e1cd839f072e26927bfc3f721ed1ade1f086b69e870df4832468f88a2114c36841a98d1e06a422746898e5a3c4c34489ec9e2f18f43118e029db33b640df4eef837e01f40448ed98eee24545d94ebf805a00bc78f87a1087d3ade2bd910e9ca7494c849849f22e5393e3f98d7d2361390675690cc9c03433481290e30b11333e0978127199d078689381e08e5b1c0c3964ddd803e4ec26e9c27b27ed372631e93a09b4b18f49a84d838c7a4d526c0c63d26a517ee14485fa9a6714fc6d2460188ca1802697c46b1f8d065604c819487c70f8ca484bcb9f0a511a248c19327250c0e2e78302819b03342484af781aa3772070c15101c12bd69e78f1695e7118492f43f388aa0fca461c9bd25c627fa45bc091023e3ada0dfc1bf00ca2bcc57b8af5116e098c7fc8bcb122a15fc0f788c31ca611ac7e385cf092a097c367868a916f06fc03288b7179601f47fc8e3b0b9608340174cd38a7647b245bc1bf00ca2bdc57a88b71186394c235927d087615ac249858918bb1a2c7d08ead162d230e0df806515ee2bd42f9846724fa10ec2b587a1092600c4699868a916f2bcc70081bf00ca2bdc57a944718ba00ec2c2829f19a63f9c0438dd300de3b642408e53054e1c1445b92e31185334e0df80650b0a37240108af715ea511c62e8d831b02010c3bd877f0f0e40dc6978cd3094a128c72090b1158a0c040374d2f837e01942c28dc900422bcc7008af715ea511c62e80dd015643b40068d2f0e42455c729914500dd2bce0df806508ce2bcc75f94b095e706fc0448064851f128c85842578a6e139a0dfc1bf1b062bcc2528cd30a8a03741478bcb241a007c7b78df10efe05bc81b90ed015634bc04784d3021e007412b8457228e11cc037817918b90a3e727807b051e0122727caf3093e2bdc57a9025212645cc729845d094a334c0df8d831c02393c024804d00d2052c62e8eef1a5d393e700826315e6127c57b8af5204a424c8b98e530c62117434584a519a606fc6c185d308ae11bc239806f18ba05e43ce82a71a5e090c7f2814b06fa089488590cf26520984018809d09212bce0df8d8315ee2bd4720853f1c9e2f2c8128f43051e380457988031f9e3dfc0888119025634bc66984a323150a3e03d828f1da2172a7bfd0251c822bdc57a882509ce01bc26084c708de115c697843b09261a2c25386cd22c93d0e7278bcb1c8206fc6c18049009a01ec03481111c023174579845f10062004a61879f0f0e01bc84e846f1a5e10ec0a1915e9c9f06fc6c08e4f007a00846e485851e85393e0df8d81007639046c1853f0ef61dfc3c0877d0f0e3ae481b87b110062bcc700807318ba117c84e8d2f0886393c123803101b206dc0b7817900de11bc26c843b019e3dfc669816d003e42ca7bfc46f15ee2bd47aacaf123192bce579845d1eaa394a579c1bf1b064a4c221863115e5392e91d92790ef6467271bc1791a560c1c02b41bf9c6e3904725806f0a4a06fc7bf8bca837f01bc09e8f4500f2477c0f08d2f037e074462e817f114d3dfe71b8e411c9601bc29284c308b647746698feb01ce3fa4042803118ba38047aa8e530c620a9c23f8fb7100224543c385851f3e44c43a68d2e9c9711bc21e8e4b19a6039c01887a11eab434c7a1c4431c9d392e237843b095a38dc05284a69c6f38dc037846f15ee2bd4724c43d093e391e2b5922e9c7b11bc21e87190d7e52cc3d090e91eb138de27e8e3d1c6e078462e4e3d9e1a2f2c3bd84431c9e16146e492a52156380271bceb90f0e3c345e5845b15ee2bd422184a51c9e334c88c849f1a5e42c40a085d306fa442c9d5801b02de4fd41304dfd810a3b446e2d0cb0b95360690c84a528312bce5798e529a57118c01b87870faa00443f94cd188b61e2c40f917c98b3188c9c84c138aa201ba42dc5bd08c2216a5e3c12308ca05c44b2877b1e2200040028fc095e7434c7274af1833a0dec88249619a2e01cc6094861858a19ae0cd913e8b2311c421e843b0b2a124c849917280df01bc725427da24a01c47bf41e180e21642037c06f00ca2584335806f00ca07845e3827d1bfa11742c08ed10b0a39240428dc51b024c348cf466b80de019431186290cd6392213ec1e1178e01bc0328af315e209f42c08587258a391c6e282272912099c75982a1054e07ac1308c591c6e01c49cd427d84fa16148ec427d83c22f1c724826f00de01946e28eb5254907860f08c5900d22bc471b41e183c23d0c725827d1bfa0a9c03780650c62078413194490f0e1fec3909391001e00042c582831b8a10fc7658f1f105a00c43dc886084fb09f40f0c06f00ca392c22e81e11c9243f40268dfd009201e46c08f551c7a46540a58cd11a563bbe0b894a31ddd3d5672590fd1bfa01bc032863102221174949880310021e4c3cf8787213a1c846958001001a050c81d8cd083c301bc0328e4b08ba43ac6c08f551c7a4654024804d19a201ec088814b1bfa34ac04881711dde1e243c687870f3e20ec40080f51f621804a2b84cb07c6)) (q (ReplayFast.packedGroup 6 0x388c5708ae300fa3ff47fc811104c617340708e2c8b9b121466580c12536349403b8e232106386c2638469091a1874a5384810dbe4e3c274439b82863f52182c15b252907160c6819326c503060608485199601dc711846f15c22b8c25190b2818301dc71180c11af63f9c8ec41918b86468a060ce290d0e2f0403b8e23090a332c5708ae3018238b491d80e188d20ac4251914c8183175470d812f1c5201dc71180c11b7e09d429d84431c2211a42e8915908ad030670d812f1c52121466580771c462b84571853b08863844234819118a615fc251868b1272135c24084571bda16ec2e68d25178e38ba03bc0c100ee1aac6bd40c18d0e386c2428ccb1782030408881230272349424083051c0238443438e1b1b02314c070877d100649743bd87f90f0e121466580c10246349404c81390902044403b8d7b0a4a116c261805710ae141425485f901ce0c7421f8e2f0062163c3a640e195c201dc6bd848519961a1c70d80c10246349404c8ae30272120457f80e11b7e00840888d8118a63804708852508b6130c01f919f04c638b42e485fb2372493c0b784510542334402b40c18182380470880771af61a1c70d85250986071469291db090a332c01e8041004236fc073858722520e6a0e2cd8118a6380470886871c36149426190d5038903066c08c5300ee35ec2428ccb02a204ec2408d2521aa1dec0208823221e36e203bcd8118a61a1c70d8e011c22149427e8485199606bc0bc85652232349403b8bc1011a04bc4538897028a03fc240843111a600b446b83830182233203bc48519961a1c70d8e011c2214946c08c5309fa06bc2b291191a4a01dc098919c80ef121466586871c36380470885251b02314c27e81af0aca44646928143112e45ac7008d8118a605e470886871c36149422d84c3101e3ba43c387f91a5638dc40280570a0a16ec717925d05421c0c2388076a23305e40d784fd01e2046486a81a50f56203c45389230372214c046804502b625e41ce84809b0336045e08fb580d2496a6c0cd810d0e386c88c8d7b1f6a488e3c08ee924b144662428fe919953ed67888021221d06160c28fb49b031a1c70d8485199638b47f48d7b1b02200c71ecfcf24b136063438e1b1c023844292925d24a244646c04e3588c604bc7254e018d0e38d46bd84671c3612146658ae115c638f46929223104a203c97f8e00a4471a1c70d812f026246745e04e3d8d0e38d42428ccb1af6386c5708ae31e6e04640068fe11c0338046294e35890a400c6654e01a0064ed2473d1eb24451aae242948f19951a1e24284a519950f8e3ed83e2890b12144738e1b0d0e49ec70846879c02239c70d849f0d0e2f0400f848515c22b8c0f08c53204a424c34591731c5e3afc3558e35087e1e8401881cd03b213ec36986ef0dd6120471681331b72188c92b4e359c46239c70d852b08b61a1c5e0848509522c5c8518d2502fe38d2355c1cb038600c435587a1121a03545184e0191ce386c24f86871782007c2428ae115c640ec7008e3d03123494048811b1bba1dfc81b80ab01b2494e237920d887a477e3d080309c7b12144738e1b099a153c237851c9c0312145718ae111ce386c24f91df1c7a38028efcae315c2239c70d849f207638bc2428fe71c221a1c5e085810b0a42c47168dbf0d7e188c2de827527a23d62473c4e1014a239c7089125894e423624992be91cf1a1c5e091bb0efa110c4018e290b0244947164687890a3c347a2813d1c36044469284c70d0e384412b8485027a34940488f4502aa120408880790092204c81b8283211a36fa343c48501173c3403c808a890b35ec06e848515c22b8c34388e72106497a473c687093e494c2408d7b23be2f04093801f090a2b845718e111ede1514906877f0f0238bc81b87b1207602cc99b85670732225c27c88e6a4a735ec8ef8bc1024e12149298e1b24f238447b7877b1d724a347118533058e34940a68567112d4a3693c8e1123be2f046bd92531c362b84571849f241a40ec7175279a4a6386c242908324a6386c2428ae115c6497e92f846b203a122a92fc4851d7d494e2708686a48b05bca0a4687a3be2f043438d7aa3bf477c0529228a477110c70851dfa3be47668ec8e10a3bf434c7088d7b0a8a38bc70884850092098c2c08e2d201350f49284485890a38446bd900923be38bc0348bc1241b3dbc3be88030a8a49442218e2d0b0238a28efd00915c22b8c8ef8e531c35477e2428e111af640240348bc10a7e49148ee8e23098e2184692503ba0364692804d0091c3635ec242808d1c2240ec8ecc4431c5140ee24f854501ba2b8457185850aee16046df90931c5a008c81d91731c5d40ee92888031ea61e4c9de90ed04c64aa46925009890a38446bd854518a600dc05284e10ad2129c24984431c521604804843b1c5a38bc339846f24a2188c2de8e23100621ec3eb44859af6121403e8bc10d0f386c8dd87811dd21ec43bf9037003e04ac0528ae115c640ec06e853b094e023c04880b309da06dc0de86871a4a05bc1cc93bb06ea1202242cd7b090a01f45e0801f024e01d48ec92f118a640dc71187af02f2280a8ecc07518a60374055800d22ae4bc4711459188d21222242c487090a18746bd85911c5e477c2c2865b1b7e38b42de91d9207a2f028ecc12723b1477e5708ae30cde4094a2d459195c2) (q (ReplayFast.packedGroup 6 0x2b2e565883e959b508c6514acb8232048c5cc4aa7843e007254dc135237644f4059475f8ebe10c2499c465232d24be4978932944b006c1304a058a5214946b749c18a563e024c9c183027204945bd47d18272048454245a98fa216a464981351a5116a63e894988b4710fc21d84711e31168634c869b0ec9167e2d1859f0b4216a44c9492f8b4216a449745a38b3e28142d1899692cf269c0d149339266168c4b347d193821f445b4812516e11f4608e87d0938304cc64949a7a50a041a2f5c6231d01154e13b86df12950eae1d58a1b145a04c451243ab87562bbc0968aa6875704bc09c8a9a8417082c1914183875635b456581831fce01920c1c47b0aa62b2c0c184431bfe1604869846f005e4e5c21e4553875635b456581830bd637fc2a990048bd72b2c1d58d6d030617ac2a980648bd72b342c085eb075635b45658183037e0a7c76c89a7117e15544e04acd83063b0a4d3c29f1db2269a565c06f0bd62ecc1d58d6d03063fac65e802d01ca298c6fd918708e23afa313c4c91bdd1816263881b0a4a458a2f5c3ab1ada523c7868183094e00bc249843b087e11c43d045b382e24354a3b43ab8bd616cc5d98627188a0eac6fd84a5197a049c06e81af030622045e18f6d11124cfc0b88d168bd70eac6fd849f0c4e31140c18acd159613cc27b91731c0611942f591c900c917ae2d98bb3075637ec2528cbd024e15146c045b383060eac6fd8acd1596011c24f84f322e61426a598ebe89173ae43d58a0287570eac03285eb00de11a421d927d15fe060c245848d0aa2142422b86050cde16cc0174aff88d2060c245843b0a123b9a2f5c4fd0756019427081af0306119c24585eb0ac51a1e7c385de87570eac62286278306496a1d5c183005a38a40c183ab104e16145d98581037e117c6d8919f0efa200c57f9292875732f40d78183005a00bc06c8361075601bc237931101dd0eae095853f098605e4a5c81b6840b05e4261845f0a7e1e24401881d00ae0eac9494191887612bc7aa4183832238040c18dfb0c4e200c3be8079176646ec65e80e70222048c68b8099040a03220c8c1831bf6189c401877d1c0201e45d991bb197a064403285370d0e311422f8fcf2382139c0b784c1098e3e5468b4e01830637ec31388031f9e35b47008cbd0256209403784a7092611bc21d4e018d0e0644046862710021e1c622806508be060c6fd88030f3e35b484e8d170286128c04c8acd1596442c8588e28832301f404381911ad937362518dbf88d248ba313c687188a189c6b6808700ca117c0c18dfb0a6e388c23f46278c4e06465d981831bf61a1c62281af011a2b14037819108d22b3456581ef1d5a438c24b801c8c4f1a1c62281831bf601f4032845f2526189c0df86351b7e3c5a429c12b1fc1189e03e80650b0238a20c8cdb1035e1a1c62281831bf62b34565803b025e00840468f110f061e047b28ee9158a01bc23488530b0203846e682b11bfe05b424086a90322115c3518e030bce189c4b4485388d2060c6fd81bf1dde1b2c24090410aa2380c24485bd0fc1175e2eb88528d0f01a45d980711ada060c6fd8acd1596481470d806f095a12bc70088030efa3c4495891bb0042098c65e8db11f3e41dc3434e019c3601bc90284ad00ea0194708845d1c02380a714c4431bfd386e03a806500e235b40c18dfb08b6386c9498e2388862bfc6ff4e1b830637ec261807500ca116c0348bb3006a01c46b6812f100620043be8fcf1e224ac4429800900421f546d885d90b0e06fa708c07500ca01c46b681831bf62b3456592930c3a2bfc6ff88d70c6a18fc70181bf0902433438687ee9b7315448134cd18a721b5c95d41839b720194668806f03062ecc2958e111c0601e42528d6d197a1e7468b92a904c6402414581be9c2336e40328e01888636fe8698dfe99a3060c5d98db900ca36fc24f84cd159a2b2c8b98e0308de115c6fc81bf094a32f4668856d1ada0fcc345854502961b1c9288d170a3a20240b787b311b936fe23784cd08ae2b345658df903062ecc6dc806509ee06fc2908acd15960134131901d2012380a6dcc18300fa2eca0c1c03b0306021c03a8d6d188a129424f8cbd003e049c06e8db900de05e48ab931b140536e65668acb099a35ee2348d25a462115a0c1cbb300ca2b3456584a5197a35ec0388d25188a01bc22f852b093e3604088811b1a2e134c0c1902522e612c4345843f0f4200c40ec81c309f61b149d54d81803e00f43be8443100637fc23f8aff8b02434c57f4d7b976601942528cbd1ada023409380dd0a8a2b345658473291a127c2c58e531d6e380ca3881be9a4b11bc2668acd1596127c22b8cd18a9e1334229856d07e61a2c0e086c70a39332e81a83f298a7052c8a14bc188c6392a57fcf17037d2b8e0408f0895c305e46f242b38566417210bc2170039273e19081ec927309cc1898023285a02c246bc45d0c524a4a466c313000d1d3610c82ca8d0f07bc34346ab83de0a0c343d39921c5080675a804083f7172412e40078402001c0fd45fb8d9e436a2fccd4b02f2306a2e6c9cf07062792206cfcf1ea61032242c46708ad03060ad948080ef030403b8e23090a14842e68e1108d240f22e6c5cd1af6151424245cd8d560302242c0771c4612146658ae115c6173470884a3088638a423790b28b9b121466580c100ee) (ReplayFast.packedGroup 6 0x50a427d427d823604cc13e85810e5f110c696427d8222046c09386571d6a16a400f8a83051216047c2872f007e1df4401827d08862a1a13ec58121721bdc7c28c6109f6448c2908df92586187433a847f04fa117c22d8c188e5f161c37b826714ee31842e48ee722464b0c24f8675219a3d8c3974a8382361604540c4431a3d1cbe1bb868e8b533ad408d81351a6a3b646a085a91a361cbc31e85811a8516a609a811b1db235040938657007602942d48a85150602141238dd310a11cbe09a811b1db2350409386570076029475a8d35003e16045b4826f24661e0c3bd877d1eca1f1c41d88031502434c0f08d45182e1784300935d0e5e1ad276cc13502363ad42218d349d6b04d475a811b014a2a145418435295642343454eb78f0e16f43ea80110e413ad6093811b24f6195a728c6330bc9386e1408fbc9bdf127c6eed093264935b637b86f50cdd133e26784d1216135ae32591a69a07424c81f4d0186660cbc0d547df82b64a3a1a7c467296106a61a781a88f5311342ee418b89861b5c0c5451383e20af498043e18a2648aa1b6cf231db6096a0c0c3e106da06043d487de99ff0fac0d54cfb8806099416f4cf78e0a4294301844d0b161404254843e99eb13349734cbd8ca2091c04290a7046d31762de8eee981b09bc765882910661e1c7ec8721000248ca5bbc001273929d60a384d31c8a06540d54a7384d2060a538c5212011181685485f089d3050c8a14433879e2e6c1318433037e09946b38ff91b1e16142218da688670f3c5cd8263243e30bc9978657009a0c140888161194e366404884c71ff2363c3028da11b32129c29b8257092a3ba4402935d234236aa1e7c26f079e09ac0df82671ace11645578ab108664234871443384ce09bc1e78d671b1e10cc13783cf04d606fc1338d6708b22abc55890e288b3174c1bb8dc68867127c7d08d990142026c32b8bb3194e131c6b68ddc879f09ac13382cd04c613a42c385811aba357c0358643079e10cc24f8d6088671a0c2c3858100d6190c54b830d0b92125422b845908de358c29292611d8632721e7c5871abe160454b830d0b9243341bb86ed197a097c2f881f1079e29c46b0843308ae39042608d6324ba14948284a718b0e2a5c86686ed1d6e10ce347860f07ee11cc16543cf8b92161c54b830d219a0ddc12f801b0dda17c408883d1079e442c1a9843323ee1a3c75b44e984c609ac133858709d1192623484d508ad13a61868a971aba15ec5388c2114e634bc32491a709820ac484986d30dda1bcc6b18d61219a35ac26d85270cae47dc27490d5101d29ce2c08a731dee49f2539ca97061a17240fd8377219a12542424a71952e2f2a415c6f31ca1196e32d8eb50be1195e5398cff1056195c67b8a7519ea09a45384a759bde29ce41582630cae33dc53a8d0104de29ca53acee31056098c32b8cf704ce29ce5bb8ff91e7520ae70d8cfb105629d45398ed908ce3034681843d257e1654271849318b9303676c8d010b7a386c67d84670cae33dc4158cff0c6e29d45399447087a30342c582a708ca4bdc7654ed99c3633ec53a8bcb181a3d546818ee308ca195c67b82a7105633fc3158ed916ee089c0108f81987e0b740078f9d0f853d5670d8cfb14ea29cc2c38cf5257e124c866865719ee20ac67f82271c3633ec2358ed916ee3ab49a48f1783d63aca76cce1b262a33ea2ccc5990879386e4158f1689e711e42794cf9898620941cf84e4905720ac2c28cf48cb3196488a482b905629c62c08d0090573b647aa8cfb1c362ddc32b8cf714e220ac0348c0d277a3236153863d105220cc7b2832b0ff61f24403860105be1cf4928482b9eaa33ec70d8b770cae33dc53880491d9620b43dc828719f220ac6069023230608944668c8c90573b2c31e82a710560caa7aace1b1c762dda70dced90cae265467b4657856a195c67d8f5519fe16046808e1b19ea2ddc0108275007e1e0c7b293bd1db13d5632b8f3b888633ea78bc44319fd3c2606580ee9c37195c67d84431bdf161467f4ab388421d9a279c4f3207d195e32b808316ed195e5598d011c36195c68185bd262e37bc67a4eef8c3e3d82771c58719e93b668698d0280c3474c0304ec38946433275ac6ed0d15394e1fa8fe29c970fd49af43178d220e6418b40ff81fe016c0d24e37892628c2717c45d0c5a335a11bc02d005e08dc75d4e2d88be11745b24e2988561c52711c0911f751ffe2de84650ffd386e04492fa9c23131c8ee4e0384ea47b2700c1d313d527ce08a817111112136396884d13e537fe36b80769bf707dc2c44def8c3a3d826d8c52910ad360616f87310c0126564ca86bb8f0617f67b28eca87bb0a9c2328c3e878f0f1c0f4432b88ba16f441487fb0bfa20cc3e48787054e1804390805705be4abc1ee800b09fe0cac35d92488d6b11742de85fd0f0e0a9c300872100ae0b7c95786b507ba002c27f832b24910c26184830f1dc535b63c08ee904ad34a629b926091ab3d948cd48cfa65a0b72415c6d9080620ac2f24383919e0e0c46a4d17a09647a257fcaff03ae039c966802e940b35cc5028d70997b52a412e4c93867a092a33fc67f094d311608c8f3a97675014a004a9b803e2a6a5c2c3eb07d2017a5b4cce7210a350a505ca0b17c209a45d34acba8a637b4881483f907e2b2c5c2812f19fd2bfe1ab80c501dd)))) (q (q (ReplayFast.packedGroup 6 0x1096184842481ef045407b4a818b922a021ecc645158d03b60ac80ec838304bc1ec40ff838203fa714c6551c5133d614992ca8e77153467a47338e761cca6a7c01f1a9d36e62348db887c312641f0459988e2166238bd3cf0e2d3a6e311933c9ba709c47584425810a10926b5c01f274d1cce30e87329aa71174a2b4d5189c250da6a7c27727a934b609892e09a37099482a4d0f82fe195a683c1d90ad1333e1fc8f2899430cc4783431786960c5a116c53f045907e600981f898ab190c3188e9a81ef004c0078eb90f0e03da5b8c477201d2dae1998f48968711d47e64af989aa129a08fcb7f16de047c5e84ac78c7218b4715430f958e0c3a4a1c937128624ea187c46f061e039c072912d092e133422b80a31f4615b40a08ddc958f039c2a7912c952704cc4114257898e047c12b4a838b920dd4144917d04bd2a061ba8289237d29f68a9901894f710ec23890f281ef05c407b4a2586620c940f64961a28e12c23eec63f00ed1d6e3ee875b025a04c40948b7091eb289408648f1a71e13aa30cc62504de0f7415380011de50fa69ec861885d30fa417481d71fdd236e1fd861d05b222c2195c6250656178218dc1ef05020c6a3eecca10eb62dac09b8b948f971b1437f47719ae214dc6b7431f863e006c861475b8eb6333c1ec8bc48eb732845c8472f89b211dca4e4715997e054c703465d866243ca0e7c1cf1fdd0ef61ad82eb08590d4e1a983bd0859191e26684fa8c17116c95945f58bea182a0c0c7710fba1ada079c0f30301184e27d84348c170d3418c45f786b600c22fac75b0f95069e7a681a68443184c110861687b304ac0988b6c807f0084138803e86a3130c22f80370a7e08143eb85f70bea015c95a8504845b117c8f2847e84270f641098351045918262a094068c0f01a4a5345a9880204b4778447d8b7a315220ac53d1a2e3da21e4d2d924b90dce30481e485eb128487142b988be507a14cc321050249a208dc9fb13fa1d044f040ed8ab64b4a049ceb50126046c076813300ca29fc53e85a9024e195c08882b91a7e156c53b84230dea156c17a837305321da41acc35905120f4a14cd12309a242e421186f50ab6466487a81e3079a185414c84f086e7191c1b942f588461bd42ad82f506e60f243b486070c1610a422b43c98846156c77c86af03d2078c0388cf51eb50dce2ad876f278e1c540f482f983c61abc0388f5a85eb346469c8d3b0c6e108c37a855b1a7a19c42de876f06b20f4c7b082811a110ae675a8093023603b468c813300ca29fc53e85a9024e195c00f8111057242e469d92330f063d947ac86d3093e473c81d8d3c85733ad4049811b01da346400f82b91a72160469d826f21a64e9469e42b99d6a024c08d8d370a5a1ca40768d19026601942d4859d0c821a8c35482b90dee19dc27a89fa857316a42ce87290126046c75a811101da1aa43518d190c8229fc53e82b905ea3184238901d09f50bd669b87291a7a19d49bd90be857316a42ce809302363ad408881270cae04cc03280ed0d46346432080a50e521aa463084fb057200bc0ec803085731ca496683d3079a08347978f130b96441c33a40ed9d6a024c093811b0cae29fc53e80ec84fb0dcc1e640ed8e3a37f2049c1270236195c13e912b022204cc08d801f024e195c2d4827d1f0a029423e88f10126021475a8f5101da1204397854303b642ac47286a31a5903b647881330236049c32b85a904fa04447c280931ea2021420f80ed0d362a4c2a184f5292d03b613e81270236195c7c28851022204cc08d801f024e195c2d4827d1f0a029423e88f1012601cc75a8341082a1cbc17a80ed08be116c32e8491183103b6093811b0cae3ad413e8111014a04cc2d48f8508fa007c478809301da0ae217ac4f514ed0ae604282f5007e1df440182b9064e09ec20a8d0f07920be41f8861d2582079215cc415010a08ec14682b885eb1054042826311b608ec15cc2fd05ea0ae433648db864e0dbc1e4472f859a06fc4b084810c72117c2a1847f10061df401f919f04c6341c77f90c90b0a19b2049c0850ab61bd421581e511b60fd4049872e91e3044405281330236049c32b85a904fa3e1423e80851eb23b1c01690ab01ca43c475f8b430b11236e53d885091ab3b1c2e5465d88be117460e447d810a11f437b90b9158e107c32e82931ad60f4c30a866121ea0d6446a8d491aa22be46a948d5810a2354549871c91ab1a8c47a88f10e62236a23eca7b0e3909f6540827d0b52049c08d8657003e04cc0888a831a3611f4290854f0b0a23546ab8d4b1a22191422d8d41a38a4a9246ac63d04de48cc46a8a8688fb11f46a04d1b8ab6346c6a0cf85037e2a2c53b4d1b8ab611f631e826f24661e0c7b28c6108fa13ea541ca8104fa16a475a81270236195c00f813302222a0c2ad8c6109f61bd43974c61893e11442688ca51f0a40943454a838cee2a0a5b4c45b0a622a1a541c6a91506318431e826f24662da446ac8d50f05318660d8d4f1aae01c432190bc95071aa422f8a8316d2353c6ab86430d46150c4fd4b698c7a09bc9198a870f063d942f286d31eb2110c2958d489507117c2908a83150f48cc7ab91e89507110c6a74a8182362a0408d81270cae16a413e8f8503c2304422f8133030634840888a7914ee1614290855b1a0a01dc8cf8639238929de2bb849f2126) (ReplayFast.packedGroup 6 0xccca5084b094bf099c0c1471d805a00bc2cc8ecc8c973e1432585c308e2297c38e5323888601aa98fc139249a208a563ce31182925c61898a93158e25c43bf47bb80460c4c68d87bb01614c6e1bc83cca63308940035221898e048c91041f983f202c298ac021003e32ba988c12516fd343e0bc8d0ea61b024c0908c94a617007c9e952fb9c6234624c0c98106ea4bde04c813b22354b9e0c98820a5c310242a081b8950304fc54052d9a73a3c4432b52d38a724aea67cc52319f1404609792b10f061e043e387b108124042669c12f19a54b3624e80a28bd718d42f55187a30e3892965d35718994b0e7c292c18afe410a95ac27704de060a7c6c23b1f191f360f787cd06364cd49b782ba9f7b32343c08ee90a7e49da61fc32102a20322548d35b2656116414082250afe30fc43182a11f7a2a427c6c0851f194ace097812719cd4a7e096929ea55f04cc0498f9b037d4a7e0938cd4a53304bc0968e428ca7039c995440783de1164329801c845308a420382e29f5b01cc0f7907526ae3efc00e81031f594a5629293daa0db131c9c345c78b8e41b2927c5c90512493a947c07316c94a360398c42a23b515412a913e8b431bc42ad85a1223937068d68dc0a50b024408e80b0a50713ec24f86e7216149e6311862d17ed49a62c08cb6a4bf16046f352579a2238c465b5249826601ba91dd3cd01253216642862d190548c606c8cbca45f134c0764cbd862604cc05646518ca23e1412385b9197948ae2db876ea2ff1f5c8bf51f7898246e28f2cf4d00dd476e29f812f22d125f62c08b62831f01c411b82c1031e25f28ecc77d1e21474e9bf90ee9eaf11e47ab45078fde141c83a51bf844a0b648d3d2830061335e3228cd6a347498465b4fc59bd612049e68d14864b09d46da424183de0a0c1208fc5064a289419782cb273241ac7f9410183de2ca4080801ca09f130c292904f24b9468638790b091e3131c478519d80e631028cdc42901d9465e0b08faaa043408486d42bf88ea3f1c2e785fa81af0c6c22c81ef1ff6481c15f8e53019647bc06b9193813e438a8c5c155251d461e31a86291c55233613288cca2fb055494a516380f23f7a8acc07317f518160f78604a2af09a413281be9f93131c36f8fc8a0fb1b7c9ec907ca29b11d47568fc709ab13548584907809a13dc483507783de0c6c99a936f20ed1ea636f87a91f7144f61a2834103463e92283c16f0e06141a896c4791f8d44ae269814d150144661be9328a22b098c9de510f84c62e8c539510380d22f0c90f50db88024cda861c0dd121142fe5758077080a060a10ec331043942ce3c980aca1532e141de440d84e61b7c098840c922318f448850a7811e4a1a019c07b0065426e99781bea11f128c6f690b0a11b277c0265089934201144a74f4d804609947a650858a8a402283fc013287d415636f908f24ed3ee636f8fb8a09709cc7a6c1291e99298623a8a611f45411e2e48cf4a0870dd4565503d862640f281fc313015940f606e80ac8c1304c43044ec18046462a575c4011d812a0e0b78a82807300e457550278c72150c15c502388ea3ab2802c64b2009403e1bc868ea00b0a4c37691a69c5f048c32b4d9da7c2412c71748279a663672019c247104e00ca7e5c6551f95345e31e86d90a62345c2f24fe38ace27827e6c45921c53db613486e29eab003c3904f4187ea3d0416545fb8bf6097a6f7c2271ea92f0e0168f6d1786032c126805e84a3487c23b825089e711e42bf84f3203a37ba7ddc813206e02b2302c5c90c093e5613a827317210a461488ba29ec750ec5ca4f5d8c7a18c46d54f5b8272426a7abc5771a053d562f2800707320b8a57fc0e315fd3d3e04c801c8c2318447bf498182764bb24bec07100bd25d61aa832692e340dc9a145c58b8a115a4b7c96f12e225f4168898492df26044b782d312e9260616782d91301137626e917299874afc93e89398f423c7c018480582ba465426989de82b70134088804900fa487c7048c4b0a7e20140c1815b0292330c68e84c702e2139c8e38fb0900b012403e8e09243e312c22f853f009a044493b8817101e204c77487bd0f0e3ae481b8805213a11fc68e8635028638746618585127236da7a6c313268650fa7a4d261088e47724efc099021206540d590cf1fad27764ee89e30966277a4eec4b9096a2772059c4f709ea0f4a056c0b3000a02b27a3d2c5228d35f66be8ae0999b33346a9460f8c1e115a1fbc3f70439167e77b859e9e7711dc7244f2f803e024c0214af9899a2be2794c46909b23492791c4690a96115c81a8fa307e53c4e78981151e9d3c4e7ae86568d930dd409f919304c1145628a86c89e0f11a472440638696018a370c3990dc13bfe211876e94e709cc5394ef38d8a418a646c12d04ee0102371c5bd191a177a2d2c40120850d460bc835086331b8c2d283189de33bc473f8e170c563a12778cef11c2a187c70c4ef18c4a18dc7404eefa65e0692771c333208d10be19a8341085d0bce1798f468dc31a4418b85a50dc13b6e84480649db30524a404c9386b60ef41068c929d7f3d3483f443384da10ca48ac9151c16372473549159b4a360c71249118c462efa391c1bf122a24443914eb58d321a6c3b3406387320c62030c06100c53ac61f78b289173086445c4dd38d1611640c14a0d84322832563c0231ba5)) (q (ReplayFast.packedGroup 6 0x173c21490c08b5338245e9806f1cca18dc6c5808d0b52089401747ff961a2c2c27942979cca035c73485cb1cc64d5c5e98e090c6e0a5c8cd808c852f09bc6ca40d7852e035a3dcc7891bc90a5e73187b9052e3c747328e091cb201bc3ff8bd30dfe1b0477947ff8b7a18dc78042979cca0a5c49f47b99cb238247328e630c6e371c14b806f0dbe09b4a5289b7105a1ee41418dd1044e23344cc8cdb291e362c175840113d50a5e73285cb1cb238247318637052e462c4a88d8b1a6e48e490f8c65034a05c44388de50f1e1ffa6e3ce65127f2f4c704893f15033034632493f9cc607847048bd304de39646c592b105331e0c7b2913881af0a647338e591c12399473180d71e3a396449f8e6500de18dc4f6c13904da01043c18f65271524fe5e985cf0f96418a06bc6d31c12398c31b80d71ba209a42f288291d722a047318dd11b1627b499783051fba0eee69b8cdb24e2319206bce091cc618dc06b918b17a609bc2e782811b8e361c1dd8d37024624fa06bce091cc618dc06b8bd304de4d5c74d42999cce39647048e651cc618dc734829900de1b7c13689b71d6e374414f82271332083c4e9831319b6523c175856124553ade73482991cb238247328e630c6e01bc13686df136e0a0c7048e6500de2f4c36f8e630c6e3ac609c826d1e0201043c2c44d0f0927b64f68e088533399472c8e090b963ac48c58bd304de173c6e38d8705320da469b923901f6336a758ce6301ae39947048bd304de18dc7588fad18c93ac60278e9b811a365614088be81af2c3458580d695e705c44bd4a81a2fa27b65e982270c6e008413492331d663e443bd801303d60a8475c8fb306d20dd48708d368a5b1c1429689ec941335a46f0812f175d1cae1d181dd0e551cc639489ed0e621c0c35888ca93db1ca44ff937b108e27b2398c7290e6227b66ca811a93d3298c65449c3a2962a024d4d32f12891c7e403871f1001236e21890bf13c11cf6239870508b614c4400873d15e61fe4150858b21a2479c220474b811a238a39ec4730c5a14c42308705100e2004579883b0ff2162c8528441089a4e4a39cc5431a811cd6322854307411c7e41d87f90cb50e86010911a872314f499e438d8b860e8c392871f067a0cbc34190f3049600c4122843e87170e2c49f89a1071a26a21c5c38b07420e444e2438b92aa0e2c4a746898e721a2439a874b0e7a282239ac6890e7227b439a89e8821704fc08548c79ee6157c34448b19162231c46d89c2918f236416788c69cfb3ac43a64d958e4a0cbc79f4d47a6964e8a699cd83230d33de263936089ab135c26a4605850a181215fd145057d167e2ce859e992713347914a0580763c4a500c1150b650bae1758c9293ab1a0c4ea49f1a53249ca367c30b0d9d24a6394892893cb1a6c79648b98d3e416a2fdc4550bf50b9617288b88d6b189435a465b88c233da2bac5750cb5278e75a945e93b300dc75b4213859e084a2d4c26b0b51275633d8f42938f117474d45f5871e17d23ffc0370ffd138e271927c93870b44462495380de436403245c38b0e170a367c6cf093a1a2a413c1d303ba13ea293c8271252149ca128d8a928b343ca048c26925711c4652859911e73aec01848cb93f6232c4fe4827904e51bc6c94535a0e64faca4b874b11e5149e29a85271b1124a62a48d330a62365245bcb7f17a22dbc45b8b5a91df2814299936c8e5723ac477872b11d91cc64ff89fd0e622782103c471194a00c4873820723de4d8a05dc0bb269d232e39589fe9193254c03247499dc650723a1c5991cf91cfe069801c8e671ccc4ad8931059e2522399c73305a60b44495473392520b644a2411b82361ccc500874913c91cce3a287430e7e278a2e6c099237a04321ccc0990e650e261c485cd13b10e261c48399071e27521c4c9c30712271a1c1c8cb07060e241cc88c8909b21340324125890227c40928be493e304e40908d4692a7254c5e8813716dd254e09c813319b121369f4931117a11cce8de81088e5b1c4c2aa876c8d131ce478a89fb0e6e2782092c12517150e164a9893d070a25621d1c72d109a1a24399873f13e10e761d1839d138d436629985251afd39f686c90e6904f39f441353a180ee1a8c70a539d8a8601da9cdc14300994e662528b6ea5a71b6c96953978db634b4202816f28b20eb29c9c4a90a014e461fd82daa02314fc3229010a71f0fec9e1538997aa1a8c5ed471da1a61c729c3c171188a01144bc5361823205c423185290c964d62995c4c719a5478618980dd1535192e3d687ab0f3e1e1c8f045c38c963e142e1500588be05e429985028b8740142e190c121fa434c24a932b21cd47ce0068ebca237099c15c464ba3e6192c7c2900588e23294a50464b8c963e1486984710af6439c2cc8ca50926416c80293248c97192c7c284710b86115c8738ca5092a452c2538b17048a12c40b4833322354d7e8df82daa6ab05e480c535382f237c27d4cfa919ad4d4629d80dd1c454bd620092f49f3b00047ce534388be2fea99ec13922d14cb652f8db504d6370a3eec6430fb907e6189813303f1192e32591f398c2441a52fc27114bd3b3629582b88c97160432590e70b32124c2538ecd01ce0cb48f9532b8b324c9678f803104960ccc25850518a4a130c828925c9d9b439c2bd8471194a416c24985990b0210d407380310496) (q (ReplayFast.packedGroup 6 0xf7e43f84c307be18646eb8f1700390f7e01a8c3918d60f7c952487f9b9e318c77a8e5e90d321a425e887e8b9b0dd42e648e1921e12f44fc48cd98da186473a47f183c204f21c7c38f11c104f62c2813d07750e3e25a88ea827b0e3c09e47118d221a344e8436b89e225d4018413d82ae0dac6c4859d01ae158429788e31366023414f838102790f8e388876c87bf1184888436b81ae148c0ab856113660a7c1c0859d11c6023409ed0d3240a11149a4813d0fe1055e134826f174904f63ed8253049a275c86889bd07be0f8c1b589ff0d66466206bc0d702ae04f48ff484b89e621c20abc157027a212c03c80490506172a425c0d702ae04f442588cc8ae308cc22985710879028e7d08f85162e439c21f843b0d3a114c2b587a11dee43cc24b868b00623e5c1a1837d01ce028a425c44310950ede22f863d07423e4495282010a420a843bd800f03d6096c130878700a60a7c1db816f0766078a425cbe703c231e44258fa1162e439c6068e8c9097078463c8c0d1d1a11c4425493f82e24d320abc0d70886055a355cf1f01a626920abc157027a3e1459985cb1f422c5c24b843f21ce3bdc355415781ae04f40ab88cd88863a2a0abc0d7027a055c438d47b100b023428441578c7a055c027808d031e0cae01684a5244e439a100c26f044e3aca0abc157088631e20abc44321ce11c49a48ca50c7a3e146cf8be70a8a09bc0ab806b09e6158410489b282af11c421e85951bf504f609e85fd02ae035c70f8bb921a61614710947d1b6d055e195813d04023a4c7c28b350ab61ad42678585094a20140ab9282900b379c675802300de2fa4371c13312e10806195813d1e1a035c195820102791ad64fb80ed08464f3c26742018c7a161425281e118c2434c10084b317da303474a44b38ab603b414f8777136612ec25989091e3e26c2100cc7f16be300c63e80ed04de4924100432b865604f42fec079074916a621a88b88657035c1958be91cf2434c748863108ba16140ad8de68657035c09e81e10b0a434c2d4845f0c7a0cac5d48ddb1bd209bc29b82a725a90cae31e85fd065630347be432b84d2117c31e83a108fe28bc403832b100117f65f58e7b0a6e0e822d4c63d18de2d7c63e8c3d08ba056e29b8d40827b035c09e85a902b635cc70f90d31c4216146db8545221e40220adce1f1ae623bc70990d31c4249444018f53222a056a2d4c13d01ae17f435a86e318f6434c748863108be36842a285a918f63a441538da1252e01bc8ab840110e201b46758171100a352a438d2ad26fa436a371c6b50bfa04f406b887118562aa431e90d3127e1b8c6d1487181ae1ad42fe8871027922d683f944090e324fc869863d0b0a129446688b510e124fe131826d174601ba45ac269119a151422f826923d2402440188b519d923368428c7c916b4a5c3c987b723c91ffe1538c588d6b035c09e85fd0b0a1ffc6d08e791bce31ec35a853f0c620a9c9ae822d100e352c3e392ad213521c66f48ac10dc520b62b089c111c51ffe31e858521a61ffc5548c2b1b463db46b147ff874a434c2c2863d1f0a15844e0887b0ffe098c134826d009a376c6f4806f0292271c68647ff8c7a26cc8048045167631f473d8963045a04ac6a68ced1e9e20d4867474b894a440a2fecfb5027b035c09e83bb1ae62ee470f8f8521a6388422e86230bfa083c70945fda63a09d42c28db6827b035c09e85fd07751ad68698e908bfb36845f48f8521a63a4422e86310bfa083c73c45fd8a7e35042d4c5851bcd0cae19587c710761ad209ec13d071e0eee04683a5a1a614221c7cf85041f127c630934b08e605568198456827b035c869858502aa18f409e818f8ac227043a541558c7a37a46b18ddb17521174990413d81ae481431e826901ff15844e093491366093486880d521e1035e06b8e6501fe04f47868e65027a434c7048e651cce18946c58585094a374466d80dd22063194153929700de419c094831321661f0a09ece0917a609bc2c28dd1254a434c3c185fd1ccd03fe06b8e6501fe063c7328e590b0a04f47a2948f1ba234dc91c811102aa336c037802301220c4c36f80b10f3613aa0c7ce591c1216146e882691b16063c037853b20aa434c2de8e66831f16146e8826921a6399c76588291d720a1c9978305243e0eea07fc0d7041e03fc7338e651c122f4c5868b0b031e2a0214bce4d0081083e1078e591cca38245e98d8b04de1aec958420f9cce03fe86980d781ae38247328e630c6e39a407f8e67041e4a5c037826d1e1a362c1c784011ba20a5c11390711cc638243db8d1b1fa50e3e704806f04da18dc6c5840126d6319423282a700da05c414192a91a6d083e73385bd1c12398c31b8bd304de083c03784a5225e336a17ac2990081083e7318bd31cce31746e88b0d1616083c87280ec841f38247318bd31cce31746e8826f0c6e2c345858d8b050211640f782f519b60c6c78490c281ff035c7048e63041e4a5c07f8fdd1e1a0a5e7328e631ba2089c037826d0c6e362c20082e30f863d4c3db85e51a36001c66d838f074a0574402895512b63c6c8d540ff9cca01bc31b87ff18ca03fc45a8d8a81ff09b42e78ffb05063f548318049255203fc5798d36841f035c7048e651cc618dc7348bd304de0a5c03785a91ba20a7c1138991041e268418984a519b516a63ff85a90853) (ReplayFast.packedGroup 6 0x112c31e85ed011a00bc10688be8bdb112c2c28fad10e1112e09e844b01ad16e611385ec889721ac31e845b03c2256c29585b904d21ddc5d88b550b9600dc86985af23d22ebc1b888010b7a2764505844b22fd16e64ad863d0b9616bc8698f8510d614ac22d91e9100e1f1c364887d10ce039c47189b310ae0734014829f0b7229da43ec1e10062244c11282dd10fa0a9c5fc855b17c521f65b3855b16b91b2631e90d309c21b24073885710cf07641d2485793f61f5e25a915f13e91b26261845b23d220043fc88070f8e200c7a98fcf03c218f4018802d10d2089416e82a11226072c43391eb0fae2d942dd885702fe2e24364907d1799215e4c684b510ad219e43384bd10f9244e48984bd13f521ae31e845b03c2256c7c2852b1a822a1c00f85cb21a625d443584a5187630346f0486b88b647a44018a87001218f4137877d0082350401a84c3254e048c4738dcb1a262b247a78ded10d525d65fd8c0d19710ede1db8e82919b14cc7b1481f8a5635023c7d205271a4342308c45b0a56350499142878ede18443b6413d81ae04f44668975132237546c78fb518d2118c0bc85cb21a639c457087890f161e4c3db87b1103e0a1c25292970f1e337a143cd8f0a5e39749368db1037e12dc14394b5036d2666369938e932316146c78f85162a3ed42bf8c690a5e125c871899109a24aac252917300ca337c73890db22a62b824c8cc691b1e3e1458a8e5d094e1f7c0328cf71a7626060a191bd2119125e24b84930b4600724bac65d119b04f406b88cd12ea3e144c0890f921e0eee10783ba93032f5c6c78dd504ce17f472e4975827a233473980d712ea260472e49858ab6056421183711df207a24c0cbd71baa008413384a518c2078466f80ed18d20dac032829f0266010c90d877b0282485c69d497597ae37540f08c69254a1dec3c385cb21a639c41538de5226205bc69d8a6319be039c7b88980919b256c4ba88cc9087436c00f88430f5925d62c2890e919b04f406b895b17ae39746c7812f119a1614735862b1ce211c487384a917823eb463448cd92e2023446649718b0a3eb4a3d495b8b0a028a329c139026a048c0df8cdf0ca634ea4a2d0f5079916c658b85b087331b9c871420382720e6209ec203027a241e05185ca8cbb01e442d4399a4ca3d6a1b8c55b0dea3bfa0c3c18706e2042a101c13d04063724104d0e71392172a101c203027a035c7c28fb50b9608244838aa11f423f5405e8497086a438a104cfb5094a0e644a28209041a00740188b171e1210fc873865c920f15842978283120d216e024802f10b614220e7cb85039d245e25a891692a305e497c48cd8ac223344714945a55225140d2897a920f26cc1368065135225440d28986840704f406b890f120e2f545c98bd10c6e14a42b088e3011a51ec10182631f7e055a483c13d121e035c13789070c6e36342fe8e5a921f243c046832b0a11243e24f8c611f0a4d2c8b9947a920f09bc09e80d70ac22334101c8e313660234902947b1e3e124c58b85990062080c99248cd8a5e148c6c4485b841a1c720aac4cf02a920f626185230dbe13923d3c12924151e3e7a680648bfb130c669450388c21fe43fd85031e72216a2d8cf1f0191149e0d28945114d113e29388e2827b167406b813d0b0a3e147da85fd21a616bc3c784e10a4615843d385b11ee21fdc2278625121e36423fbc305064516c6270852321a615dc2ce836b086a22e421f85b10062036422786251b2233840bc812b036e20448b5444f93f6273422287f7089d1e9e61c8c6b04d218942de8ecb10f621e4a28478f874a434c2fe85850f4e1e3c25285611b12373c72f852f02f209a431282a7130e233406689bc8f1f1e9c86985fd1f0a15dc2c289070f1e18946c88dd719c20374297929700ca0c4c09490db106f3b84056478f873216141b58463074a434c2fe895b087e162c4b88d5f194636442de82a70bfe20dc41e92970f6e1e3c0328f55287d25c62318179252e0194200806d054e375c6708313025242224adc399093e434c2fe85851e3e12c406a929700ca3b8c4ad8d5f119a36424adc17908022612483c5611b12397c21a852f0c4a22e44fd84b513e91e9e86985fd1f6a3e142bb8585184e30e45258c6318d609a484984a50c4a11841b58bff0f4e4a5c0328313139612d44e847a781ba14bc2548b171e3e1e9c00e8913120e305427b90ce92ab04a4501490f82f20c1497c8064916f01a490f918317850e66131826d1746019209ec585027a189406b815721a6375c73a8bd9004222dc919877b0f021fe477483991cbe12946308ce101da1b8c0324399a1a6078463584c30a4651147ad8ce100ca039c0a88031073216c421f43998a46118c58c8b1d09522c5c42b801d02de05fc0fa83991a7922de31290d317b236441dd92a50f021ec431290d30a5e2c64902820f2692397c0f5812f237e3aca3f8cf851ead12ce0098eb287bf035483a413d8b0a04f406b81570fe2434c2d783df174a2d6c5ed8bd9054e23340738f1f087611441d284b30386073425388b7092e0422466c2a70062089443fc2dd07ba1f0c0078f9c8b5f16dc0188f1f0b5e10fa1efd0d302ae04f41ef843f074a1e8401880e703b2075c98a92330f063d9476585e5279239d21efcf1f162e434c3f88157027a035c0188225119a21a41ef8c610965)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51492d852692233e144878d6f176a381c48885851b66253e13a85fc9223023445fd47b1f5a172a259c2750966266a1ccc079020e01dc06b842315a63e141cc8e070dea156c0ac837105f329dc53489851df20be21cccbb50846130c0f08c470a46477465f80e702a23fac01889070b0a434c2db8db30e22467c0e5877b2826042c68c410780f201dc06b8107073210a67c2890e87330e640838183117e14ac214827312b62e82214d00908522efa45fd2b50ab6060c25289070b0a434c14f836b0a5640244cf8dbd0626332243ac69d087d0e66083839903062ed46b7812d256a3e1402087810f6221d41078c4690eb05e450184a5197d0e665da92b50306156c5698f85094a078465f8c47093e007c7c586e31a3236cc1cc8a68820f244445f88ef10ea2e3c0c18bb7026223bc0c186df0986413c08392e490eb060c43a8d71191a1df440191b124a218d443e4911929e241c4b88bb70a4a130c083c1830b0a434c5d0829f12222efc139810692e3241c4a792b50b3a060c43a887d0b0a07843118db518920084766494f976a4ad40c18e070986148c101491f8c3e417a471c623057122fe0c18e07176a35bc26192b50a52080a43ad2b510e921f670a90d31c3121d62618525040521ce5dd90d3122121ae43d88e6835b05642ad86f5084607949e5876b07f206b2433c32103de0a0418d801d03da4dda42bc26f15cd212e9b1892a903f14bc86d47f7a1a63a721f6c53307d91f5e2b388da84c33c34269814b2552433c00e8b17014210ec89d843f08a61a742c690b5265209843b2cd011ca5014e68780528387156ca4581c303ae428c9d593cf0142409485a44ff8a5e13fa280d0d31cd513fe23184c9022e192c9a641a98c6e06a21f6cd7d26b90e4e3b783ed0ec904f67dc8f872715041e43a887311cd02be27f89d880f302bc7c280d7027a116c0838fb510b601e4280858521a61f5c2528c61093e14ac2d7836b072618c47ae8c871be63a745a38cef02f242c406e879d0dce35540a592a90fee06fc1898129219e247c47d8d011e111fde0a58379265238e41e680d119fd0e4e3bc84f709ea01341319297037e207c1c9840102f201b41538df30fee33ba1c9cca71ace36ac18982a7129e274c4dc8393049e271240fcc07185e31043fbc3130252253a3ebd0d31f6a3e1422d86b30ac216bc3bc86311eba3a146438b47298604c40958119037e33bc8478d548ef327ec48984b51e3e27d2280c85b0bda12942e5902525563f540a580450d56289421f90e70b35063e05e80c31349041e0578f85027a035c08384a518c2063c2c290d3074a083c2d7808d0a0218c45fa8e9d1be633bc07680210dc606fa280c50119e232246fa852b17ee007c88d45018ab603b414f8723136a082625c89b2831f041c7c2890710e2127c630813f88e232948b94107815e035c09e845b04121614869813f0d661de45cd8bf717c22eb45fa84c30c624d740c788071002481492d948d0f8e1fe4254878f0a024ccc150805b0e062e1c95681bf06ea15842d78b170eca0a1c1e281068ef3035c09e80af027e1acc10490d30b0a1de43188f5d1be63a140978267098647b23bcc6b30b0a116c23f8d411006377c71e8d668d6714942998d9887931e8421e413f8412434c2c2813d015e035c0f086b317c225f45fa85250c624d741538803100e20041e48fcf0f8e1e1c5c38de502de042c0df872319f20b7a085c375027e042c0838451162e10ea359d0d30b0a1acc3188e9d1be63a1495282670a4a16bc3c094451dd233bc0738f711fd63aac0918d5525ee160e21181510e22072c2c147118eda43e41fc81e28d670784869845b0b7e207c6ef45bf88b6149492e8d41100620042258df318821df43c382a71bca4a9c1e4816f037e160c6884209827a02bc10484ab888639fa104c13d120e035c25582091b4912ae261852508b6497440087f9031e47c4438444ba346377a18cc691063106a61368dee815f112c06b813d08b63ed442d8f8500f206a42528c61093e1f5c2c290d30b5e0dac29591e9100620043c987b70f0e4a5c05784ab15c24024134826d186d12ae94b845b23d220243d988010ff2201c3e388031ea6138431e87791b962bf413490b10bca177c3598711089a16fc2554779a1b6419c9ac8a6d0542326c858814b2552433c4ea44ab94aa317c57d84aa815f18f4057900904d24de2057cd85195235a4136943f0626008c00989d1097a02ba255d00509561de23ebc4a50b964aac7d08283162e2894364ca7b087d06a6225885b00f23ed409e863d01ae116c364859d0b0a434c42591e9100620047a987f90b5e15844fd87d7014a3dc43fb89cd035209b49c590090bbe366c63a844d096a4012425c63d0a4a14cc6b08d9b15463db461446c9889617b62e584971f423f5405e84a68007000c004917e89ff180427f8de48a070cc4165444b88961b24281808d0a0f0e942e545039f0a083c90285030d92112c09e863d141603fa281c44b027a18f4270818f01ae130c09e852509c21b242f6844b0c7a116c902948d0952162c92e88010ff2140c07f82690a0e2eba364c5ed089604f431e85850d92212c046818f065621c2425c5851f0a4d2c425858528e51b2631e84e112e2063a2f6c5ed08961b24046871d0a111b267c2820f240a04f4225863d04de03fa2f6c26f027a) (ReplayFast.packedGroup 6 0x1043c18f6510764f342d985d9a39e4f1430045b384de01043bf90370272019421185551a7a131c2d98ce1003e478a2d9cb1908de329413780e702a2078c0b7818d0326266c8c6808f002639b461f82011bad0a5e0908133052d168613785838d760102161c13502460a5e5638bfe82731b7c09c826f052d088617c8475058608847c28e5d07cb1f9c24890d3087a1d0c4958595047e1622110c2f90e26155486983e500ca0be41378b4104421e0c2c1804084430be41378b410e26155453084750f8e3e141104583a61a129442642c385f21c4c2aa90d305860f96211872d235a3be401842c385f213845a087130aaa298423a8065109a09ac7c280410f061f1c110d0d30b9e0f9411082a105863aec0188225272246b22b9cf7905b9149e31589148a0b0a9c312826b0f121e347a987c7239e0e7c16f43e58b9e18347cc42f981ae40ac06b85c30b020be41f28509072610a4293846188862fca1f2c2f901ae170c5ed85090726149c21442f981ae170c17c83e508c201dc25ac5270a1111862c085c30b0e0784284852718aa118463f8e8f1d2a41ec6f5446198aa184217cc0d707ca12942308cbf00ee3e1400f855b0de20be42d08a6900ca098c68c80930122161c6d983132385118606b83e5094a16042308e691616398c66d855b0de20be45348065012634dc04885870f763742230c0d707ca12d425285810b8611842c381e10a12318498a85050c56149c6368dd9054e099c1138f808a4f31842c0855b0de2448c41381cd15ea00c2282ce6f00d6319c2ad86f12246099c1538a69022247d469c44b5894a16042e18e751cda2c64670855b0de20be45348065012634f404885870f76375a1f2c0d707ca10a62c083ff892e129a1f2c0d70b860e4e07383928733008497943938b0200c42c384a30af63a7c1b8c43f14620d561a19324850f117c43242618dc636ca07fc3930e4d035e07f807901ae3e1470681070cba35dc1438fb5094a331c3ce8d210296098425a42878cba35dc70b8e0d0a662b647c28fb5189e0a1c66390251302348408c90d5101e4d02143c4c30a6604ac42984e720a20044407835125fe11c47154107820e10a407f8079177a041c6bb8e17025e383406b853308b63e1403b856114c6331c1aa920509520a1c690933325162072143d48d15b23d3c143857320850d565de8d77158a313a143c8bf1e9e523410f85af1ee2351c160842d050d041e07f807900ee041c7068bbd06e212940c18cc7003e1b8c6dd813b88861614712410781fe01e4706807701ae385c5de85250986477466381e1189e041c690812328261dec221803d1c4a00842c28dba820f039c0188feb0276500c89483550646172c86985af0b0503fe1cc80ff020e22da1ccc0ff020e01e47c280d707320f9429583ff1846291c2528c61093e2ff48b9879d18a23044804826325510ffe1f28f8507fe05e4295885b094a141402684b504c6434c8048cc90f3a098469145058296011427b84f9034a25e44c385db13150ffe2958f851532318424f91731af24944804880104c60134954811121aa195a1f2cd6f0a5e311c7c284a5197e03741ff84b5252e060c130812907c912d67ea85ca87ff04440a583e58b6634621ccc10700f20e6447783e50ac2110c70a887d0b5e0ffa1f2c079020e0e64477856107ca110c62690d30b5e31441ffc6230ef10f961cc81070ac2035c261807911de00dc2ec80ff07ca05e42f690d30b5e2b7456d832503064cbc0d28d231312046425e85b287cb308c01b85610d690e6608380ff00f2035c5688acf1ade381c623852909860c940bc80650ac24cbc68c81a50a4e04649c390d5130e176c8e8432588c614a42619241064a203c2de8d2a864b05e426192410262203c40c87870ff234ac3d987f32502015c28285c10372009c8d783e507fd041e32e80ff80f2035c1cc86c901fe2e3c2998f850e22243c5db8561098621e44358443177e434c5dd40ff806a1b241cc80d7020e01e47c284b5121e158435a876b0b0a434c07f86231c32253c6de40ff81ae01e408383990d9212d47c2890f0ed6161401a85610d6a4814001832501fd1dae027947b0b9617cc3b5863525951dae01a85610d6a000c221887c8d6b14ac6b884c3088635d48698d790bb3188c43544b58a563e14046890f074a00bc41685610b6e188c31a8d8311ca21f46268d7508e212d471a4003825e14cc22d931d22d2413c2ec800286e31bd4211855b0ed60dc40ac86b501da3be4268919b27711b2606b8399020e01e47c280770d921c4417c81e1176e2d5c2618525006e241c1d290d30b5e2efc473886b03b221a2439c87b11ce2efa388c63510e51b267c286c905f30dc421186f51d6a05642ad82f88d931b241d289068d9301c436487111892330400f852b120e16742c2887d1b6a188c13a82b88e23241c86985af0e22188c5318cc88e231494261803508b61c4492e926103b22004664886923d51c4601a845b09861494930886b19911b26038842301ce054401886c90b0a434c2d787110b06244470c85211892238c6da491188b61494488812312b630d462880210c4645a24adc1232826203c41249119822341469188e384ea0084471458381ce160a364c5cb064208c42d886c88733041c03c80d707323e14488890f1ade2ed4703812f0a5215845318897197e)) (q (ReplayFast.packedGroup 6 0x32940b54215824211bc652855508be09bc31e8537074247a44d98f851f6e037c1538cd5050232e20c0c5930b1a056e9e79474824b0be4073812500ee3e14252815b15aa06020c6c4431c29056e17c812500ee06340ad41c3888638920adc1251f0a01dc17c80e702b62b640c0c46f087a00c411087a082b7049417c803900ee38c44c985551f0a039c893815b14422d5c5bd8221006e131c29b871110e5056e0c186df1f0a4ad402087830f023d9477485e108de32941108fc91a450496073803905f2449c0928151061212940c6815b1d0e2f9463b8b310062089430c84071d12378c86985cf076d056e718912702b62fdc6448d5708be048c29b8181032718c432182608303039c6a0818105f637d20adc151061238c4073912708de10f40188ca50876086c257819302b62d9c5c5845f098e14dc8f4880113b22fe40c3d0d308c1056e718912704de056c0c38c1e82b709bc112863d02a20c241c08e3101ce13f422f861902b6078c2908a8723d2350400088030efa08545488fc48327106c209834682b7117c0b781c50386056c68a418d81ce15540a8842303c6064c0c693cf061211bc018918d0876145c8d641c38246266c00291f2830f131c0919364824b0be471880e70072449c0c38481094a1c040928297038600b214bce8717ca31dc018863d04da089493784431d12434c74141c383862fdc953877d100614dc221935d04c31fdc74c41c38c7a1b7c4b581d50a6e27f20c3c2f91f0a039c237843d0062329406f87a082431b7c31e8eb080ab10ec93f873e8073197417c803900aa01dc2aa818709c242e426686f1224629a438a8bb5003e0194302826080ab00e417c805517b604840888297099a448a0c3c5c308de070c214405580720be4090811100aa42e426680652246061a14bc3e50222155437984230ede16041ac41899b9e048c68441218072170c17c912700aa04846368e75054e1604737862b08de10f4282817d867a43ca090c5c30969015601c842905f200e42e1829680730be401c8077176a01540c48e0702421cec0324121824204cc0be4189826a048c0bed2fb197d015617c803900ee2ed4161805515a63e140bdc46f1c9101568938c471c1e119470685bd0aaa2b3c5688e0708de0fcc2118475197e062421d8d1909520244263801f08ca16f401a91bb0ef61dfc3c0878712ca1f5421b90371dd205f40bd8439002202c405584eb00aa0d3434886d50552210223acad31f0a039c71881511a32078c0b789650ef600c48cf81c51b650fce7068e0f0b7a019495a86df052e32fc1cfd087261506262aa85e903120c3c9d442c395a605ae7c280df8aaa08842cc80e71d762be4973403985f2449c06f8bd716b62f6c0b582c317b21894153803908de28a45138e4880732f642de81110aaa2f441f2842307e611bc8938b5b17b211940738e3103c62dfc0b7819300ae1e2401c839f10ed0fce9e6811e87cb213471888c8858705ac513847507ca2d045148a270586047a0b5cbd702d60fcc39d842317b216f4312846f0aaa2f448bc912716b611940738e3102a22dfc43781e3007205bc3dc43f3a24e2d6c0b58bd908ca0a9c5eb862508de01941f98bd1099a395c282c43d257a52c43d090e912910fce2de8625294a20a43fd90af0bfd05ae5148a2721a605ac211872d1df208820b5c3f317ae434c5ea8637168211bc51383e500ca2f5c5e8816b0dbe4b444b543f3944e28a4161c0e70443434c38985550062439c2cc91ad095e106209cd3cd16fd037e17c80df027208846718e311a7e048c2528e608443061c91d8064830f04840998d3f1c62338a09cc2f9224e037c6368e73163e2c846068e7508ea04e48698e6f0c6e10f48738595095a06046718af9030e39842a7815907e643020c3c221030e064c4108d3f0a423842110d0e7095e434c58f8b2112564d8c2c4418181ce054401889011e0612f44b4413981be0be48938c6d1ce609bc0208783181a39d47b2806521a639bc31b85cf2716469473040df85f2088409c82c300ca037c0c0923b19bd06067188d3b0246129472e40df80ca108c738912718d215542828cdf01be1cec72e40df803e01945898b1123761dec3bf87810f0e3ae481b8ee9279a1c846f28d3b001a009c012817d166e131c05584eb01be0602282c46f224e31a473882a7162a3e14073815103c606340c9918d1cd618ac4a4839fa57a10f2161c2c3024204cc69d8e3119bd0b0e135912718d239c415380410f061dec3bf87c70f0e40dc3908001001a0a5c66f80b101560c4c06c8dd505f639ac3158572852f11bc0e1c0e7241904e611082f9224e04e40e18c6318d61cec8938065052e16820e1c2f9044204e42378ca503860e7c1618619044a4f34049850514ca392466c450581ce00c21cfc423027209bc2aa80410f063d9441d85d905871cec72f41c384de01940e1812102660b0c31285bd054e11942828055000248cc7c78783073e52ba161cd3d1c6233820e1c13904de155402087831eca1f1c41d81c30c4a0a9c8e7860113320b7a0e1c0410efe40dc2378e5f038634f42528ce1003e024421e87a10af200c20e1c46f0aaa06247e181c30ea629a20e1c1410312155496b81c303c904e6893813918d60b0c2d04139827201942d9813502464f3464a8d3d01ce3de430c45b382720194211826f0aaa) (q (ReplayFast.packedGroup 6 0x188431982c31c1d029e01c80a70272055c0f08c61093e08241348777143a287c5aa81590b9645cc53b854f06b10826252836b093e31840f0863b1f0a172c86983a51c5a150c23f9009100628f47a990b10bca1b4c36c8827179a05641af41578272029c01c8157174e07845aa845f19ae201c41d932321a62ebc1ac8ea30ffd055e09c80a700720784134863b02ae2d7422f854308fe200c4038f530f8e20ec2218bdf21a62f8c1538d810bc1055e20a8e2d08be434c1304139814e00e41378157027207847c28c61094a172c24f90d312ea007c5738b690f063d949de8de91592076e2378d24827300e4053863b04de055c0f081391876117c2a1847f1f6e0a9c42a8de08273078401c80a70c7609bc0ab87290dae04e420a834d01ce088422f8c0f024605420abd2a50f063d9431d922d0e7104e6137846126861052053c0a7007218ec09c8a2714522f44104815709e2172c0c4c159093e15dc53b90b1285207640ed827d046d055e0ac849f1452289c01c8729006231842e590250b6e45cc53b9429052e1cac2a786a48273062401c872908363d4431d8157027208240ac801f24661e0c7b285e50da63d6478f838f03b2318427d441b831200e431d8157027208240ac801f0e5244dc919841b0f061dec55e8c3915763d943c38eb9181a177c6eb84490b7641140c391f88837056424f92a50f063d942f286d31eb20cb414b84b1006247bc1128f16865b056424f86990d5244243568577065a106c345835f86ee0f3214bc8e1096e245a104c1570c76019414f820908061b644db835f1359062609c80a702ae06240538dcf007218ec39481e118c6303472f871d21a600a414b8e5a8313007c01c863b226e318c91987831eca1f1c3b98c0d1cbe10e42f24139814e04e49cc8bd0827300e40ab8139094a32bc5328a67262a127c0c481e117fe3034670903b1e3e439a104c065053e1b644db89b509ea08220c4c49f094a299c532863b226e2ffc9198c0d0f061dec6708f650f0e40ec80d85e5245a336c36c806502b2061c64a90ff001e3de47594139814e055c01c863b1b9e336401080e71fd2318c91987830f8e1dcc6068e5f087200849b89232814f00e40c480a702ae1184270863b086e00e429c86d70c761ca40f08b5b08ea434c5ec8465054e16f49b988290ff6276485284c702722f4a23acefb271227ec0ec88ea814f062401c863b09c21b5c3948539014a00b401885b71226075421a836b08ea47ec4e980a7123111d64b192df12d5118631d82f8852f1a8c11386a9132d06260ab80390312039c14b418982ae00e40c48297995e2dbc29c8460831344dc01c863b02ae138421b86d70e520884018818916b62dfc01b84c70b6e21a42e590d312662f620a8c03102a2240425e85b712d10626270853908c234240c4829688c31b5c31d8021254a3e3c3c0844d1c6510e631d803121a611c421e82251cb6162c17187410b5510de39480650db20d3614f834c8847481c70d4413854e1c7a1f9c54308ba35021dbc73526450d66a1c864517522ebc29882a70e3e11fa1a6c701136d0c2629891e885f304d436b81e70f0a35aa161d0d31c150aa639480650e024f5a0c3c4d3030e3e6a14bd26519a108867188ded1ee6157c37c89fc830f05bc1ba818700ad085609088ec830f0a8447a416ba7fa2f5a092c96b03aa27f2090ce0112d500e632e803881bf18c43218c8280730be401c8f8508de329437e403980720be4092812100ee3e142aa816b177a2b64663846f087a037c57c843b1cae12bc25682491a66085470b805508ae0504665416b8242049401c82f900ee3e140b58a2108de10f457c843b1cae12bc124920082d701dc2378f85194a037c21d84af087a2be472b824924fe360c0b58215088611bc6528f851c9238520b5cf851992331462e816b19550486092803905f204847c28187146a2fdc237843d08762be42578e570492064e2218bee830f061c678819308de329410a8e491d0d061e237843b095e10f457c8ca5224e037c72b92bd0492369493f8187180e08547248c72830f36942aa82a908863a5a0b5c01d26c60c3c01841218072049417c9127024211bc21e8ca50b1605ac51f8b6708be061c5fc87ff1076201c8f485371c922f920b5c46f15f2329421e91270aaa395c0b592bd04420a5c5088e4916b90a5e237843d224e4af47c2846f087612bc652843d0c7a092493f829705530a9c4de801d09760c3c485429788de32947248be284432be42378e57087612bc652843d224e0884508824904c3110c5b042218c7a05ac57c846f1cae155421d84af194a10f429b89bd08863e14153824917e1048601c863d024a0be489381210442302c52d8a5d08de08547248c7684430be401c8125024211bc57c8e5704423e14221846f087612bc652843d224e09247248c70844311bc57c8e57087612bc652843d0c7a449c1108249042a110c60242219482085629b8f4882430854237843d194a2be42c581211f8e088442b878310761ffc7448b4b1c9108866068cf282430484240846f087612b4652845f0c7a14dc93083a114de3f3465d421588de10f457c858b1cae085411088570f0620ec0b587ff08863e14237843b095e329421e82491c923a02124c593049223ca110c46f194a05ac6068a6b1c9233a210ac45f0c7a34a410a416b88de) (ReplayFast.packedGroup 6 0xd52051c0a30216039601286710b6a00c407285ad024338dc21f40a3804a3e142e190d30072028c09088548147434c42a80a301ce00c42388ca521ce16642aa81c5095e10640c781e2830f11bc756416b893e16d42d68031087e0394518413f893e31847c2813e8243028c8738471095e2be472b812082af3c04226820282a3007c371413b88b60a1a092c26b04de06fa090c471194a212a059c313026602a201cc6770b8619d2012c02502422a3401c8729004a160409086a9093e31847c285870b86142405986f70dd613d442390cd085e1a22090c0250b86042e21480e724a60e4a079c46f079102ce39488270719029e13590790081009601c80a71f0a00947068ad90cba07845de8c4f08be02cc25281c3074a331c2a1858521a6007c1ec916905720444049872314ee4f340e5810a8167029c0128e0d027600e405380251c1a385c29e81e1189e117c32e8bbd1b7600840e190d307b249848b483910572331c091818304c6039c69093f3006238c4506810a804b029c7c2803901660094630849f01e61614051846f194a3492079c49f094a318432281e10cba172c86980f317ea28d45b182a70a86076c8698bf5074a1ca42d78be90e0a230c0ee81d909ea0a5c35283a281e7434c32280f318820fcc64340f3a1a6191422f8543074211fc65b8df31002007c153878722d221640b792ae804b00e4059865d014e07847c280250b0a05ac0c98039014e02cc7c2865d004a1614255865d0c8a150c22f847f10061df40128585254e07540df40258c8a07840d78543030e434c0908be1175a28d45b18bf51c5a0a9c9ae871f1006201c4008be91f9e1f1c41d878708de33ec3908de5087a10ec0df80250b1612bc9e685ff0c0609245c386b906de095c5b980e7006208942db815105c203cc39b89da8243049409081571881048622f83a1024211fc6ef8df3014a200c40082a724ae1df43c38b772411061e0c981e1076e05ae2218c80824b04941d081579a8211746434125a4be16fc6ef412188be0e8422540b383c2029c7c280390e522c54634816b0166048463085851cd61aa424f86a322e639c415389bf0b3e08640f7820d0ae104860598039014e05ac32e8bd71cba194c0908124816700e4053816b0cba2f5c58a8f850e5237540598c61094a172c1d28cdf204a127c1b581570d1650a40ac8613104e0cb47ac93dd0e5505ae31786410a0102ce01c80a71cba14e46ea865d17ae0784952877b0ff21e0c41d826718d202cc2e590d31ce20a9c77a865b044a399401893cd02d600bc0e681d912c5055e13381bf053e0ca420181330626486c0e9899c824b029c72e80390e5206fc38086db0806085208fc4c723d902ce39481bf0db60d32053c0a722c6029c01c872901661614354811f1f0a3184252857f093e055c31c8187024a056409c84fb104e076439580311e56083430a41259f0a061c0c186d90249061e016802f0a1208c4873869f1e3e124475d4125893e15fc25287290b0a1aa409286fb09ea13e44f286c50d12075c1df8031041a0e2a0abcf8500722ed45698cbf22e6383c6a781d500c9047e0598157023e1b4c05980390e52029c2c286a918c2209c2bf849f07461a6c7c291730d161b1c22b846f0e4a1a9419e859b087d047e059811f02af31849078508823f029c090811e82731bbca1488b910e904862c281d4823f00e431d80b30e52029c2c286a918c212942bf849f02421bec27a867b0d0a1b1435f8689194207248b986c32756166c23786ab087d02ce05380390e52047c2c280b30c7204e435481570dae4e84475415780721ca409c80b30c7223b47f581868273047c01c80b3014e161409c86d7031904e6059811f00721ca49ce8639014e16140ea80390e521c044fe81d9006216dc10440b380721ca40538585023e381c70586d70c661a8c3548a0701661c0208fc0a70072047c2c281390dae1b640ea815684131ca42af872b08de143421d41d581463e847c293cd08de329421d840701a5055e2218e3e827304e401c8729014e18ec0ab4187886a1be20abc5850166048209cc0390c761ca438080a7024b1614090cfa101460c3c48c80310b6e12f4503411f807218ec053811f02421b5c3948585256e42f472d41218242047c01c80a70e5202cc31d88ec824304e408fc039014e1ca409080b300720484053863b06360a0408f86d717a209bc2c287291e7e437c72d411f850218ec39489b704de2f4429c89fd024a157c0ea81dd279a0f4c190811e824318ec394870100ca1b6420189eb024207741f28f7313f904e601c863b055102ce22c86f8814f197401c80a70272055c0c381e116ae117c252836b093e31842a18ba1144218e47c2847f10063d4c2e59173074a2efc80493df04c629cc369815914ee209c059418782ae00e409c8639014e3e140f084a5093e082455c8c351956150c22f801f22d211fc81381110126200495a87872066061a104c639233e1e0c3be8f65100648b4a4f4157807204e40538729273a055c5db81e116ae117c31c847f10063d4c90090d3289e2efa0abc139014e00e4394939d03c218e40ab8db5186a1b5c22f932308fe49848698803195636f47e78d9d19a24ad41108d0482af078431c827500420ae462486d7004209d48cf8fa7238904e605380391b662ed413a81390b96434c23e8e0e8273)))) (q (q (ReplayFast.packedGroup 6 0x10bc004806f04ea13042638cb32372343203dc07b0a110f6e29f8a5502763e141c683a5048e01ec0188beb251e28ec06c817903f62f341ed81b70f5a1eac3d88fcf04ae51a21edc12b02322dd48478b88801712ac14b85d507b6172c31183a5048e01ec5cb943b16a62e34261925d100620048048f530f0e002c1318f95289e48249fc8b9e87b7188c14b84ab02761754949880310023f3c7a983db0b9512d60fa858888173c6489990f287b714fc31185bd074a01eca2785dd0f521b4c1ed866716ce076c5f643db874a01ec31185bd08f615842d7887b10f245b45f6944d00dd034e1ed80d302ca03bc00e834906ca252c36e86df08161fb43f488490fb61a4c35b894104a6255a248d0b112961c6c369851d0ece341a223c6a1097d10be958877d100614fc23f844724251056018838d09aa11bc21d84ad095e062407786a7216240cc1be870f0da21db4374850f0201100e0c388b885874c1c0774297860e175423d80731f6a0a5c0838403097623bc23f80d7058610547108e19000635e220ac07308f623bc23f88030baa035c7a9873d289e384a14bc0731f6a3e14183838d052e111c22e8bbf1c3235e42a291dd03da33240c1841504ea101c6de441580e63ed45df854524250a5e0398fb51f0a0c1c1c68415052e35c45db854524a2200c3be8c8d233e3dbc0c18db5080e330214bc6230b7a52342c580731f6a3e141c6829724a2200c40388010efa20ec2ff82a1227e19ac0b7842f24c2467c502804112ca4ad464884071a0910be5c7933b16f510560398fb51f0a4814183838d177e38646bc8fbd0306105413a84b71b7910560398fb5177e3ef40c19205095a12bca46838d263a187431c8d8300ee164c2c68f93058210bc1a343078baa11ec166863d09560c1c25a82cd060e1244255813b0c7a175423d845b01ae1ca4494856523d2402420a880304d23d4c9ef86d30e6216146ed8c3b07da3582248c307095618f416685d508f6124425ac08d03970e940e5449189560c1c09d863d059a175423d845b01ae1ca44948565082a31d473d8d9b02f2236c7778986882b105436b8cd704c6200c0268fcf141d116e23d86710b6a16b4184c0311e3e10fa183c4ab059a175423d84731f6a12ec06b830708ba116ca1c92671b4609bc808430788f612ac2ea82cd0976035c394856512523ed47c2863d071a47a4401877d1ea60c1c1378d4115ce01044d9849106124f9c6ce8ce500de101c6ed449189220a044f8430788f612ac2ea82cd0976035c7da84b517c62e541838bdc8977523423d84bc896b52342c5920509523ed47c2863d071a50ec8f48807100220ec3fc84c904d209b425d84b50b7a17fc15090d10f1e05bc0378ba9267641dc5c144b597d62ebc5e69333096913267da943b201211ec1668fb5287647a440087f9291a17545ce8beb0f1e0a847d480d7097b16b433842c183420b0486844bb871a2e345c884b79f42101c83b80d2896b41dc5c444ab9f0a120a248cbaf1bc24c746b4448388de10ec256843d071a391a057c787015d11f6a4680551dee19aa23ac28303de112400e44618c9a035a184c45d0c7a1cf4184444f83ea46f2225c63126ce4d72224d1952552034a21cc503222d10de5e28265174d10be20e86a70e2e106e286876688330b3423d861d0c8a01e20d6c6550359100e22e845b1c410fde34d83f687e70c1c06b4155994a05521f3c17111b905fe13b930a806f05fc264852b0c46117c01b860b11ce4b6c40043e5a046453a1eccfe502964ca4323919115ee120a1e4c31312090f16269912c877f1bc41dbc66104910e8e22e93948743110c5f8439388de32940bd439184ea09dc6e540d19f3608e415780d0871f09d413b8dc2871b1a7c43a438ba4f22fd21afcc870c5a32221accc870c5232021aacdf30c5201aa1a6cc850c5218fc645433596c218a45b2432d894a0de424f8327066a4332192c52b0a8a3682068c0d103550c863598e78863f23345ee430f8c3a18b406b43079aa618b439e42c3977e1cf45dc42a981ae1ca42b088c7119610c492a83c500990a5e270847b052d072e33880d70e52072a084cb170962136c084429b88f6187431c80d6852f14fc3b8410788f618741ec810683f704c40fd8324846f1e1c11b42878efa1e7c9b48f1084fb066c8538fae84c3176c86e42578bae076a11bc179046e076a004c0350c461174473800922d109262e4940e846f0c1c42c4231a16220d4819837d11e908862e385c510c508563408ec4841330ac616862920a1080e0fa825a82af09dc0ab41fb8dae18e482741dd84ea07720f6c2770405078e9a0879b21d907860958fbb24ed07760358eed1885076e2618d2a83b309fc0fd41d78b7a188c78041d59b0e11548dc41d386ea02640a292ed063a0c520e7d1cb05121724927837504be006c0f881f505960d041fa93ba839b0c8418f8f0f032a07b49018346839700e42b2844e839342a40e7802a838b1894a5282a710661f2483341c3833644747a7419386fa4eea0c8c19b0202093c89f418988de0642072c1310a5203920b5c26b04da2f5a09fc3e707d64412080c4d9201902ee14d91411e4e07bc0808e7d02ce02ec00e410b844e4cc2072c17914fa2b82051c4f103110096051802518c204fc0b580e50072127c2848587224615ec0e680311d3e10f421f8e3708de) (ReplayFast.packedGroup 6 0x1b420fdc4ed12c61b4c0228b0083bb12ac0049482809b14fc004800b0956000c23d804d1c562fd420c8fb508b6321c06b822d0e5235542b2932f11b50136255800b0012000c23d804d1f6a12ec1f98be8809b12ac0048003074614fc00581d908fe200c7e781bb08f6013404682a108b6035c9a087290e3e159446d932f1a95076623d830e809b12ac0048003074614fc005847b037611fc046880308b63f3c06b93410e52159446d89bd039611440ec8111025601340ee89df034a17e44c341dd980e0a9c66341d9a0a2258c0a48d4a839710f449c843a80231e84935400b895600240018f850016004400a8d98802312ac7c280150022002c03984ab02760024001838d1cf23a141908c7302f2072c73f862908fe4704a0c8bb325664b0c2e541cb80e631cc73c817906423e141c6847b0b0a091c6ef80310042036490e8df11a86339c41a8f4f1ee2038c0e581f10ac216bc0908ccd046e3a1a008c00b095601ec00480031f0a00545f0400b895600240018f850022002c0ec80151b5507660398015190e2b14748400b89563e1400580158af614241c692c50b0209fc24b840b0d1610fc78f803105ce0bc40ec86c50491002e005801100e612ac09d8009000630bc6d086b3002a369c314926108fe329c40094130cae3d3c0f784b4802b36843598f85071a11ec2c282471ace00c40108577002a18b46d681dd194e3dc407185610b5e04842c9823683bb298c6d040159f0a49848b48ca7022250642e68bb28017004403984ab02763e141c6800b0b024b142c3801503ba18a41a6806b18f233d42fe827118b5077609791db20a2008461e40158b0e1604097853f002a1874314806b00423c443c082491dd2518a00acac50af6161c097838d252651948ed822d23820084686816f196646f404c91491d85002e0088073095604ec03d8009000611ec00a81dd06b24c748ed826300423104005915083bb01cc09d807b08f6075c0ee862906aa3a2c01091d904090056008812f00e612ac00480030b0a005463d919d004245d200ac4ab048e00c406c85850a7e0044039813b0012000c7c2838d08f600547b880e30ac216bc090859303ba18b40fd82371d26095e5008d56846f0d1c2d68577084e0f8c43141fb9ee20e34123803101c604842c98347106a030c0ca41dda526476c4008021046e379a00ac009000601cc25580110a7e01ec23d8561094e005456281a502ca31146a540159f0a091c018838d106a161406c853f01422b146f38ceb23c237c4922806e802301ec004800303ba12ac03d8009287601cc09d80031f0a0e340088b9b172e16049628509173218a423f88031f9e4a54369824904fe0bc42058308802312ac03d8009287601cc09d80031f0a0e3400885810af600545af833520a204ac08c8131169e2d448218b58802b15ec2c08f85071a10a4431844317ce130c1028fcf1caa04c441f8ded17910046039838d17d22d8c11b81790f56200492e88d706a22fbc0088015048e3f040188b8701b206dc5d5813116e6423c0df41dd97ea16041d041cba8322ecc8dc92b283170cc47844009871a11ec01290ab1f0a214419f833d21e60482001c297095604ec18385d508f6000c14d88ef08fe200c7e78f5308b6035c00487291c32384c6248d710aca1c140bc89871ef627fa004c47b0baa116c06b8009031638820ddc47b039500262ea847b08b6513c06b4003852e11ec03d8003001206ec0eb8de08377000c25580091cf6366c14b8c7502f214cc596807b17c6295409d919f004209d43bd878105721e1c3d886350bd64a043f98859048e003c01880d90376084c759400980f60a5c23d800903af454404bc27900150026311800309560a5c004809718523584010827513820ae204bc009000612ac14b8f850baa172c31185bd071a091c01880d928fa30ec6ed853302f2280491e8df11a160e3c8478cb08013188c2de800300f612ac14b85d517ba2e545ae831f174e05e48d88e4f100200443c3924b10b22e041508009006200b412382ed0ba212d412d40098c462f748d888090f6603640db81112012098c13992751789000e03d8297095604ec7c2838d08f6002452a80030b0a45440eb81dd1b4636a429284c30c6a07b49308d85012e32a20eeca55000601ec23d915103ae1614161825683af01ec5f5928f173a28ec0fd84bf1799000e7c2838d03ae000c6188da31ad21494261919f004209d40f6877b05723614a0986350cae36a441a91b913d1000e0ee825704ea37a403586350005095e09792b1085e1dec3c086351dd23a3412b8c8283bb14fc097859d048e00c406c82b704ea07746f491550986000c0008260856f091c01880d902763ef429f812f071a4ac4217894b0ef61e0430e86d30f0e3ae43d88ee9036e06f40b783fb22d631f4037909d04f6353417b883506ea0abc1569339056e0f2a0ebca5500f604ec2ea943b17d64a3c5ce8a3b02f207ec1ed8bcd0ba22fc431a847f10021e1c42c82a1096a5082004c07b052e12ac23d800922a212f40eb84b712a612fe146800a897b12ac14b807b08f600248a8943b096f4024161c263001708ec0f78ff101960d5c1614009852e12ac09d85d50016172c25b81d70c463e141c68577097a09d46b18d5d0a4a130c9308009193a410c6a844bd9382402225bc1d70c4604bc001853f28ca)) (q (ReplayFast.packedGroup 6 0x2fc2116c59d0b9500fe14986f7083e18540ac83d3065a01cc252803e841311ec012820883b3127c724868b0dce1a3a01bc03703973e142c0800308f6129463085090b0e07ec1c68df9093e15ec86686eb02fa00940468205019e062e01887a106e105f62bd85090b020214067803105e20bb42f840cf839605f497580cf0662166c090417d887e062c8794037806e11ec0128f8500061294630838d093e14240ec858521c619c40fd808d2556081406b872908621aa42b386890d4a1c940be843e840b11bc361805508ae1b341ec41fb88e611f4a3d41d9800614241c6847b004a3e140fd820f011a05ec94b81d9064a116c06b8729242210c47f141fb8006172c284849f071a11ec0128c611f0a07ec102817b206616bc22d80d70e5210c42b3868921ea211c97184fb008a0972104c0d70e5215243eb4205974605841318a7114ed07ee23d80251f0a075e107808c80f708ec0428073000611ec0ac841f1f1a0bf4336855b192e1cec9178372807f107c0ac92a11eb213c4a0d8326806f11ec039800300f61424042803f03ae127c1c684a51f0a01cc2c2857721620dac01b8c2f1ace2e6c65380210dc606fc0bd818d1b42195c6878626806f12942c2836b093e0e347c290b10aee01cc0fd947d184205ec6b180370a56195c804818d28d507ee1c68f8503f64024295817b172d07ee2c28b8d00e62d4c252836b093e0e347c290b10aee3e540bd818d172e00dc32b403f8a12021403d847b00e600fc0ebc1d70b95072e93f918f0b4500fe0018509010a0e342528f8500e61614123803101b200fc3168623039605ec19281fb243206fc1028c411bce4d4c93442058042208c3718781180e33ac3d8915a83f7000c28480851f0a0e340bd83250c3a091c01880d9094a16141b5849f216215dc039818d03ba3a4c12b835e83bb127c1c690b10dce12942c2836b0aee10844f185af27062acc27b8944839700fc31182470062036400184a50b0a0dac24f838d1f0a42c403d807307162d8c5d68b730a8a008c09d8b87020e06fc0948313015a40dc0bd87af22b62fa2083c6e70842053498d403f8006041c2a284a50b0a0dac24f838d1f0a42c42bb845d08fe200c3be8f6f039649a4010803f007a06fc0c68c988397117423f88030efa3dbc7a984a50b0a0dac24f838d1f0a42c42de947d201232342ee8cad22b2098c36980df02f6323c01b8cb2820f000c03d81cb0a8a041a0e5c24700620364252858506d6127c1c68f85216215dc0398b63175a2dcc011813b170e05ec5f48179031a06fc0ddc12912aa0c4c41b418d827209ec06f413ba1da3b841f34107848e00c406c84a5093e0e347c290b100e616f4804925104c6200c40388091ea620ec3d985dd02f6174c78f843f0b1616b462c82a104ba0bdc1bb837d07f606f41d38b7d16da0f9c5ac40df829a0de41e8404d80d248fa005c3fb234d002699a831b0575000e25580030b0251ec00185870a1200242c0804d001611ec04680df1ae230a46cd8d971ac218c41538227027635fc132887e81bf000c00485810a12002c23d808d0b0e12ac02680df1cf6386463a8e811bc214cc0bc8643044e450c09d81111c86412492340df800600247c2838d0b021424005847b011a07742c392c50956013406f81070a660fb46388c3b044e0a2c09d8c57080209944d5898f05ca0d6c1b6413b818210a2083c581088639da06fc0030b02002c026818c80070134004800b0956000c23d8e851cf2366406f84bb07e5037e00484ab001601340018e851c2e366473c847b18e62b8422d878701ae20046a9404d8956002c004847b009a00ec06f858110e1037e06f804d0076002400584ab00063e141c6847b1b420e8c6bb8dab020e1acc930935d1a8206ec65388011ace02347cf87f9072a1e3a06fc4ab01be14fc026803b0012002c25580031f0a0e3423d83a3020e476c93081bb25260084046880309763f3c06b87290aca236c92c8de710ce33aa026c4ab009a08b42c0947b009a08b428485810012002c255847b011a04ec6bc8da31b52190ca5d90508277013411685810016002409d86310c5235d209dc04d045a1424004800b08f60234a5d804d045a15ec0048f85071a1604284800b092e1a2c25581cb03ba161c962820920a235cc6cf8d63054e089c4e0905108a211ec046813b08fe112c401880704ca3f3c3e3806f03f6139c06086ed0cea131c102422d8012002c255800308f636845cd8d771b561acc7da845b0c624d7403c8413185d0136255804d01bf1604a3d857b0b0e14242c08009001612ac7c2838d08f602340e584970d1608b414b80df0232098206fc61d01be36f47108c511c4e45ac7f087dd0b4e205c00086e50f7a2c04007826303f9037e09d80df0c86530c74642978276160429f8f8508fe200c4038fcf0f8e4d0413090511c4237a47468d4d044e3b64923806e84c304440958131290234c44c08cd4845b15ec0048f85071a1604284800b08f6023424b868b0956072c116861d0c6218b403b86e505162c02116c57b00123e141c685810a12002c23d808d092e1a2c25581cb08a204ec0ee8587258a14fc23f8803100e3f3c3e3934122860a2c088905109da07ec3698675040a4e6c2218d48840b0a2c8a1836b040a34346a48c191a3a059c11382a706ee4a4417042059db20df403783890eae) (q (ReplayFast.packedGroup 6 0xc70644458006111228cc0031c1d145e0018e068a1b000c569450780062f42282c0031cb9140e0018b048a03000c72d44fb80063982278c0031cb113ae0018bd28993000c73444bd8006362a25dc00319b512de0018ce08907000c66c447f80062dba23ec00319c511ee0018a6688eb000c651445f800632fa22ec0031ccd116e0018e5e88a3000c73a444b80063822224c0031add110e0018d388883000c6c9442f80063622213c003192910960018c14883f000c69d441d800634f220cc0031a11105e0018d368827000c69a440b800634fa1f9c0031a310fb60018e0a87cf000c73143e3800636321efc003161d0f6e0018dd087b3000c6d943d3800637621e8c0031abd0f1e0018dce8777000c65743a780062e921d2c0031bad0e8e0018aba8743000c55e439580062ed21c8c00317a90e3e0018a288717000c5ff4389800631aa1bcc003184d0dce0018c6486e3000c633436d800630e21afc00318c50d660018a4886ab000c5ad4351800631a21a6c00318d90cd60018c4685db42ac01242dd8be60b741768335154a120c66140b5805a49fc05a433585ba0cb62f982f085db0b741768324864f01f47829228864b17cc190d27d094a1e842b580cf00610c7e819848485db49ec16ec00305ba36240128085059a0bb216ec003061e2e4c252800319460ad40018d8d184e35bc2f982dd1abe083614b857f041a3a9c74f8449087d0b76001862b054e008c113929700ca099418983dd05ba003ca0887c284c30f7416e800f04c21f0a187c02506130214183c5f30a110bf62508c9285e33f9c66142efa95616a2176c0031c0e3b545e842c3999e14620a9c15305850b9e00180251add0b960f793071fe10b0e2128f24857f49fc7a742bb82de503215cc0d901bd0a460f88290856f105c15782f6855b213c7cd82ad00623404725411d8cae047404890d510361ed43d1943f0f16003c02941cd828a0732148c593055a088a0e5d2ab039509863db85b884b307bc15e831b1ca5095e06e88b484830a0c954919508de4aac26681ef030e090423a9035088246cc2cd8259067a41aa11ed2ab05064aa41204207895a3e4c20e87690ece143c1034209811a0caa102d0e721a615741024207a36a4342102c3df0961041e1c690d309e6172a001c0031f0a041c0ffc471087a165487390d31172125c8118f1f2572081a0efc8e90e0e234a0e5c5cf03de0a0c7fa92a90bf6183a09dc1ef05060afa09cc085083e077c073823c820f000c238843d0b2a170c86985888017195420f872d1df2002a06fc1712759002e005841f1c5215541e3407b90a209ec1b782b2806f0c4c06e81e08017195421587130aaa3702001c1cb020e002c01b803b08f600947c280df000500de08380370006172c94b807a806f00dc083c0030b0a11ec00580251f0a12946308509052e07ec1c6849f041a1e8404690e3255210fc10286aa806f11ec00580251f0a000c01b803b01bf0eec2e54037801611ec01280030b96129403d88b7006e041c6188c511886302462f854521b60c4c06f41078006172c24f800b1f0a129403d838d216200dc09c8257020e33bc1048cc8820f117c08380dd004604ec0ff425782720e3400580031f0a06fc0c182098c7a05ec22d820883ff03742a28129062602b481b87af21b64c4c69181d782de446209cc45f071a002c23d802500063e1401b8d791b0a36ac219817b1b46116c68b80d6820f11ec0128d691b7a37cc6e58545204247a206fc0dd025220da03dc59d08f6002c0128f85006e000c0eb82568017072c001807b03fe000c005803700f63e1403985cb094a127c06f8107190e30c452c928d1812467c093854518c242c401080dd0efe37c481b816f21da02ac60e808f28cd041e7c2800b00f6000c01b85cb01be12940838ca919de32e42a282750042409c15c8cf30c3a0772083c003006e002c03d85cb093e3e1406f838d2162091c01880d9003e041c6d58545027637c409c8d54820f000c01b800b00f6172c06f84a51f0a0dac123803101b2127c1c690b1020e007c2bb8275204e098430e81dd1b5e04ec0c68d5884c3467c3be880304ea0e3400180370572182c2a2817b1b45041e00f845f1ad237cc0938545027645a46898639020e37da09cc16f029a0de499340df800600dc005829100f60adc2e5849f0aee12947c2928f173a28f412b8baf16ea04e485880dd00460dac09d8b89029a037c1bc82ef079901ee00582610b0a01ea051c0a30f29002e15a8dfd0006002c0ffc5850535002e15b8dfd006e3e1403980030b96091c2528577093e07fc1c690b10016302462f81512519002e01b8003006203646fe8f8508be0aec6c281bf19aa42847b7929f07221514813878122d237c424087b10c3a05e400586e713c601ba15dc037006203646fe82bb1be6054467742bb88be000c7c2803707220aec6548cb9191a04b40108545204e1e048b48cf30f62187400586e7036e278c0bc8cec8577117c01b8003003e04cc0bf86e30f021df46b487b1100615148139337262611fc6fb83fb02f2187437389e31bd107fe0398a55251e2e745fa8a3b175e38b45e68b750a8a09cc06e81290626008c05687990f2240dc3de87870f5e07fc0039281266e003c1099208856f37f4001859d045a0a6e11d8297894a00c42bf80ce84c302142834257874a) (ReplayFast.packedGroup 6 0x36c01f846903f20c1c1108c0d22022ab455586fd1b4d08862348f8515320882183c5f30563022428441f988d22a5c54a8307011207e4184423580b2036c01f8a19143611a4110c4e303f30ac4110842883bb385462e8e16839f1db47bf876e81b70cb402cc30f07a215c402c8449220230340ee83e280b30c3c2b883d100b2036c1f18581061e00fc02c83d10ae2036c1f1842f07a214ac13a85bd233e1e0c7b293e10882199c1e8919f0f063d94123803101c63dc413a8f850a8604842c98347056e09ec03286df0bc5036e06d8f850a86061e2f9810d9d8600560c3801481b7317429540b1830e0a3a02cc03f08ca17cc18783d108ea10bc2b8813500b202c4224808d04ce30342958289039e50ca058c30f0ae200fc1e880b107c61604187803f07a215c4232805901620f8c123842f08ea04d40108f850a5609d4a2281e7097a1e0c3bf87811eca40dc77493e1046a110432b866708421052058c475085e04d4a1784290a55016623a842f0ae204d401085790ae60194201816d04e20c4c3c1877b0efe51143de87e50f0e40dc25e81f9064a4a1405880db0cae023c00684d9021a3ebc1b4816f075e473402c86db081d08d62638091046910de2de8065064a09cc36f88310f31100e2f6882300c90c962f6903f00c900fe252803e84ff09c454987830efe1ef481b80b2831b12ec21385eb21a902ce83f80b282671b4c9b9411d8266422a01fc4e1023a063401f855904fd0c266ad8c0d1acd09fe1738025181a07762c0852a831b00fc984818d215611d20c6c03f0b02077401f90ab0a56138408e82750a8600847c28577093e1b8c858806506d605ec0c684bd0cae343c87741dd83ba3b4401f41dd811202141e840b3804202ca01fc03f04fe17cc19081dc84ff49ec012403f807e09fc89585ca84ff100c2e5830904fe09241f1427f89c204741848329049211d4032827106260efc13f843708810a4e0428508807f0c947c285f30b961bdc149803f088a150c0be4445946e198c580403f810a00fa192c40309c204741848163064a3e142f9854300ca17ac23a83e304e250bc189852b065224dc2f7817c886f1aa435189a288070c2419283d085bf09dc02140f5829606bc0328329041a04a4189840101ea2532106c14b00ca0ca43d340cf846206ec00980ce81eb4cfca0e40139c76127c2bb84a50b02167415a80f50025075e0bc841681eb4a5c0328401019a16e47c285290d1603740948403041a075c20f40cd88020a9c232862504da0b7c03687c30f8205e40bb8f530ff6179430086d90e12217c3fa84448027127c2bb84a50b0211947c2850d08be149434580dd07b2443c22f850d1f0a4a5c819832900ca0c4c09480ad0f321e443de87e50f0e3ae4a1f93ed001e004c0f580770dce03d41f98fe5029627541be88fb2322033499340f582e2016480a80f4819f062c0674403880205c408b820d9e9637920c5c1af0be60832067c2b50b96314c0d785f3092e12948128055019e11bc0c543c981ba0f221eed479257d06ee1ee858503760f7428385f30bfe141c51585fb257d0f760dd8b5d0462180c5db83dd08062f743028ba715c217243c6880b02f20a9c2328507044e18ac2c8824317ca098c415843688072d745db84030c0b16045ef44038a0e0a9c5d38465044e18ac2e49147170205c46f282430f1a098c21b87c705c210244158be487bb2f84505840307ba2f72201cba717c209845ef8a2b0a0e15dc20192be8c07180c0dd860d0a0e11a451b46038376180c30281bb0c1b141c305c5f3198518162838469091b19a4044848c8c07138c28345918a5e18ac2c845ff88ce4afc2bf849309620d0c2cd843c8bf715fc20145578aae50aa2c8c4090d461c143a741bb837608c42ac859087bb414c5704261844e18ac134826100020f72130c227054e18ac1348260899f152c32342498112198c26782488b2306bc19244cf89ea123a0ddc231037606bc0eec08d060d06ee11881bb0b0a0a6a0ddc23105360d54252847f074e17cc12380310b5615dc24f838f0d16424c1c9903309d609140bc843f0b5a06ec032942904f60ddc0ee86d125c609720ddc0dd03750b760d78065080204a444788c51dc63a8214dc1af0be6201416e81af0be60a6a16ec1af0be60b74402417da58a12940be42dd8b560e3c2f985cb094a127c6fc817d0dd64332118c2dd023a08c471d842f058702540124231823a2e541968506823b0b7416185911c76129423a8f850b0a0f441c985f9097a150c7c282b5093e42c42c0852b221e133c1bc8465023a052c954910b0462433c1be8b17265244ec3b245f9a52e01922c8c5710ab317cc176ccc324fa152c2d6859085870b7417680870ab21f64247416b8586146a001c00302d517b600188c88bd7000c98645e980064c522f0c0032471176e00193888bb3000c76d45d780062b322e9c003259d173600192c68b8f000c58d45c5800639c22dfc00314fd16e60018b148b67000c5844065800601922d5c003144d16a60018bd88b4f000c5eb45a380062c1a2d0c0031605167e0018d908b17000c58c457980062a722b9c003153d15c60018b928acb000c5bf454f80062f6a2a4c00319b915160018b1c8a87000c550453f8006292a29ec0031cd514de0018dd48a67000c7324531800639ca295c0031b1d14a60018cde8a4b))))) (q (q (q (ReplayFast.packedGroup 6 0xc40c480d922b614ca02ac0210a0a3c443c087b10efe40dc29d812f007614a406e928723ba06dc192808f09824912013c015045a003415682471f0a00cc14b80810b7a467c13a87830ef63d94013838d052200c47b880e302420d1c02b85610b5e08dc2ef862100a9015e123803101b20e340178033052e467c3c087b10efe1ff413a85bd1f0a003411684650312128c23784d5087612a402b812f0a76118c5e381b7037a111c205816f07f6199c2484057a33e1dec3c392810f021ec43c187bd04ea00842d085a3082604540b880f700ae06d410981fc804f00cc14b82ad233e1e0c7b2877b04ea16f404085f3004e15842d784a70d06177c2f1861d0c421b4c07f805589f6076c2644027810200cc14b82f9055a467c3c08ee90f621dfc81b87831eca09d42c08021048e3e1401d803108de036421d84af01de0d741ab802700aa120c231847d0cce105202ac38d15f23e142f98249064a09ec1ba8055079604cc27d402781b200cc14b919f01a6009c24140d381b20204019829705f2467c3c087b104ea00ec166853b08c606dc06981bc804f16842d1802708250be609385d6855b0f1c01982970a7604bc12385810a6e16f45e38419055a0be41ed817903b61eac8ae803085f313648dc82f78aa60192156c53b025e17a41dd82ab9e2247743bf8781098201ae81b87b11dd2092200ac00d045a1404019829700d60084788877b0f0e119475c909d08860aac29e80150042140478887810f621dfc81b853b025e00ec2a482f901ba13640db8a8306490aae019829700423c443bd878708ca3ae484e84430f023ba43d8877f206e14ec09785bd03b60f9c26c82490a9209768dc927700c9092629d80dd28964a1c0db8065011e4912006c00d2612003412484e30019009e09384650ef61e1c94087810f621dfc81b8eb9004205c40488d271f62015c0da90ad288202a401384cb05560d2c3ba400d8be605f4006403d84fe0192006c46500660a5c116800d0102129401e818d80423e1402785cb048e0e4c1c68031055a036403285d3058609fc3c084bb0f6214bc8ad403d9f0a172c76882470aee0e4c1c6803106d6127c345903301b200f413d942906ee521c12e403d80420194161827f031a1dea006cf85074201ac25285e9077615dc24f812701ba424c345803d0efe40dc87680ab0832023c006837d0f4a3af2116c22d05ee00567c285f309460e348668f8500290bde11684290be605f67c2849f071a4334375817c858701942e991fc8537119c65291ef1c92461214bc297006600ec0279317007d0a5e019803b009e00fc2c28081052e10bc161829b08ea14ac2de80330076013c01f823b0be60f8c30f803101c63c0409080651e324fc2161c0330076013c15bc587007d0a6e019803b009e00fc040829b056e02042958033052e10bc00f803b009e00fc48f84bf00c90ade019803b009e00fc11d8030852f00cc01d804f007e08ec04085f30b0a0a5a14dc58507c50886819896082b7304c24040dba65e0192019c033262e00cc2c2803302b602040278eaf037615c414d853b1d5e15c411d84650b0e07bc9ad8f4f0b4e01942b28cfd01b500ce1838032841711a43248e40839f04640b894432681061e33e856f26de42ec7524033841600cc0ad40db82e216f406d4033809e061c019803f0a7616042d385bd071e091c7c2803105223dc40718121068e0abc0e7806504f610442d682f6839f16042d383a704e641520c3c2b50b960e3c7c2818682b7056c98b81ce83c3161411085fe839f056c0e78eaf03c2161c2d341e181023abc2b8847f01ba14ec11d827903de3fc418881e100ca0c6c7848030839f013c75781ba82b70c1c10584e108523e142708081009e17cc15a803f0b4e0e9c1c7847f01ba10dc13d82850a9e108402a85cb0ac2091c33393ef0b5e073a02ac42104f611bc21e843b095e12b402a82470cce164c2c68031056e0d1c0ad8f9306ca106a02ac4b500aa174491b4285825608462de86210dae1b2c40b8f650bb9082e02782b5037507e61428b291e4e07bc1f78e7d05964d6c1088331017e082a040c081078206bc02782c315c607e2040c2c3078206bc027803f01023b5a119c5c9050a2ca479381ef04660fbc21c452d8be614b21e0c3c10af238ec161457987820b0c7858f0d010e15ce7ef94ac8ab31874317807889cb529436f8814878306bc02781f8858706bc02782c303f1081e34e8206815f119405741c987820722085c269021513760d788da88c7008483041079f0a041a029c46300a5125e09b903c82a702140a94397872e250a246cf8520ed114e7c2886688071a0c20141ff9f0a07fa03cc2cd00f111160989396881f472c82144038cf613721d7c46513b10cb6332815a861307540c142f98a92298c1f341f9807e07e42c285f31fce17fa110d225257d07e601f90cb0049036ea21906c80b3198c0448a37091e114c67a8562807f00fc3058058807f00fc02c80db03f208846dc84690b0215dc2468309046a0be46068aaf1d5a22e495f42f980423e1454c8d7700ee16f413a86210dae0be47c1905f193e2814187d08f030508d66cc8c0d1ae1088602c81f901b600fc0dd8db9173e14e46dc8b9f1432286c234858109aa15dc5cd86d7289e20bc77484ed09ca04442638ead1a4a195c43190f706ea1d6a0fcc23500b2) (ReplayFast.packedGroup 6 0x7e6914844883c3013c008803f0b0e020400680110176013c01f81cf09c217cc0f041cf8ae21124606852a816b01f47fe8e3b08ce02d205dc1f9052e020400881f9039e138400685f3009e08b406084e900ca02ec1e882650022020415384650b020f8c31582270486343c25584bc845b020400881f9039e14ac31285431f0a1384182806508661b7c86b86570bb223c210ec467057d07e6008804f007e00342f981f9010200440e7804f007e08741168657046e286c50c857f1b9a182a11bc4c7054e0f3c091804123ea1dec1d78aaf15623684180822f82424afa116c011009e447c01f421d8a5630342b841cf802202040e7800d052211220e7c011009e00fc040800d002217cc2248a991f0a16142bf8863060217fa0e2c2892396172493e92bf071a4bf424c85751e324c044f792bc818f3fbc1a980c88027026457882cb06860872000c12b01ba2eac0008ac28023004c00880c70313020491440e5a1b63b8424b40d380fa15ca009c4ab0025033e99783f280270044063803b0026013c2148587019d004e00880c7001a02042f980d3054e1564009867100f21ca420485470ace230c4f084dd0e061ac494b82a88027004406985f3054e031c0068081009e16140098561094e124c2ac85af087e24342d680a700f2151c4de40d3818e003404085f308be149422580d30ce20fb406b861f0e52159c29640d3801a16141ec80130046145c0958ac2818f08bc06980c708d22be477340d3845e02042f980d3019b033427140d3845e031c2f992bf05da4892066c32103c1031e305822e815f4afc17682ee814f505c165833f065e03ba036c4c104910046008823700d9025e097840104d6029c95887830f021f1c3d8935e80db0044063822f054e03040328401007611942c08587031202bc28083c70c56099403684ab02e205e404b40af818201940988401054e14ec02880e50956025e27484168023033465a80cd018e17cc02780110376025c2bf8c0d094a2c94593822110c5025e02780110376020427184a51416128c6068b251bbe2c9c85880972832423c5d940978042010c3bd83010f0e2b8473c4011815e16142bf84a3012e17cc0f78281002249f204bc53b054e034c0df840101ca04c496e81c50c56029c5198097170d071659f8e8b167a36fa069c53b08ca17cc2de81c5181a073c5be8a2301a502be271853b001a020405782610aee128c29d80810be6013c13f82ad146628d411642ad958a0ab40b893411da63792156ca891516352c18090b084ff02640a2837523122b2c1a28341134d098605782a7009e0a7c0df840101ca4b742bb84a30672025c6a58a8b016102be2bb84a308ca16f40e281cf04c23034251827f16f2285450b826921623b2c180882917061fec057427f8aee128c02781452312025a130cc0d16fa288c04b40cd845e031c153800d08ca03343ef80650802098425285850a0a09fc136806d02f212ac27842618fbe019429d911f05590336117803b018e062415783c70a0a09840668306855f020429d85cb055e0ab4183c30500c90ab615382ac855f128c0278143231202640a183052216019485881c50b710ab620081c525ba107a13fc5f30a4d097e08c812f0ac9076e20c83990ac9075e0b881d6818f076c12f930f04be076c13f800d0a1a129429d80c1030604c427483f3098e05c47c2808108ca013c325885b09563b0c69681b90ac2069403b83fb188a4e1c37280c7073a262a12fc25f03b60a5e006829180fa216a12fc1db04be09fe00681fc84bf003429285bd08ca14ec12f839b039e0fca12fc00d0a4a14ec2de84650b9614347c2857710c6073c1f981432225076e0ed8237045d09762348edc846f17cc070cf85198603842348ca4845f003404085f303bb013c40241db801a013c0ed81bb03fa0774006822f094a385a117c585001a3e14040911f094a2b5470a8a050afe0bd44318459256907767c285f3094a128c56a8db503ba08b685882218602330a0fec4a50a2d076e29d800d1f0a11940ed8bbd072a28842de84a3039e2dec794800d0c160e520edc53b001a3e142f981db03fa08841168ad91a422f1c2bf84a30b761a2c66184d7090908b62c28f850b7a2f1c53c8d1f0c3e15fc2518f011ba50886006853b03b607f4097853b001a3e141108ad90afe128c3458ac50602387a110c553061107f629285bd178e0fcc0ea806502ae187c2c283ec83b7076c00681fd1f0a128c5628221060208b456c90b109c508b67c285bd178e29e468290b118ba347a110ce1f1a3a16f45e341fd83b614ec006812f1f0a128c56281fd08d2136469291b915b2084e2a9818283fb3e146db8e1f15ae31742a9830f1c39076e29d800d1f0a143429283d90b7a31748cf8bc707da1dec3c083f303b63ba422584d504b9062602780cf89c2033a099c1271ede05e43c087b11405048625690e281ff09fc0374057828a462402b40d1829a08e406880a119250346068884e81a7119c95f8ca524fe47bc2498220812f119c65291bd063d015602a853680af09ec04c91b9045e37b40a2837508aa136c15789a704be0d1477240338a8e14ec27d400d801a0204013c23b012e00c2006c3070019005613d9460801b00cc0068015055a00841238f85052e11942c080270b721414097853b1e221dec3c087871d721ec484e841f00aa)) (q (ReplayFast.packedGroup 6 0x1004166804f0b5202340968041112a1e043d88175028e10740b89039127d05d6008807900ca1004166804f011a003406885c504da22ec14f81ef03ee16a409680410f021ec42e382ff096e03740da888502ee05d405382dd1e120a8c1a483610fa622cc45887bf0ce21674115407981a20044166800d009e037c03c867308a21024317823711b1037e00680d108b6075c20e80df26a20c1425b40df801a034429d8011059a013c2d4808d01bd075e00680d108b64cbc00680d10b8a00442d4826f0bfa117426c93ff00d612da03cc6f500f2075c0b0919083af034400882cd03b901e611a84e10e5200340688011059a013c22e80790a5e075c11bd297011908d637a814d2322475400680d108ba12dc0068133265e16a2118c95d09722562116c17109fd0886958922300dd083608c869510224b82085c637021507fe45d88bd0ebe23020fec93b034e24720fcd06d102224fa0ebc729009e075c0d288a70ec21d743b18755115622b445288af0d1a10041fe880c833331846974055825614ec06e91dd153646ec02a84c50f0207dc3d88ee9093606f437084ec80d704ac00f806b10ad0486297853b09e101ae3bf806b0f010426235927d257e32942ca833b1a050356200938080db102436b934680af4afc7908b1703320422008c05700da00440688077801a0c9c28c401180ae01b40088395001a2efc2358a211f0a340c2bf8076816708341d2406d856a009c02b8011001a16a4059800d198616a2013c02710a9015e02b800d00da1464068c1ff10a901b602b829100ae3e14008800d177e03440068bbf094e125469740578022015c03682b50a0d01b600680831c0a2f8a02bc011001a015c03682b50b4d01b60418e0517e9015e15a801103c214ec00685a900da015c2b084eb02f2048487384a30962091406a80311dfa46044814057802200342d490c9002201b40fc83a7001a16a429d81fd0c3a19542a785db0dae015c0328405081a1d4202bc04f00ae09ec159856506d21a548e38ec883fb00342d4853b1f960e442a785db0ad218cc35489fa83f30044090c00d21a616a2036c01100da003486485a880db004423f800d0b5214ec1d3803700ca037471183030ac900460fc806d0022385c0068e2b15b23e142529045198e04cc70f401180da07e40068e2b15b23e140088ac51c3e408c0fe92bf0242138a0fec00d1c562b1470f8ad91f0a45320fcc01103c30224702850880db0044036846b1f0a060c0f085850afe0ffc6528d0283c3004403b806c83073e14068c077094611ac95f8ca507ca09144d74077a1a6138a036c06d002201dc0f08077002200340fe8231045a037400f8f6f02661dfc81b90ed1a463534059c089210501de0088f85001a128c03b931715be088487140778022129400682b11a46281470c8dbd0a76131c701406d802201b405980770b0a073c1ff4077839e0344702846b1f0a36d4660867f295652b413a919f01ba049c09991bd0c9e1e0c3c08e1308ae14847b287b1208216ec2ef81bd03f201da068cf8509c219fca5591bd1a5d02ce036801103c200447c2800d009e07f411680dd1ede04cc3c1877f0f7a40dc11880b30ba2097471080d101fd02ce24f8f85261215dc56f8dbd1c421a2c13a80b308d2152c36193b7030508c6a5693091c3108b60068cc919d24c2419041fd80220034270853b025e2b14a5693091b7a388413a8db91bfe252a0fcc7450bc5073e2698d2e830f3cd402040ff99da03fc6f4406d8022061c0e78f8500d9073e0c3801108d63e1404c8e05094a128c0e78ad520363fb422b41cf8022381404c804f0a7604bc2a98ac50306051418e81cf0b1217443a386af0ad609744978e1c839f15dc13f41878022061c2c2821c830f3e14008800d094a061c6de8e1904ea14ec097855319a647dc0c1418781124c240c38588831b04bc2448ac50d9649dc0ad406d88d6100c652914e8023003400885c50a4a432400688550b8901562708054802301b401d800d009e00440138519011a0cac28b401180da07dc00881cf031a117a0e7c12f0a7603747b78a9b0f021ec477481bd036e512c36584ed06960c5c0bb87ea831b003486484b680db00ec006804f039e004403685cb001a434c25b83a5083a3dbc3bf90371d8106260068231083901b600885cb00da003486983a5031a116a036c00d0bd23c443c08ee90f621dfc81b812f0a76434c25b806d23b9004600680110312171429290c90b9506260fc803b009e0624046911f07e607f429d80df81be03640164189a192062206fc171050e1eb406f418984760034116841d031208c60b8853b050e1eb415c8030845b00342a292c300ca02040c441f98022172a0e7c519011a1c720c4c4a508b50046006801121a61712008c585001a004486985188023004412390128177015c03240119f0a434c0084081825a00fe29d8552802312940068545074a116c8cf853b025e1e043d881b701be05bc0bc841d08ba135478782f6801b0044006804f017608c401d82b6801b020400680110312013c05d82310076073c01f85f303c3161406641898022013c05d8231007600fc2c38011009e02ec118800d0102129411a40bb831202ec27084288313062405d84e10b0a0ffa0c4c0bb03c20624040800d002202ec0f081f90a560f4413484ab097a130c76583af1051) (q (ReplayFast.packedGroup 6 0x5e43c08ced00de1ec486d401b82960c1406880790036477c93e401b81a2006c0bb800d013a052c03c801101b2015c031802901c602dc02885210a8e14ec7448e8516562f8c6a291d702e21dec3c080f70f624afc93e81b5095a0fec9ad8de104023a04332818080a30364006809d0286030c01480d9001a01440b88d55171209bc34b92b11ab21e042a887b1127a06f41fd81b1031d01460db892312361eb4243877d124a0b5c16882d9256201445c44143813a2f8c0ae8d4502e2061a05bc14b00220b34027806301c6015c068801b02ee003403c8f4103460cdc19e83eb07e202dc29085470a763a2495f927d095a402c196859a816f00a4006809d0186063a04ec09d023204bc5c4409da86a2f8a031c0570296038c0618177003601e40688011001a018c05b8d450a76027205bc17113e6222408c8be2813b35546a28b89025e1a5c44b85511ab1018e0bb801b070201e40688011001a013c0d183d507f20fac1f880630a8e14ec5f18d45022a226c383889280c713f403184090286077a031c8d111be1af438540578296030c00680d1003604fc0bb809d009e06940a580790022018c014935b032a02dc0d881d700ae2824134896d12f225dc24382d912f5075e48e892105aa246a0d8c24d017106ae0978186832b2bfc2d892be816f25bc0c78487032a260c167897280c7052c07580e3001a034400d813f02ee027402781a500220b3444488a700ae158c03180b706de093c12a874d113a49ac1348a08816f1ca407580e30702228c38388af1efe0fdc3ac80b70799018e02781a5013a1ca402b80a50702227c15281ab141209a444e806311461c1c45787590eaa229416988a880c743d41da83b9076622bc45088ad114a018c3e791a883570a047f9889d139e0dbc0ae811927c906564bf81b11375063e399848712b2251c167892c82ef052c0a2809901a20044166804f06ea4bb40bb900b04fd05de1fa896706860b2a0bac27f03ea3d3a0b5c88d127624d401482cf124d057e914807882bb3a141378be28297006c89280788287143c95f413f8a5e14ec73d4133801a33a46778b7519da09bc2fe401b80f2006c0b08ffc8037129400d405797ea04546aa401b81a20044006801b07f6052c02b813f19dd015e03c80d1001a050c00680d10296015c06e801b07f601e4008804f0265052e00d807901a2004416685570296155c0a684d3290a11a42a5825d099e3e8c0b584930ada37720a5cb6b009e33fc7cd401b80f20344006801b02872d1406fc0af0641006e03c80d10022003400d80df14d629b464d8b75022a475c3bd90d51e0e33b206fc07901a2013c06e814308d2133489e814b1ede007c3bf903721da003406f414b809e01e423484cd227a0344063414381a2330c03c413f99362dd40b8811523ae1e043d890568267028423484cd227a031c7b787810f6206d40b880df951e3c1a063c00d016728e478340a180ae02740da87ad0f561df442b8b8921aa2faa04ec17102f2353202bc12702262e2200dc07901a20044006948509a6053400d80dd00ae10242ab8bf9169a04cc7b7801f1d2a1dfc234854b04ba133c81b816b0d82124c34581270156023c816401b829a52140278a6d1f360dd411c801b013a028464981ab07ea419202bc14d290a01e40688011059a003402780dd0166049c51e80570a96133c37a8bf90a8e18ec4f08a771ad9015e03c804f08ce015a059c14d059a225447e94270052029c077873306ca121c118407981a20044166800d009e171403c83fb0166116c06f853b00ca2544115845d096e031c11e8099027e050c84c40c78b8a019436f826d0a760b342d4808d02ae05dc0ff40b380f2034400882cd001a013c0af8065086205d4059815d232a031c20e81a7045a11748c8875308de3f0a063c4d30132065406340b382ea003406885c50022057c032826d00f20b3477184b7283a037409481d7083a052c47c8283016505d600680d10b8a00440af806504da01e4166804f0b520234096817503ba10740d38171113a27cc0c7829e83bb134c0a38099032a031c4464175801a03442e2801102be019413682cd009e023403c8ee3096e0374a0e8883053e161416686711b92221a0afd29700f20fec00680d10b8a0044166804f0b5202341378175096e057c8ea841d02e204548eb89f3111a1e047a083eb06a60f0c1d987b1111e224444c8893036a0a942fa4175801a034403c83fb002203747b781270f021ec490a81b508a205c411a841c80f3003406885c5002201e4032840104da05d422d853b0262254436f845d03ba257c11584b7046e08f60fc841c846f13648b2837d0dfd08ae098853b01ba03520eec07900ca003406885c502ea116c29d801104da1004166804f0b5202340ab88bb02ef3f446e44175801a03442e2801100f2019420082cd02ea19cc22885470c5e1b6426e84f513d505d60ba801100f20194200800d01a2162c2a282cd009e05dc20e8171022e08b422e854d03ae12dc0ae89210c8e3d04373837f09424f020ebc00d045a117408b817108020b3402780dd012206d43d68793288209041d2417782ea05dc8b3919504a63d3a0bbc17502960034068801100f2019420082cd009e12dc06e812911fa2254014933f014e1ccc077867106ae2534189823d074905d600680d10b8a004403c806504da) (ReplayFast.packedGroup 6 0x368c98f8a6300a636142078ca880af167c2c38d691b3628dc2348da300b24c7c6c2404fa61e2e72014c013000200340148da90b3e013c71d8b9c809f000400680131b5600a46d4859f0b0a35a400893091af209a455a8ab71b36008491987830ef63d947b48daf1b72368c98f9413288a361432b908f195100a600680010026167c027859d1b5600446cd80291ffa01f47fc80d31af2044413194a7253618dc6c286570dbe23c2027c001001a004c6d58b9d005235e431b859d0022366c4f68d85001a0004009859f156a2adc066840709c500a6006800100260ac42cf40278636108a00dc4711d8e00b421d855d048900462528013000200342cf92290021004e2e180d08023003400080110b3e2ad455b8f07001a00040088cc30b3d0046009801108d63fdc2e184a510aa1aac95f4013839e004602782090b86009a000c00100524c3c000802921fa004c0608011003612ac031402980ae000400980110036038400685a908b600a4079818880c7003420e845d00ca08b428c4057894a004e00980630022006c000800d00de059c14e8ff900ad01be009800121fa018c08880110036058403b930f001a12dc20e806501ba05c40488401036a1eb43c9944100dd018e00091430027004c0314057896e116c9a8841c8027004c00080110b020c82009c0110025006e000801b09d2015c031c4290001015e0008c5300370004008801b09b24c0c00685450b163d1a00dc01b0022330c014c00d0b521174562845a8037000400d84a5005209742f392f0805300440068001003600a425b916f00ae018c037c5870749018e032801f058609c43c1877f0f7a40dc12b40578b161514a1886f70a22127c80790cc805316a451e8a391bf2097200dc0111986004e000804f02fa2012008c5c30003034403c8001016a057c000c01b01a200440068001002600a4092805700c63a146aa853b02e20a1c3d6893e80c7004400680d1003600040098029024a015c200816919fa0b3402780410f061e043e387b100c614ec6a2817103fa06d47bb829f01b20bec7784063801a24fc2a98d4480af390c9958d30805300345fa8be317122f3429d81f8802712940098001003601e40688011059a003402781630052049494f80570802018c0378cef1aaa03740b888f7034e23f2037c01101a201e400d8001002600a4092800d253e058c26786d300821e0c7b2939f25e1018e0b1854b099a11a416680a70e9205ac75f829f0a3607bc7c2829a80af335469881bf01ba215c00f80518efe40dc87640298a9613342348fa3018d004e000801b01a2004401484a5002500a600681bf1aaa08b474840138002006c0688011001a004c297806f19da100406e80a08003006c03c80d100220034000802908d2136402880570132018c09289f1013a3a145a281bf0a764ac43c187810fca1ec422290191d3a05bc2a891050a360df47a781f5117102760068063024a136423480410f061e047b287b11dd2027420080b302de06740cb81b90a4214ec7d18b2b231a0872059c4d908d244147d2830b15c90276234800d1c8614ec0c6825d0c3a3b7a031cbf517c62f3429d86df04da04c427681310802205c40c87e50f660eb415d926c80af015c09280631d0a33bc0df853b25623ccc86d40638eb605b427e80410f061e043f287b100c6100404e85470a763a2467480dd11f223f46dc82eb00610276200875b21b64064674816f0dbe4dd408040639c86335429d869701ba056c47f405797ea2f8c5e6822b16e9014603c8029009e01440a3809c80a3004400d800d01a201e40148051024a09742a584d908d24a7c02b8cef168a06fc06e801f0802010c3c087b1036a05bc94e851b0d8e15b445c4057801a006c068801100f200a4028929f024a09742dd80410f063d943f092f080a311a426c854b1f4602ca014c01b01a200440068051005204944f8805700c63a142fe8e9080c7003409f80410f021ec4774901902f249dc73d4057801a0884721402997ea00a45f140518002006c02780510132051c72280c91a020c8c894803080a30344006805117ea33bc74880dd0a5e015a028c01b01a2004400680130a5e33b40378beb16762ce406e812910ae007c200877f0f0240dc3d881b502de127c07f80ab21c615fc04781928027006c0688011001a004c092929f00a2010406e878119aa33b43d89354802701e4068800d1472037a000c01b01a2004400680d90026138429d800100c602dc5fa81bf283204942d292b0816f026429d84e101b202dc09289f1030e05bc0618fae816f14ec5e6813101a9018e00d80d100220034031802917e9018e29d84e100360344008800d024a4ac42fe878100de1ec420089f1037900a65e6895117d5000629d84e1003601e40688011059a013c0538749038205b400080630052063a031c897112a1544575400189c20034099800100de08ac748401381b2006c03c80d100220b34006804f00c6026407180eb016e2cac5f18b2f02ba390c4f8840100821e043d881bd036a04fc0b78013220a0dec1a381f1042e2a9c11140b7828e29d404ed18905f9018e00d807901a20044166800d009e029c3a4806316560574721816d0eb610040b58895053e00a40c785850afe10d445c8ef90a422772031cf8500f2034406f405780360344008812500a3003494f81870082)))) (q (q (ReplayFast.packedGroup 6 0x4b22053d14105160ca490d409da066080c345400983de09e4921936f1f0a0022040c4290199013e33880d6807f10ac0428f8502b2156c64b873b01da1bd40f28a771df213448cc8768802b005415a8054802b015401f83590a7e0d7c1c4835501020e2c00f809d014e0de429d80dd03c6109405d8351002a1f341b64015803e14ec06e81e3084a04d41428275069a079c02784210efe1b4c81b80ad0622005205dc0810851029e01f808107160d5402a835f0712029c1a8808501763b1c1b640bb826a50bc7688370814f015404e803f06be0d54040838b06b214fc0538e1113861092053c539208e0d3204ec03f01020e24032835507160d7c21483510b7a1b7c13b839e810300fc02a80a7013a02ec01f835f06aa029c060835101020de2060c09d007e029c1aa809706be0de40978d650f023ba41ac853f1e8e20941b9409d807e0d7c1aa80a706f204bc29d80550712109406080c306a203241b8809d236e0db204ec021013903261a8835f0b0a0db401082752441030e01f805506b214fc08640c1807e029c212835f098e0de429d835500ca03040f68350818300fc02a80a706be0d541bc853b012e35943c08ee925764b4c36983b70699029e85b8054813b09d414c804280ab00fc1af8389066a015404e802506f214ec06080c3071600941bc83351db2029a060c03f00aa02741c5835f004a0de421280911e6e032204ec33506be0e2401283790a76030421284e906a20c1404e806481830d7c01283790a760cd41c484c701820d4418394a51f0e3ee2060c02506f20cd406080650b0e16041b6837104ca089c1c4862b08020d7c29d82e30f8a1ec49ac80c989560dca061c351013a036a053c065014e02de119836c814f14ec072409da4ee3e1ca5240978b0e0db202ac03f004a201201fc073007d013606e801f0a76078a01fc025007e22dc217851708b6141c026848305f2015428285bd0c4a09bc42240558852013628b85070b66116c281804d1e9e027428280550192019202ac26f0b9a160a026c517085e141c22d8413013a14142de862501a100fe012803f014e0134224852500aa117c04b80cf01223cdc255844a812f11241ca80778a76037400f81e307e604ac1554055814e149428c803f00aa0fcc8268561060a41342258145089214ec2de850d1f0a0e5401a812f258221b41ec916d04ea008487d4055860a112429d8395098e046428684531c060f62026c025007e013402a81491f550156012804d007e029c04b80b700aa030c2d48077096d030e01280a7012e00fc05b804d00aa18942de853b06ea030c0958077071e12341d382690046034c41284e709d613040cd810f011e4a1c80b879881a709a431285bd0d0d01de29d807723b9030e02a86250b7a11fc097826f1ece010202ac0550a5101de260806a809b00fc026803f014e025c05b853b00ee16a425b8e11083901de0538097007e02dc06186250b7a059403b853b1f0a034c06e80d50aca007c1378f2f23ba2a6c0c38f830f021784188816f0da61ec489f81bd07f64e1206ac53b098e02449a091dd1e6e203c409838f09d63ae481b8477218a3b040b7920505820e9c257831b1e61034e31285bd08fe109c068c26f1ece475a061c53b0a52107c70885a6816f167c29584750b7a18940268571079e04d44224077825601da02ac0550b4d025e053803f1f0a025c06185c50c0e16a42a280c7016e1072064c1f103a5031e097826f00821e04774853b2681030e01f8097014e030c0a2837523724bb41f092048187181c12f80c3018e114c2c2838f07be09bc17a40c784be14ec063841903b609a435d40c7898e031c1d3826f23d9031e063838f04d218942de8f8508e6481421e80e909521fe49d784eb058212bc8c68671072212d411380c90f4224c2064c0bd0039031e134811e8187181c29d85b90b4e107c22985370042099c9104097814e3e1401f859f0a56150c04b8657016f074c0f88f4e812f181c2b8854308a60f4401083cf02461aec021403f807e025c45b8394812f029c01f8065012e02dc29d88b70b4e16a423f94a51f0e512a05bc5710b3e14ac05b8475105e04dc77484e5107a131c25e917b0cad025e053803f00ca025c29d88b70262169c2d48003294a16f4312882f1f121f8c77484eb00b241b41b494550ac9025e7da8570807f01942e680a700ca025c224803f0a49025e092806500821e0c7b28097016f167ca52852a8167117c00f853b1ede298c8ee877f0896131c81b827d07e5029e04e8428814307ac7a7409784d601043c087b10a764bd40b790d10542025a04ecf85269611cc2c08ee71d86135ca3d408b8b9e096c7d9829f06ee0dd484b407984f60aca03bc119084d01be0978e2e80db100436f810a80c71504036405988021b7c1d64019811648a2000c05900320bc400040598032000414980248033170c00c40578c3a18ec06b40538e521182014c6510049006600080191fce000401280290ca20002027c13528da079a014c0011b8a009200cc0190002009493d8f8520060bbc95f401ba0de019200cc0010ca2021400d4013803e024407d8f5f003100466b28eeb1eb5003636b853907d100060068013000200a42cf804f0002004400680131b3600a455a8ab70b3e161c2c0857b1ad236a402b8d79079e089c9528eb30ef6172400787870416) (q (ReplayFast.packedGroup 6 0xca414585c91dae17c4022865905e50046000800b06be4d142c2800100160d7c9558065001200941bc838b01ba0cd4200837103160e242e1835104da18dc95581cb050624243a489ac80170004004802506f2002c1b6801100ca4cbc212801b060a0e2a00dc53b01ba008c0f140118002138400a85c306a2002419a802506f20044036837080230004004802506f2138400a85c306a20cd4134853b006e0e2c29f8359051e4154811844d00ae04f2005c00109c200542e785c306a2002401283790a760cd4831836900220194005813b00ad004600081ef09c2005429f8359004e11648c9801c801709b409880590fca1f8c40b882f0cf10026000800906a2170c0be80148013002c0088001056a0d5400d836d0a7e09dc03281ef00120074863800100360db40f7823b019600c2008c00100360db400882b506aa002c1c58029108a43241c4861f0b0a0dc2008c0010b7a0042005c00100360db411d82b5001606bc13c82e522a100a600082b506aa002c29f8359024e0454096812f07161094032835f09a60a340e6401b80020ad41aa802104ea002c00d835f094a0e2c06e812727f61dfc0a8903700ca43b40558425011e08e200dc001056a0d540108275001604bc02187811dd2006c032924106e600a41c48fcb0c120d32014c00109c217cc00a401b8002138400a8001056a0d5413a8021001604bc02187811dd21dec75c83030036109434a834c8037000418180791f9610942f0836901f20dca005c00106f2002c865836c802343241c4400b80020de4005800100220d442e18292802300041a6853f06b200441af801b00fe0d5413a80290716079c3c18f6527c201ec1c440298002021429f835901ce502c09c855e80370194000835f00360dc401480148037000413986d70c6617944198fd91aca01f2008c001069a0214786835504ea004403284a50db20e2c0bf87831da23d947288370802300040fb80850a7e0d6405185d511a9002e0008379010a14fc00580bb06a2004439d922f035a00fa008c0650002002c786835500220e2c042817f0efe40dc00d8425028248c464b401b82fe1dfc81b802301220472005c001002201541a8800b00ca09cc00d807d812a0d5200dc00106be0e2c00a94451f960dca005c00100220e2c02a835100fe0d5413a800100fe0d541af8085002a1944a22800b06e50046000842b010a14fc061835f00fa14842aa801506e6170c32a8351003600042618011291e0d5203ec0010a7e030c1af80e708560214a0581e900ca04440a78355004209c400a8fcb00fa0dca061c55b02a502ee1df8054816b006422d4005800200542e18005040a0d7a002c001024200542e185e104be139c40788191d723f64002820506a9001696c80050042106484a83da8113000400a407da49a010a02ac0010b860052015c00100d23dd400a4019800200640158c490a2e2b545e5402b800201cc1af808900f9006600082cd0be602ec312802b00aa02d400c9029019a006405a80c9206207bc7eb8fdb057a01d423694931f0a160c0619007030a3dac3e88aec81933f6c8188f8526960962061d03103de3f5c7ed82bd205201d423694931f0a0eac82c875a816b00642c2800106be00648148b5d18e201f40438c2905ea309408a8127182e0754600407d80020d7c2f9834e8033000416685f300aa17cc312801900fa02d4236807525dd02d60008c3b132a2d7203ec001059a02d41af8b4900020d7c7fe811118ae01f4017802d044a03642da848f0a420744614840105c64df40de40b580d23e1405a846d1fb63fe48b08b492926093ca2381c7005e199479e83bd15de44841c140b58002015200cc019000202d46384019800218942de85f301920a8406780c300320d7a061c5bd0c4a033c03480c2819f03447ed83c71ec2141a064c6250b7a033c06880d30192089c46785de81a70f1c7c8850681a3000461d8f6116b9033e00080cf00fa01a41af40cf859a216a061c001059a17cc02a82cd1fb60af476740bb800202ec16685f300aa03069a58bca817700042f9835f149a293c63985c90416330a05ac50116462f2a015c02b04c6030c06080c304c6487c05d80b4819b28ac51694468177098c061826b04ce02ec06483c6817717cc28985c9165202ec032846d206240bc22b40bb80020fec16680550636116493181ef003a3c9c59485c91f0a11b403a90310176115c72982951662127426f850b0d3214d2061c00104c60b342f9835f1ff22d74135826f18ae0714639402b8002098c015835f1ff22d74137826718e6161c61d402b84c600ac060c09f1ff240c47ed8a0b1f0a0304092826f164e0962060c263013e3fe45058f851fb640c45f08a2d04da09645e2409f84c61414137921f0a0d00ae13180c104d6099c01585030b6601941e384590636144c0f792a3003a027c2be402b8182099c131846d00ea40c406180c90056526c2e481ef16520b9422b801d020a4b32064cabf1795030e7ed82a108da01d4a499031213e03041338263059a089410c82e10b920c343e184570f3e030c996824b226a02ec1b185151bc6237c29a87050a16376a061c46d0b92115c2608fdb043240c40b7823f03de2ca47d08e5306d2041404780fd15090306131921f016b28b45e58506808b04a4189894d008a267200cc0b5003102ee32f85c90512) (ReplayFast.packedGroup 6 0x140a280991e9e37b418e802125120c540f9886280433d3c033825525d9005e00180170011000e0108009000600ac01a8585094a026e08381fa806b161c015c00900e60f6401583a7025a0e8c1d084a51e760eec01a83da805700240d7874a80070024010800301360f1c056802b074d02b6004807307b209ac2fe83db03864cac20c409b80060e040d7805f801207bc00e809b017a3d3c7c280551f56022423c8fad251241d4162910d10ba08543678d24800700240018f750111000e010805f001201cc03480ad0b0e000c2928277072902b60048069015a11fc0048073072a141c02a822b0b4d02b61c081af001201a40b68073015a02cc28b40ad801201a4073802100be010c3c08ee9015a0024034858500aa002403981af1f5a02d4304804e815b002403480e700861e0c3e38401070206bc0b6802100be031400480ad1275010e02192b1003e120a062c009011210d416481ef032241ac88640ad88ee01cc056803105d2038c7f740ad88ee08941ad82db01da10b202fc3c70776002403983d90112170c11585368043008405681af00be158404485c3001201cc0fb83811fba039c072829f02da048449e40ad80be06bc00480890b863e1403981f70702128c7ee829f25120b1482e809d06fa001202fc00901123f7404481af015a15a4389800901d2017c3ae87ee80bf170c0fb800900e60e0414f80e5035e017c0e18169072e0314890803081d31c4c3b187ee815b022400482c9035e01cc1c080ad085a3fbc2fb40ad835e002404485c300e607dc1c080e90e021bfc38687cb086a1cbc7ee85d901ca0a7c0b48385127602b41c340e9835e00242e1807300be070c7ee8381035e17640fb80e5053e05a41cb893b127a02b606281b311f1017e004807303ee0e04194805f02da039414f839680bf00248bd80e8804306bc00480730042407c7d5806909f201240e48251070207dc1948009035e0e0c056824f00bd02b6081825300390086252800900e60394010839508be03dc3cb878127f500860fb800900e60e04077829f0b925174072802102520c4c01180dd015a1e5c81b87810f5e010c40f84ea8043002403980e508fe12ec096802100861e043d880f281df0e040fb8329001201cc07280f1025a008407a80ef05be1e0c3bf8f650f8e1ef481b80f70352412c765854908f61fc425b40f7801201cc07b845e81eb04b41c081f7065251742e480f508be112c189852f126e13dc4cf40f5804204b4021877f0f0240dc3d880f501ef037465e40f5897603ce4f3842708e63ffa077c381035e14a4077852481e303941c081af08fe0e54077c313079210043a4899c81db0a8407140e98012059c7d540e7825a04c428340e58702297c132839481c70684033400180023092070c00114a1036e0008a5281ab00045a940d38002313a068c001185d033e0008a46819b00045ae40cb80022d42064c0011869030e0008c328177000461140b780022d92055c00116cd029e0008a128147000460d409780022d8a04ac00118f9024e0008c30811b000463a408580020de203fc001189501f60008c2a80f7000463d40798002320a036c001185901ae0008c4080b30004610405780022962028c001148901360008354808b0004508403f8002295a01bc001148500d6135852f108500a604480279fba002200bd35700c9005622f804d07e5004e3898052801f170c282919f0f061ef43e38f650ef6099c01a863704023d840d4822704521794007801703d611342e08065000e41a418c8fb300260dd4209401185f204ac23f400b801615c404984748017002c2b2811308fd002e0498115084d00260008009004a0cd41bc800b06aa00441af80150a76170c1a8826f25621e04774802726821092013c00106f20d7c29d80150b86009c1aa812f011a00a41b9856114c6225c0a2838a805300041aa833506a213649ff806b0715009e000835f06aa0de419a835104de4ac43c08ee90f621e0c3f2812f00ca055c936805920da015c0b7836902021092008c00100120094005808d06aa0de419a801100ca1004135812d004e10940148001006e170c004802506f2002c1aa801100ca04b419a826b0716007c06e80430efe40dc65e80b6806f00040138425001200941bc800b06aa0044032812d066a09ac200808d06a201043c187811eca1ec4014838b01ba4cdc0da92150a5e05bc1a683730fce3b2c1c44029828e077444a402780120094005801101e21294000837906aa01940968335080202341c5816301ba22043a4889480230004004802500160d541bc8011084a0454252838b003e009c06e8050804f0004004800b06aa0cd49198399012e0d42008c00100120094005808d06aa4754000814d06f20cd41c580dd024e2204a1380ef283a0d5c1b0889511161024167834d111e1bd49c2400b8002002c1af929700020024012800b06be0044013842506f20cd4252800106da0e2c06e80f4804f00040138373001200941bc817300160d7c252838b0226122c16340278002002c1af85f90002002c1af84a50002002401283790022045c1b68335071603740118313012202a43cc87bd0fca009c68d8370804f0004008836d07160c4c004833504ca00941bc840107621b4c1d4836900160d7c29f8359004e0d449f6834d0aee127c8d081d8804f09942008381014e))) (q (ReplayFast.packedGroup 6 0x127c8b885670e5200e40198585216216d43aa83d10da200bc01883770012003c06c803c8037006c003800b003a160427e85c30069007654684bc800305340004015803a4072006c00d0041001600284748023004400a86568053000c2954021800e00dc00dc0070005003e0018570801b0f3c2b840058016000c0078571000a0f8c25280891f0a150c217800d07a21294203805e801b170c295801b044e00ac0b784b30402028432b4005894a02242e1852b0ae210bc00d83cf0b0a0f4495287830f023d94774800d088200143268020801f12940144001801e0002009d1d3000100160028012807300140274037800a0b9a01ad47b000100ce00280d6805741d4000402789e60002012cf75000100863f78000803b11e4000401b800a112200cc0750001005e0388000802b066c000400980d20002003c0c10001001603980018002170c002858100010016004927d003243ca000c01d094a0004004801703060072000c0090002001c0418290800300240f08005003a0024000900301a1000600284e1003a000436b8539003602ec1e78f69105e3ba401084ec8003002400e80050002400c06140018012007400284e1003600dc05d8051079e009400a904101260bd462e800100de4b0402c4025803601f4291807d09860f3c00e84e123da0086000817500dd006e00e900300110016019812f035e0074004801b1f0a034c06780c9004e467c3c08ee90946334c01a8004803700cc0d7801d0072006c01581bf19a605d4012401b803a128c29d812f001209bc9588cd30f0613047b28d2f0042006c01f80571af500ce29d801d001200cc2c284a3007200ec13792b119a61e0c22684c11eca34bc0108bcf00f100ee07080db1f9a06fa01cc01d094614ec097800904d6154c2fe8cd301c2036c03d8035898235ea019c12f01a6033c7c2801d09463f34109402b81a6099c035402784de09d4064401d801200748924025898e028a010c26f1d950076004801d02120024661801d801211a42a584cd1f463e14783401b808247b43c184c31eca01ec04a8ecb00fd006610d80090032021c01740198436087c8759234802f00640464015802202140618db900d900467f3800b804a01cc0044007802a00440268007262e119c21e800b008a029c00b85850bfe0bc40408509045e19bc10e848709ae1c3c87987a10a3a0cf49748030802f01342338015016e004404b800b019a001c2c285ff05e20204244855101aa087405580cb0232084200ac0110016011402692bf03060bba008c587000d002e270800b03320132005c1bb016d001e022804d000e002c271842909c6119c84085c301bd002e0268467087a01142c780ae800f002c003804d09c6004405b9107009a119c51b8011016e166495f84992649004602684670be60f72005c04d08ce10f42c78045014e02c46614007809a4afc2568467008a029c72084e2800b02ec8b5807e800700240028003000e002c1e28009001600442e18015090614a413785fd10c212ea00ac1af05f2002c00885c30012005c3c087b101ba00540b7819b024206da00ad0750011002e00880150b86002c2418427018e14a2005c1af0076002c00485c301ba007c00b877f206e43b420f841304de14ec9bf81aa802f002402191bb013d005600485c3020d004600485c300e6004400a81070a2d0046004807308be170c292850d1f0a11e484880770a2d003ea3f84d306ea3e6c81988f500ba3ffa003c005000e00242c081fa800f02240048f85093e11cc0aa809a800700240018065000e02248cb8007011200242d5820e800f00140048073035e170c00b802708fe0e3c1ca85a7074e037400387f10a0e004400d80630aca153c4308052800f0e9c2e180090722041c2e185a7001201cc1ca8637035e11fc13480dd0a0e004429d93050f5a45dc83a40058012000c032802126ae00240018065001e00842e18607074e1294283853b0b4e01cc1ca801d20ea05bc002904d000e1594106854e800b06bc0018065001e00840048607071e12947c28005005646e2003c00920ea05bc16285c3094a000c03286070b4e3e14251838f2036141c0398395014a41348008b430aca097c30e83912682089c40b880f10323d943e387bd1d721ecc2f282e3000e2ba40db83d70be900ae00482c50b8601cc0d78005089e022a00ec021001201cc2e18607072a169c1349357074d003e0048f85000601940078263094a128c04482c520ba0ddc944809c801f00742528089094612940048f850a76048401985b30e26406c0078b7121c5003e004807308f20b1430b864d001d007600e8021894a022200ec009000601942528021209a00ac9ab801c805716cc2df84c72425007601081af0012128c25284791f0a01cc00180652036007443184d70e32018401580eb1ee200c42db803500b6186c30b9205040e00e201ac3330a3e147471b82070ad100ae00482c500123e1416487431d5100760048f85004211e483a801d033e165c21e401d800601940048f850b8606bc2528021209a1a040fa801d017e41d40b7808f0172128c80d80731ee20b14886809d07720ecc01590010c3a003c4cd92130832107c2268f60801f145c1e3800f0a0100ae00480730ad200e4354811b06ce0f4c27d8531081608942594021835e0024252847900763e140018065002e) (q (ReplayFast.packedGroup 3 0x240094001800e002c00c800102de000c004842f000a00440068839001d004e00a8021001e004c13780288033001c000802b0111004e00580170025002e003800a802b000402a40138002000c25e800f000a5114217400b800200940444001800e002c00a800100324722000c0030002150c7c28585004e05ec01a40018036000c002801d001e007c2a18f850052003401083d124661e0c7b2817b093e054425e8ecb00ca167c00080130cad0076004804b0092011c7f2826305060444193800300ca0f4400286570626008c048802d01b202a43cc87bd263200ba00ac0070036000c00285431f0a05ec27784f5002a) (ReplayFast.packedGroup 0 0x16005c00580070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37133 : (runProg 6 (evenMask 217) (s37133,get4 s37133 0) p37133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h68 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have good : Claims4 f s37133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z909 u50 50),Z5850,(R Z909 u50 50),(R Z909 u50 50)⟩,⟨Z1620,Z7047,Z1620,Z1620⟩,⟨Z2830,Z7640,Z2830,Z2830⟩⟩,⟨⟨Z394,(R Z4733 u8 8),Z394,Z394⟩,⟨(R u85 Z1126 85),Z6269,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2045,Z7167,Z2045,Z2045⟩,⟨(R u121 Z2939 121),Z7838,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z650,Z4917,Z650,Z650⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6532,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2403,Z7304,Z2403,Z2403⟩,(R Z3210 u122 122)⟩,⟨⟨Z747,Z5231,Z747,Z747⟩,⟨Z1500,Z6926,Z1500,Z1500⟩,⟨(R u114 (R u98 Z2579 98) 114),Z7439,(R u114 (R u98 Z2579 98) 114),(R u114 (R u98 Z2579 98) 114)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z6056,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,Z7068,Z1647,Z1647⟩,⟨Z2861,Z7680,Z2861,Z2861⟩⟩,⟨⟨(R u65 Z450 65),(R Z4771 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,Z6320,Z1148,Z1148⟩,⟨(R u106 Z2150 106),Z7191,(R u106 Z2150 106),(R u106 Z2150 106)⟩,Z3052⟩,⟨⟨Z679,Z5062,Z679,Z679⟩,⟨Z1350,Z6628,Z1350,Z1350⟩,⟨Z2435,Z7340,Z2435,Z2435⟩,Z3259⟩,⟨⟨Z770,Z5439,Z770,Z770⟩,⟨Z1517,Z6947,Z1517,Z1517⟩,⟨(R u36 Z2655 36),Z7480,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3835,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u68 Z1031 68),Z6102,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z7092,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨Z2877,Z7720,Z2877,Z2877⟩⟩,⟨⟨Z497,(R Z4811 u8 8),Z497,Z497⟩,⟨(R u85 Z1188 85),Z6381,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2276,Z7232,Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨Z701,Z5099,Z701,Z701⟩,⟨(R u91 Z1389 91),Z6693,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,Z7384,Z2451,Z2451⟩,Z3277⟩,⟨⟨Z805,Z5587,Z805,Z805⟩,⟨Z1540,Z6981,Z1540,Z1540⟩,⟨(R u37 Z2708 37),Z7514,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3886,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6188,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z7127,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z7807,Z2900,Z2900⟩⟩,⟨⟨Z592,(R Z4879 u8 8),Z592,Z592⟩,⟨(R Z1226 u8 8),Z6490,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2329,Z7270,Z2329,Z2329⟩,Z3180⟩,⟨⟨Z717,Z5169,Z717,Z717⟩,⟨(R u91 Z1428 91),Z6897,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2483 u108 108),Z7405,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3307⟩,⟨⟨Z825,Z5734,Z825,Z825⟩,⟨(R u27 Z1565 27),Z7024,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z7555,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z916 114),Z5870,(R u114 Z916 114),(R u114 Z916 114)⟩,⟨Z1626,Z7051,Z1626,Z1626⟩,⟨Z2839,Z7662,Z2839,Z2839⟩⟩,⟨⟨(R u68 Z398 68),(R Z4751 u8 8),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u85 Z1130 85),Z6282,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2058 u100 100) u102 102),Z7171,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u121 Z2944 121),Z7842,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4962,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6608,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2409,Z7312,Z2409,Z2409⟩,Z3234⟩,⟨⟨Z754,Z5295,Z754,Z754⟩,⟨Z1504,Z6930,Z1504,Z1504⟩,⟨(R (R u114 Z2589 114) u122 122),Z7462,(R (R u114 Z2589 114) u122 122),(R (R u114 Z2589 114) u122 122)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3810,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1007,Z6072,Z1007,Z1007⟩,⟨Z1651,Z7076,Z1651,Z1651⟩,⟨Z2865,Z7684,Z2865,Z2865⟩⟩,⟨⟨Z480,(R Z4780 u8 8),Z480,Z480⟩,⟨Z1167,Z6329,Z1167,Z1167⟩,⟨Z2170,Z7200,Z2170,Z2170⟩,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z683,Z5074,Z683,Z683⟩,⟨(R Z1358 u122 122),Z6665,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2439,Z7347,Z2439,Z2439⟩,Z3264⟩,⟨⟨Z774,Z5450,Z774,Z774⟩,⟨Z1521,Z6954,Z1521,Z1521⟩,⟨(R u36 Z2667 36),Z7484,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3465⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3860,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R u68 Z1035 68),Z6138,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1880 37),Z7112,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2888,Z7724,Z2888,Z2888⟩⟩,⟨⟨(R Z506 u66 66),(R Z4826 u8 8),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1194,Z6396,Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z7236,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z705,Z5111,Z705,Z705⟩,⟨Z1394,Z6709,Z1394,Z1394⟩,⟨Z2455,Z7388,Z2455,Z2455⟩,Z3282⟩,⟨⟨Z811,Z5606,Z811,Z811⟩,⟨Z1547,Z6988,Z1547,Z1547⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7519,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4107,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1108,Z6225,Z1108,Z1108⟩,⟨(R u101 Z1986 101),Z7149,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2904,Z7811,Z2904,Z2904⟩⟩,⟨⟨Z603,(R Z4888 u8 8),Z603,Z603⟩,⟨Z1235,Z6503,Z1235,Z1235⟩,⟨(R Z2353 u38 38),Z7281,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3188⟩,⟨⟨Z721,Z5187,Z721,Z721⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,⟨(R Z2487 u108 108),Z7409,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3313⟩,⟨⟨Z829,Z5747,Z829,Z829⟩,⟨(R u91 Z1584 91),Z7028,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u114 Z2790 114),Z7559,(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3743,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z930 u66 66),Z6030,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1634,Z7056,Z1634,Z1634⟩,⟨Z2850,Z7666,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z411 1),(R Z4755 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1135,Z6288,Z1135,Z1135⟩,⟨(R Z2086 u42 42),Z7176,(R Z2086 u42 42),(R Z2086 u42 42)⟩,⟨(R u57 Z2953 57),Z7846,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z5033,Z671,Z671⟩,⟨Z1307,Z6617,Z1307,Z1307⟩,⟨Z2416,Z7317,Z2416,Z2416⟩,Z3241⟩,⟨⟨Z759,Z5323,Z759,Z759⟩,⟨Z1508,Z6935,Z1508,Z1508⟩,⟨Z2627,Z7466,Z2627,Z2627⟩,Z3412⟩⟩,⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100),Z3816,(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100)⟩,⟨(R u68 Z1018 68),Z6084,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1656,Z7080,Z1656,Z1656⟩,⟨Z2869,Z7706,Z2869,Z2869⟩⟩,⟨⟨(R Z484 u42 42),(R Z4785 u8 8),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1177 85),Z6340,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2219 u108 108),Z7209,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z687,Z5084,Z687,Z687⟩,⟨(R u91 Z1380 91),Z6672,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2443,Z7351,Z2443,Z2443⟩,Z3268⟩,⟨⟨Z780,Z5484,Z780,Z780⟩,⟨Z1526,Z6958,Z1526,Z1526⟩,⟨(R u114 Z2677 114),Z7501,(R u114 Z2677 114),(R u114 Z2677 114)⟩,Z3472⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1072 85),Z6158,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1895 101),Z7116,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2892,Z7729,Z2892,Z2892⟩⟩,⟨⟨(R u91 Z550 91),(R Z4838 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1208,Z6463,Z1208,Z1208⟩,⟨(R u101 Z2310 101),Z7243,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155⟩,⟨⟨Z709,Z5127,Z709,Z709⟩,⟨(R u27 Z1399 27),Z6885,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2469,Z7393,Z2469,Z2469⟩,Z3290⟩,⟨⟨Z816,Z5647,Z816,Z816⟩,⟨Z1551,Z7010,Z1551,Z1551⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7541,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z384 68),Z4239,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1112,Z6233,Z1112,Z1112⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7159,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2908,Z7815,Z2908,Z2908⟩⟩,⟨⟨Z618,(R Z4901 u8 8),Z618,Z618⟩,⟨Z1246,Z6514,Z1246,Z1246⟩,⟨(R u106 Z2361 106),Z7291,(R u106 Z2361 106),(R u106 Z2361 106)⟩,Z3198⟩,⟨⟨Z726,Z5197,Z726,Z726⟩,⟨Z1476,Z6911,Z1476,Z1476⟩,⟨(R u121 Z2525 121),Z7428,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5751,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1591 91),Z7032,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2803 u102 102),Z7563,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),Z6042,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z7063,Z1642,Z1642⟩,⟨Z2857,Z7676,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1139,Z6304,Z1139,Z1139⟩,⟨(R u121 Z2102 121),Z7185,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7850,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z675,Z5052,Z675,Z675⟩,⟨Z1330,Z6622,Z1330,Z1330⟩,⟨Z2429,Z7335,Z2429,Z2429⟩,Z3251⟩,⟨⟨Z764,Z5413,Z764,Z764⟩,⟨Z1513,Z6942,Z1513,Z1513⟩,⟨(R u99 Z2639 99),Z7476,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3418⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,Z6094,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7087,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2873,Z7710,Z2873,Z2873⟩⟩,⟨⟨(R u106 Z489 106),(R Z4800 u8 8),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1183,Z6356,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7213,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 Z3116 57)⟩,⟨⟨Z691,Z5090,Z691,Z691⟩,⟨(R u91 Z1384 91),Z6682,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2447 44),Z7373,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3272⟩,⟨⟨(R Z801 u8 8),Z5517,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1535,Z6977,Z1535,Z1535⟩,⟨(R Z2698 u100 100),Z7508,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3491⟩⟩,⟨⟨⟨Z326,Z3879,Z326,Z326⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6164,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1958,Z7123,Z1958,Z1958⟩,⟨Z2896,Z7803,Z2896,Z2896⟩⟩,⟨⟨Z565,(R Z4855 u8 8),Z565,Z565⟩,⟨Z1219,Z6484,Z1219,Z1219⟩,⟨(R u101 Z2317 101),Z7266,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3173⟩,⟨⟨Z713,Z5141,Z713,Z713⟩,⟨(R u91 Z1424 91),Z6890,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2476,Z7397,Z2476,Z2476⟩,Z3300⟩,⟨⟨Z821,Z5691,Z821,Z821⟩,⟨(R u27 Z1558 27),Z7014,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2762,Z7545,Z2762,Z2762⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z390 68),Z4657,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u85 Z1122 85),Z6248,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z2000 101),Z7163,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7834,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,Z4906,Z642,Z642⟩,⟨Z1251,Z6525,Z1251,Z1251⟩,⟨(R u106 Z2374 106),Z7296,(R u106 Z2374 106),(R u106 Z2374 106)⟩,(R Z3205 u122 122)⟩,⟨⟨Z733,Z5215,Z733,Z733⟩,⟨Z1483,Z6918,Z1483,Z1483⟩,⟨(R u114 Z2571 114),Z7432,(R u114 Z2571 114),(R u114 Z2571 114)⟩,Z3341⟩,⟨⟨Z904,Z5832,Z904,Z904⟩,⟨(R u91 Z1598 91),Z7036,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2815,Z7635,Z2815,Z2815⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,Z5851,Z910,Z910⟩,⟨Z1621,Z7048,Z1621,Z1621⟩,⟨Z2831,Z7641,Z2831,Z2831⟩⟩,⟨⟨Z395,(R Z4736 u8 8),Z395,Z395⟩,⟨(R u85 Z1127 85),Z6270,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2046,Z7168,Z2046,Z2046⟩,⟨(R u121 Z2940 121),Z7839,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,Z4930,Z656,Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6605,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2404,Z7305,Z2404,Z2404⟩,Z3211⟩,⟨⟨Z751,Z5261,Z751,Z751⟩,⟨Z1501,Z6927,Z1501,Z1501⟩,⟨(R u114 Z2580 114),Z7441,(R u114 Z2580 114),(R u114 Z2580 114)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u67 67),Z6058,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1648,Z7070,Z1648,Z1648⟩,⟨Z2862,Z7681,Z2862,Z2862⟩⟩,⟨⟨Z455,(R Z4772 u8 8),Z455,Z455⟩,⟨Z1154,Z6325,Z1154,Z1154⟩,⟨(R u106 (R u98 Z2152 98) 106),Z7194,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,(R u44 Z3069 44)⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨(R Z1355 u122 122),Z6660,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u44 Z2436 44),Z7341,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨Z771,Z5440,Z771,Z771⟩,⟨Z1518,Z6948,Z1518,Z1518⟩,⟨(R u36 Z2657 36),Z7481,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3446⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3841,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u68 Z1032 68),Z6110,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7093,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2878,Z7721,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z498 106),(R Z4812 u8 8),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u85 Z1189 85),Z6386,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2278 37),Z7233,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z702,Z5100,Z702,Z702⟩,⟨(R u91 Z1390 91),Z6701,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2452 44),Z7385,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3278⟩,⟨⟨Z808,Z5591,Z808,Z808⟩,⟨Z1541,Z6984,Z1541,Z1541⟩,⟨(R u101 Z2729 101),Z7516,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3888,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1095,Z6192,Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z7146,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2901,Z7808,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z593 68),(R Z4885 u8 8),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1227 u8 8),Z6492,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2339,Z7271,Z2339,Z2339⟩,Z3181⟩,⟨⟨Z718,Z5174,Z718,Z718⟩,⟨(R u91 Z1429 91),Z6898,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2484 u108 108),Z7406,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3310⟩,⟨⟨Z826,Z5735,Z826,Z826⟩,⟨(R u27 Z1566 27),Z7025,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7556,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u114 Z918 114),Z5871,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨Z1628,Z7052,Z1628,Z1628⟩,⟨Z2840,Z7663,Z2840,Z2840⟩⟩,⟨⟨Z399,(R Z4752 u8 8),Z399,Z399⟩,⟨(R u85 Z1131 85),Z6284,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2059 u100 100) u102 102),Z7172,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7843,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4975,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6610,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2412,Z7314,Z2412,Z2412⟩,Z3237⟩,⟨⟨Z755,Z5296,Z755,Z755⟩,⟨Z1505,Z6931,Z1505,Z1505⟩,⟨Z2594,Z7463,Z2594,Z2594⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3811,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R Z1013 u4 4),Z6078,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1652,Z7077,Z1652,Z1652⟩,⟨Z2866,Z7685,Z2866,Z2866⟩⟩,⟨⟨(R Z481 u42 42),(R Z4781 u8 8),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1168,Z6334,Z1168,Z1168⟩,⟨(R u44 Z2171 44),Z7203,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R Z3100 u122 122)⟩,⟨⟨Z684,Z5077,Z684,Z684⟩,⟨(R u27 Z1377 27),Z6666,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2440 44),Z7348,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨Z775,Z5457,Z775,Z775⟩,⟨Z1523,Z6955,Z1523,Z1523⟩,⟨(R Z2669 u50 50),Z7486,(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3861,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1037,Z6140,Z1037,Z1037⟩,⟨(R u37 Z1882 37),Z7113,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2889,Z7725,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z541 91),(R Z4827 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z6450,Z1199,Z1199⟩,⟨(R u37 Z2296 37),Z7237,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z706,Z5115,Z706,Z706⟩,⟨(R u27 Z1395 27),Z6710,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2463,Z7389,Z2463,Z2463⟩,Z3283⟩,⟨⟨Z812,Z5628,Z812,Z812⟩,⟨Z1548,Z6989,Z1548,Z1548⟩,⟨(R u101 Z2738 101),Z7520,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3563⟩⟩,⟨⟨⟨Z381,Z4131,Z381,Z381⟩,⟨Z1109,Z6226,Z1109,Z1109⟩,⟨(R u101 Z1987 101),Z7150,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2905,Z7812,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z605 68),(R Z4898 u8 8),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1238,Z6504,Z1238,Z1238⟩,⟨(R (R Z2354 u38 38) u42 42),Z7284,(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,Z3192⟩,⟨⟨Z722,Z5188,Z722,Z722⟩,⟨(R Z1469 u21 21),Z6902,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 (R u114 Z2516 114) 121),Z7410,(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,Z3314⟩,⟨⟨Z830,Z5748,Z830,Z830⟩,⟨(R u91 Z1585 91),Z7029,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 Z2792 114),Z7560,(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z6032,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,Z7057,Z1635,Z1635⟩,⟨Z2853,Z7673,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z417 1),(R Z4756 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1136,Z6292,Z1136,Z1136⟩,⟨(R u121 (R u106 Z2093 106) 121),Z7177,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7847,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z672,Z5038,Z672,Z672⟩,⟨Z1324,Z6619,Z1324,Z1324⟩,⟨Z2421,Z7318,Z2421,Z2421⟩,Z3245⟩,⟨⟨Z760,Z5408,Z760,Z760⟩,⟨Z1510,Z6938,Z1510,Z1510⟩,⟨(R u99 Z2630 99),Z7467,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3413⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),Z3817,(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u68 Z1021 68),Z6090,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1657,Z7081,Z1657,Z1657⟩,⟨Z2870,Z7707,Z2870,Z2870⟩⟩,⟨⟨(R Z485 u42 42),(R Z4788 u8 8),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u85 Z1178 85),Z6341,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7210,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3105⟩,⟨⟨Z688,Z5085,Z688,Z688⟩,⟨(R u91 Z1381 91),Z6676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2444,Z7352,Z2444,Z2444⟩,Z3269⟩,⟨⟨Z796,Z5490,Z796,Z796⟩,⟨Z1528,Z6971,Z1528,Z1528⟩,⟨Z2680,Z7504,Z2680,Z2680⟩,Z3475⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3873,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1073 85),Z6160,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1896 101),Z7117,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2893,Z7730,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z554 91),(R Z4842 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1210,Z6464,Z1210,Z1210⟩,⟨(R u101 Z2311 101),Z7245,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨Z710,Z5131,Z710,Z710⟩,⟨(R u91 Z1421 91),Z6886,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2470,Z7394,Z2470,Z2470⟩,Z3294⟩,⟨⟨Z817,Z5648,Z817,Z817⟩,⟨Z1552,Z7011,Z1552,Z1552⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7542,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z385 68),Z4353,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1113,Z6234,Z1113,Z1113⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7160,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2909,Z7816,Z2909,Z2909⟩⟩,⟨⟨Z621,(R Z4902 u8 8),Z621,Z621⟩,⟨Z1247,Z6516,Z1247,Z1247⟩,⟨(R u106 Z2362 106),Z7292,(R u106 Z2362 106),(R u106 Z2362 106)⟩,Z3199⟩,⟨⟨Z728,Z5201,Z728,Z728⟩,⟨Z1477,Z6914,Z1477,Z1477⟩,⟨(R u121 Z2529 121),Z7429,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨(R u65 Z872 65),Z5752,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1592 91),Z7033,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,Z7564,Z2806,Z2806⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z6044,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z7065,Z1644,Z1644⟩,⟨Z2858,Z7677,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),(R Z4767 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,Z6308,Z1140,Z1140⟩,⟨(R u121 Z2106 121),Z7186,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7851,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z676,Z5057,Z676,Z676⟩,⟨Z1344,Z6623,Z1344,Z1344⟩,⟨Z2430,Z7337,Z2430,Z2430⟩,Z3253⟩,⟨⟨Z765,Z5431,Z765,Z765⟩,⟨Z1514,Z6943,Z1514,Z1514⟩,⟨Z2642,Z7477,Z2642,Z2642⟩,Z3420⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u68 Z1027 68),Z6095,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),Z7089,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100)⟩,⟨Z2874,Z7711,Z2874,Z2874⟩⟩,⟨⟨Z491,(R Z4802 u8 8),Z491,Z491⟩,⟨Z1184,Z6370,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7214,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z698,Z5091,Z698,Z698⟩,⟨(R u91 Z1385 91),Z6684,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2448 44),Z7374,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3273⟩,⟨⟨(R Z802 u8 8),Z5535,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1536,Z6978,Z1536,Z1536⟩,⟨Z2700,Z7509,Z2700,Z2700⟩,Z3493⟩⟩,⟨⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6166,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1960 37),Z7124,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2897,Z7804,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z569 44),(R Z4856 u8 8),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1222 u8 8),Z6485,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),Z7267,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174⟩,⟨⟨Z714,Z5144,Z714,Z714⟩,⟨(R u91 Z1425 91),Z6893,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2477,Z7399,Z2477,Z2477⟩,Z3303⟩,⟨⟨Z822,Z5702,Z822,Z822⟩,⟨(R u27 Z1559 27),Z7015,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2768,Z7552,Z2768,Z2768⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4659,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1123 85),Z6252,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2011,Z7164,Z2011,Z2011⟩,⟨(R u121 Z2935 121),Z7835,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z643,Z4908,Z643,Z643⟩,⟨Z1252,Z6527,Z1252,Z1252⟩,⟨(R Z2379 u102 102),Z7299,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3206 u122 122)⟩,⟨⟨Z735,Z5218,Z735,Z735⟩,⟨(R u85 Z1487 85),Z6920,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u114 (R u98 Z2573 98) 114),Z7433,(R u114 (R u98 Z2573 98) 114),(R u114 (R u98 Z2573 98) 114)⟩,Z3372⟩,⟨⟨(R Z905 u50 50),Z5847,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1606,Z7039,Z1606,Z1606⟩,⟨Z2821,Z7637,Z2821,Z2821⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z5863,Z911,Z911⟩,⟨Z1622,Z7049,Z1622,Z1622⟩,⟨Z2833,Z7642,Z2833,Z2833⟩⟩,⟨⟨(R u68 Z396 68),(R Z4740 u8 8),(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u85 Z1128 85),Z6272,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2047,Z7169,Z2047,Z2047⟩,⟨(R u121 Z2941 121),Z7840,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4953,Z660,Z660⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6606,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2406,Z7308,Z2406,Z2406⟩,Z3219⟩,⟨⟨Z752,Z5264,Z752,Z752⟩,⟨Z1502,Z6928,Z1502,Z1502⟩,⟨(R u114 (R u98 Z2583 98) 114),Z7442,(R u114 (R u98 Z2583 98) 114),(R u114 (R u98 Z2583 98) 114)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z6060,Z989,Z989⟩,⟨Z1649,Z7071,Z1649,Z1649⟩,⟨Z2863,Z7682,Z2863,Z2863⟩⟩,⟨⟨Z459,(R Z4773 u8 8),Z459,Z459⟩,⟨Z1156,Z6326,Z1156,Z1156⟩,⟨(R u106 (R u98 Z2161 98) 106),Z7196,(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,Z3074⟩,⟨⟨Z681,Z5069,Z681,Z681⟩,⟨(R Z1356 u122 122),Z6662,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2437,Z7342,Z2437,Z2437⟩,Z3262⟩,⟨⟨Z772,Z5441,Z772,Z772⟩,⟨Z1519,Z6951,Z1519,Z1519⟩,⟨(R u36 Z2664 36),Z7482,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3447⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,⟨Z1033,Z6112,Z1033,Z1033⟩,⟨(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36),Z7107,(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36),(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36)⟩,⟨Z2879,Z7722,Z2879,Z2879⟩⟩,⟨⟨(R u106 Z501 106),(R Z4815 u8 8),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u85 Z1190 85),Z6388,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2284 37),Z7234,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z703,Z5104,Z703,Z703⟩,⟨(R u91 Z1392 91),Z6702,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2453 44),Z7386,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3279⟩,⟨⟨Z809,Z5594,Z809,Z809⟩,⟨Z1542,Z6986,Z1542,Z1542⟩,⟨(R u101 Z2732 101),Z7517,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3548⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3891,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1106,Z6202,Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z7147,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2902,Z7809,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z596 68),(R Z4886 u8 8),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1232,Z6501,Z1232,Z1232⟩,⟨(R (R Z2350 u38 38) u42 42),Z7278,(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,Z3186⟩,⟨⟨Z719,Z5176,Z719,Z719⟩,⟨(R u91 Z1430 91),Z6899,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2485,Z7407,Z2485,Z2485⟩,Z3311⟩,⟨⟨Z827,Z5736,Z827,Z827⟩,⟨(R u27 Z1571 27),Z7026,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2779 u38 38) u50 50),Z7557,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z922 114),Z5872,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1629,Z7053,Z1629,Z1629⟩,⟨Z2841,Z7664,Z2841,Z2841⟩⟩,⟨⟨Z403,(R Z4753 u8 8),Z403,Z403⟩,⟨Z1132,Z6285,Z1132,Z1132⟩,⟨(R (R Z2060 u100 100) u102 102),Z7173,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),Z7844,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z669 u69 69),Z5029,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6612,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2414,Z7315,Z2414,Z2414⟩,Z3239⟩,⟨⟨Z757,Z5307,Z757,Z757⟩,⟨Z1506,Z6932,Z1506,Z1506⟩,⟨(R u99 Z2623 99),Z7464,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3388⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100),Z3813,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100)⟩,⟨(R Z1014 u4 4),Z6080,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1653,Z7078,Z1653,Z1653⟩,⟨Z2867,Z7686,Z2867,Z2867⟩⟩,⟨⟨(R Z482 u42 42),(R Z4782 u8 8),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u85 Z1175 85),Z6336,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u99 Z2207 99),Z7204,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z685,Z5081,Z685,Z685⟩,⟨(R u91 Z1378 91),Z6667,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2441 44),Z7349,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3266⟩,⟨⟨Z776,Z5460,Z776,Z776⟩,⟨Z1524,Z6956,Z1524,Z1524⟩,⟨(R u114 Z2674 114),Z7487,(R u114 Z2674 114),(R u114 Z2674 114)⟩,Z3470⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3863,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u85 Z1069 85),Z6146,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1885 37),Z7114,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2890,Z7726,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z544 91),(R Z4831 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z6452,Z1201,Z1201⟩,⟨(R u101 Z2304 101),Z7240,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z707,Z5116,Z707,Z707⟩,⟨(R u27 Z1397 27),Z6712,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,Z7390,Z2464,Z2464⟩,Z3284⟩,⟨⟨Z814,Z5634,Z814,Z814⟩,⟨Z1549,Z6990,Z1549,Z1549⟩,⟨(R u101 Z2740 101),Z7521,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3564⟩⟩,⟨⟨⟨Z382,Z4163,Z382,Z382⟩,⟨Z1110,Z6228,Z1110,Z1110⟩,⟨(R u101 Z1988 101),Z7151,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2906,Z7813,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z608 68),(R Z4899 u8 8),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1239,Z6510,Z1239,Z1239⟩,⟨(R (R Z2355 u38 38) u42 42),Z7285,(R (R Z2355 u38 38) u42 42),(R (R Z2355 u38 38) u42 42)⟩,Z3193⟩,⟨⟨Z723,Z5193,Z723,Z723⟩,⟨Z1470,Z6906,Z1470,Z1470⟩,⟨(R u121 (R u114 Z2519 114) 121),Z7423,(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,Z3315⟩,⟨⟨(R u65 Z859 65),Z5749,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z7030,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2794,Z7561,Z2794,Z2794⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3746,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z6038,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z7060,Z1640,Z1640⟩,⟨Z2855,Z7674,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z424 1),(R Z4757 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1137,Z6294,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2096 106) 121),Z7180,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7848,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z673,Z5039,Z673,Z673⟩,⟨Z1327,Z6620,Z1327,Z1327⟩,⟨Z2424,Z7319,Z2424,Z2424⟩,Z3246⟩,⟨⟨Z761,Z5409,Z761,Z761⟩,⟨Z1511,Z6940,Z1511,Z1511⟩,⟨(R u99 Z2632 99),Z7474,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3415⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3818,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z6092,Z1022,Z1022⟩,⟨Z1658,Z7083,Z1658,Z1658⟩,⟨Z2871,Z7708,Z2871,Z2871⟩⟩,⟨⟨Z486,(R Z4795 u8 8),Z486,Z486⟩,⟨Z1180,Z6342,Z1180,Z1180⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7211,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z689,Z5088,Z689,Z689⟩,⟨(R u91 Z1382 91),Z6680,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2445,Z7371,Z2445,Z2445⟩,Z3270⟩,⟨⟨(R Z798 u8 8),Z5503,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1531,Z6974,Z1531,Z1531⟩,⟨(R u114 Z2686 114),Z7506,(R u114 Z2686 114),(R u114 Z2686 114)⟩,Z3488⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3874,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1079 85),Z6161,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1901 101),Z7120,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2894,Z7731,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z557 91),(R Z4847 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z6472,Z1212,Z1212⟩,⟨(R u101 Z2313 101),Z7246,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3166⟩,⟨⟨Z711,Z5134,Z711,Z711⟩,⟨(R u91 Z1422 91),Z6887,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,Z7395,Z2471,Z2471⟩,Z3298⟩,⟨⟨Z818,Z5656,Z818,Z818⟩,⟨Z1553,Z7012,Z1553,Z1553⟩,⟨Z2753,Z7543,Z2753,Z2753⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4355,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1114,Z6236,Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z7161,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2910,Z7817,Z2910,Z2910⟩⟩,⟨⟨Z639,(R Z4903 u8 8),Z639,Z639⟩,⟨Z1248,Z6522,Z1248,Z1248⟩,⟨(R u106 Z2367 106),Z7293,(R u106 Z2367 106),(R u106 Z2367 106)⟩,Z3200⟩,⟨⟨Z729,Z5204,Z729,Z729⟩,⟨(R u85 Z1481 85),Z6915,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u114 Z2568 114),Z7430,(R u114 Z2568 114),(R u114 Z2568 114)⟩,Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5819,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),Z7034,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2808,Z7565,Z2808,Z2808⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3752,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R u91 Z973 91),Z6046,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1645,Z7066,Z1645,Z1645⟩,⟨Z2859,Z7678,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z443 65),(R Z4769 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z6317,Z1141,Z1141⟩,⟨(R u121 Z2109 121),Z7188,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7852,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z677,Z5058,Z677,Z677⟩,⟨Z1345,Z6624,Z1345,Z1345⟩,⟨Z2432,Z7338,Z2432,Z2432⟩,Z3257⟩,⟨⟨Z766,Z5432,Z766,Z766⟩,⟨Z1515,Z6944,Z1515,Z1515⟩,⟨Z2647,Z7478,Z2647,Z2647⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3825,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1028,Z6096,Z1028,Z1028⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),Z7090,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100)⟩,⟨Z2875,Z7718,Z2875,Z2875⟩⟩,⟨⟨(R u106 Z492 106),(R Z4806 u8 8),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1186 85),Z6372,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7227,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z699,Z5095,Z699,Z699⟩,⟨(R u91 Z1387 91),Z6690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2449,Z7375,Z2449,Z2449⟩,Z3274⟩,⟨⟨(R Z803 u8 8),Z5568,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1537,Z6979,Z1537,Z1537⟩,⟨(R u37 Z2703 37),Z7510,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3495⟩⟩,⟨⟨⟨Z346,Z3882,Z346,Z346⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6168,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1961 37),Z7125,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2898,Z7805,Z2898,Z2898⟩⟩,⟨⟨(R u44 Z578 44),(R Z4857 u8 8),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1224 u8 8),Z6487,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2322 101),Z7268,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3175⟩,⟨⟨Z715,Z5145,Z715,Z715⟩,⟨(R u91 Z1426 91),Z6895,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2481,Z7400,Z2481,Z2481⟩,Z3304⟩,⟨⟨Z823,Z5725,Z823,Z823⟩,⟨(R u27 Z1560 27),Z7022,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2774 u38 38) u50 50),Z7553,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4709,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u85 Z1124 85),Z6262,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u36 Z2028 36),Z7165,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2936 121),Z7836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z644,Z4910,Z644,Z644⟩,⟨Z1253,Z6528,Z1253,Z1253⟩,⟨Z2382,Z7301,Z2382,Z2382⟩,(R Z3207 u122 122)⟩,⟨⟨Z738,Z5224,Z738,Z738⟩,⟨(R u85 Z1493 85),Z6921,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u114 Z2574 114),Z7436,(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3373⟩,⟨⟨(R Z906 u50 50),Z5848,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1614,Z7041,Z1614,Z1614⟩,⟨Z2827,Z7638,Z2827,Z2827⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z913 114),Z5869,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨Z1623,Z7050,Z1623,Z1623⟩,⟨Z2834,Z7661,Z2834,Z2834⟩⟩,⟨⟨(R u68 Z397 68),(R Z4747 u8 8),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u85 Z1129 85),Z6280,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2057,Z7170,Z2057,Z2057⟩,⟨(R u121 Z2942 121),Z7841,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4959,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6607,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2407,Z7309,Z2407,Z2407⟩,Z3233⟩,⟨⟨Z753,Z5294,Z753,Z753⟩,⟨Z1503,Z6929,Z1503,Z1503⟩,⟨(R u114 (R u98 Z2586 98) 114),Z7443,(R u114 (R u98 Z2586 98) 114),(R u114 (R u98 Z2586 98) 114)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,Z6070,Z1002,Z1002⟩,⟨Z1650,Z7074,Z1650,Z1650⟩,⟨Z2864,Z7683,Z2864,Z2864⟩⟩,⟨⟨Z471,(R Z4777 u8 8),Z471,Z471⟩,⟨Z1158,Z6328,Z1158,Z1158⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),Z7199,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,Z3096⟩,⟨⟨Z682,Z5073,Z682,Z682⟩,⟨(R Z1357 u122 122),Z6664,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2438,Z7345,Z2438,Z2438⟩,Z3263⟩,⟨⟨Z773,Z5443,Z773,Z773⟩,⟨Z1520,Z6953,Z1520,Z1520⟩,⟨(R u36 Z2666 36),Z7483,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3449⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z3859,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨(R u68 Z1034 68),Z6124,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1879 37),Z7110,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,Z7723,Z2887,Z2887⟩⟩,⟨⟨(R u106 Z504 106),(R Z4822 u8 8),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1193,Z6393,Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z7235,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z704,Z5108,Z704,Z704⟩,⟨(R u91 Z1393 91),Z6704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2454 44),Z7387,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3281⟩,⟨⟨Z810,Z5601,Z810,Z810⟩,⟨Z1546,Z6987,Z1546,Z1546⟩,⟨(R u101 Z2734 101),Z7518,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4105,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1107,Z6204,Z1107,Z1107⟩,⟨(R u101 (R u99 Z1985 99) 101),Z7148,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨Z2903,Z7810,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z602 68),(R Z4887 u8 8),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1233,Z6502,Z1233,Z1233⟩,⟨(R (R Z2351 u38 38) u42 42),Z7280,(R (R Z2351 u38 38) u42 42),(R (R Z2351 u38 38) u42 42)⟩,Z3187⟩,⟨⟨Z720,Z5184,Z720,Z720⟩,⟨Z1446,Z6900,Z1446,Z1446⟩,⟨(R Z2486 u108 108),Z7408,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3312⟩,⟨⟨Z828,Z5737,Z828,Z828⟩,⟨(R u91 Z1580 91),Z7027,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u114 Z2780 114),Z7558,(R u114 Z2780 114),(R u114 Z2780 114)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z924 114),Z5946,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1631,Z7054,Z1631,Z1631⟩,⟨Z2842,Z7665,Z2842,Z2842⟩⟩,⟨⟨Z406,(R Z4754 u8 8),Z406,Z406⟩,⟨Z1133,Z6286,Z1133,Z1133⟩,⟨(R (R Z2063 u100 100) u102 102),Z7174,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u57 Z2950 57),Z7845,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z670 u69 69),Z5032,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6616,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2415,Z7316,Z2415,Z2415⟩,Z3240⟩,⟨⟨Z758,Z5320,Z758,Z758⟩,⟨Z1507,Z6934,Z1507,Z1507⟩,⟨(R u99 Z2626 99),Z7465,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3390⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100),Z3814,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100)⟩,⟨Z1016,Z6081,Z1016,Z1016⟩,⟨Z1654,Z7079,Z1654,Z1654⟩,⟨Z2868,Z7687,Z2868,Z2868⟩⟩,⟨⟨(R Z483 u42 42),(R Z4783 u8 8),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u85 Z1176 85),Z6338,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u99 Z2214 99),Z7207,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z686,Z5083,Z686,Z686⟩,⟨(R u91 Z1379 91),Z6668,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2442 44),Z7350,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3267⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨Z1525,Z6957,Z1525,Z1525⟩,⟨(R u114 Z2675 114),Z7488,(R u114 Z2675 114),(R u114 Z2675 114)⟩,Z3471⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u85 Z1070 85),Z6148,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7115,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2891,Z7727,Z2891,Z2891⟩⟩,⟨⟨(R u91 Z548 91),(R Z4836 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z6461,Z1206,Z1206⟩,⟨(R u101 Z2307 101),Z7242,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z708,Z5123,Z708,Z708⟩,⟨(R u27 Z1398 27),Z6884,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,Z7392,Z2465,Z2465⟩,Z3289⟩,⟨⟨Z815,Z5636,Z815,Z815⟩,⟨Z1550,Z6991,Z1550,Z1550⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7540,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3566⟩⟩,⟨⟨⟨Z383,Z4175,Z383,Z383⟩,⟨Z1111,Z6230,Z1111,Z1111⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7158,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2907,Z7814,Z2907,Z2907⟩⟩,⟨⟨(R Z614 u108 108),(R Z4900 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1241,Z6512,Z1241,Z1241⟩,⟨(R u106 Z2356 106),Z7290,(R u106 Z2356 106),(R u106 Z2356 106)⟩,Z3194⟩,⟨⟨Z724,Z5194,Z724,Z724⟩,⟨(R u85 Z1475 85),Z6909,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 (R u114 Z2523 114) 121),Z7426,(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,Z3316⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5750,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),Z7031,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 Z2797 114),Z7562,(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3747,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z964 91),Z6040,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z7062,Z1641,Z1641⟩,⟨Z2856,Z7675,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),(R Z4761 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1138,Z6296,Z1138,Z1138⟩,⟨(R u121 (R u106 Z2100 106) 121),Z7182,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7849,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z674,Z5051,Z674,Z674⟩,⟨Z1329,Z6621,Z1329,Z1329⟩,⟨Z2427,Z7332,Z2427,Z2427⟩,Z3247⟩,⟨⟨Z763,Z5412,Z763,Z763⟩,⟨Z1512,Z6941,Z1512,Z1512⟩,⟨Z2633,Z7475,Z2633,Z2633⟩,Z3417⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3820,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1025 68),Z6093,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7084,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2872,Z7709,Z2872,Z2872⟩⟩,⟨⟨Z488,(R Z4799 u8 8),Z488,Z488⟩,⟨Z1181,Z6344,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7212,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z690,Z5089,Z690,Z690⟩,⟨(R u91 Z1383 91),Z6681,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2446 44),Z7372,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3271⟩,⟨⟨(R Z799 u8 8),Z5504,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1534,Z6976,Z1534,Z1534⟩,⟨(R u114 Z2688 114),Z7507,(R u114 Z2688 114),(R u114 Z2688 114)⟩,Z3489⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1086 85),Z6162,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7122,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2895,Z7732,Z2895,Z2895⟩⟩,⟨⟨(R Z560 u67 67),(R Z4852 u8 8),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1214,Z6476,Z1214,Z1214⟩,⟨(R u101 Z2316 101),Z7247,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3172⟩,⟨⟨Z712,Z5135,Z712,Z712⟩,⟨(R u91 Z1423 91),Z6889,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2475,Z7396,Z2475,Z2475⟩,Z3299⟩,⟨⟨Z820,Z5689,Z820,Z820⟩,⟨(R u27 Z1554 27),Z7013,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2755,Z7544,Z2755,Z2755⟩,Z3575⟩⟩,⟨⟨⟨Z387,Z4407,Z387,Z387⟩,⟨Z1115,Z6240,Z1115,Z1115⟩,⟨(R u101 Z1999 101),Z7162,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2911,Z7833,Z2911,Z2911⟩⟩,⟨⟨Z640,Z4904,Z640,Z640⟩,⟨Z1249,Z6524,Z1249,Z1249⟩,⟨(R u106 Z2368 106),Z7295,(R u106 Z2368 106),(R u106 Z2368 106)⟩,Z3204⟩,⟨⟨Z732,Z5211,Z732,Z732⟩,⟨(R u85 Z1482 85),Z6917,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u114 (R u98 Z2570 98) 114),Z7431,(R u114 (R u98 Z2570 98) 114),(R u114 (R u98 Z2570 98) 114)⟩,Z3339⟩,⟨⟨Z883,Z5820,Z883,Z883⟩,⟨(R u91 Z1597 91),Z7035,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2810,Z7566,Z2810,Z2810⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z6048,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z7067,Z1646,Z1646⟩,⟨Z2860,Z7679,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),(R Z4770 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,Z6319,Z1147,Z1147⟩,⟨(R u106 (R u98 Z2148 98) 106),Z7190,(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z678,Z5060,Z678,Z678⟩,⟨Z1347,Z6626,Z1347,Z1347⟩,⟨Z2434,Z7339,Z2434,Z2434⟩,Z3258⟩,⟨⟨Z768,Z5436,Z768,Z768⟩,⟨Z1516,Z6945,Z1516,Z1516⟩,⟨(R u36 Z2653 36),Z7479,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3833,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u68 Z1029 68),Z6098,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),Z7091,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100)⟩,⟨Z2876,Z7719,Z2876,Z2876⟩⟩,⟨⟨(R u106 Z495 106),(R Z4809 u8 8),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1187 85),Z6380,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 (R Z2246 u42 42) 44),Z7230,(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z700,Z5098,Z700,Z700⟩,⟨(R u91 Z1388 91),Z6692,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2450,Z7376,Z2450,Z2450⟩,Z3275⟩,⟨⟨Z804,Z5581,Z804,Z804⟩,⟨Z1539,Z6980,Z1539,Z1539⟩,⟨(R u37 Z2706 37),Z7511,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3883,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6172,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1962 37),Z7126,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2899,Z7806,Z2899,Z2899⟩⟩,⟨⟨(R u44 Z581 44),(R Z4858 u8 8),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1225 u8 8),Z6488,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2325,Z7269,Z2325,Z2325⟩,Z3178⟩,⟨⟨Z716,Z5146,Z716,Z716⟩,⟨(R u91 Z1427 91),Z6896,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2482 u108 108),Z7403,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3306⟩,⟨⟨Z824,Z5729,Z824,Z824⟩,⟨(R u27 Z1564 27),Z7023,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2776 u38 38) u50 50),Z7554,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3595⟩⟩,⟨⟨⟨Z393,Z4711,Z393,Z393⟩,⟨(R u85 Z1125 85),Z6264,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7166,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2937 121),Z7837,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,Z4914,Z647,Z647⟩,⟨Z1254,Z6530,Z1254,Z1254⟩,⟨Z2398,Z7303,Z2398,Z2398⟩,(R Z3209 u122 122)⟩,⟨⟨Z739,Z5228,Z739,Z739⟩,⟨Z1496,Z6924,Z1496,Z1496⟩,⟨(R u114 (R u98 Z2577 98) 114),Z7438,(R u114 (R u98 Z2577 98) 114),(R u114 (R u98 Z2577 98) 114)⟩,Z3375⟩,⟨⟨(R Z908 u50 50),Z5849,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1618,Z7045,Z1618,Z1618⟩,⟨Z2829,Z7639,Z2829,Z2829⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37133 ok37133)
