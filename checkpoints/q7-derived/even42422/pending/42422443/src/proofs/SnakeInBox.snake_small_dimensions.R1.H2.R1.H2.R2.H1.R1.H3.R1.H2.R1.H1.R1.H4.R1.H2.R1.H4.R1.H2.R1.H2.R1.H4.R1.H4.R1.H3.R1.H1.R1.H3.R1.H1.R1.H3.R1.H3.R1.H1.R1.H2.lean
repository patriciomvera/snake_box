import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 15972810820) (lf 57349)) (node (lf 11879620745) (lf 7084324430306089467934) (lf 11879620745) (lf 11879620745)) (node (lf 97926090784102505085681668) (lf 1112511164757819428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139654017663206) (lf 693632412504244238) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 110511187370117) (lf 954848892238331932) (lf 110511187370117) (lf 110511187370117)) (node (lf 91276186993368266130636814) (lf 9297996781644673400884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15034056904) (lf 130853897093208) (lf 15034056904) (lf 15034056904)) (node (lf 70926621024345) (lf 8781496937186935144468) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 2080563219) (lf 1144021519816441908) (lf 2080563219) (lf 2080563219)) (node (lf 1466519) (lf 8412679184486756958292) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 792708305771692040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525345) (lf 1071946878649974820) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 14966579351) (lf 139651063988336) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021045) (lf 98415686270988) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755017) (lf 8781388846397831544844) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309861) (lf 14898937898) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3457393) (lf 130855172161606) (lf 1335431)) (node (lf 32438613270563) (lf 7084387488397454164012) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 127555362160682) (lf 1646665) (lf 1646665)) (node (lf 1007667) (lf 96766553096206) (lf 1007667) (lf 1007667))) (node (node (lf 918828891447050372) (lf 878300893987373086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 9298185936127558189114) (lf 1450033) (lf 1450033)) (node (lf 14295908500) (lf 1112516666208354398) (lf 14295908500) (lf 14295908500)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573028832560988168) (lf 105562445316160) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515701) (lf 9371981935014948159574) (lf 1515701) (lf 1515701)) (node (lf 70925010329689) (lf 891787498916200456) (lf 70925010329689) (lf 70925010329689)) (node (lf 1157564759124410592) (lf 1062939679261229092) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12953297049) (lf 9371810764144247308312) (lf 12953297049) (lf 12953297049)) (node (lf 9298023808194401697948) (lf 98415820488718) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638241481) (lf 8191147079233580695564) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 1062946276330995760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 127558247841886) (lf 4630618117)) (node (lf 59926403964941) (lf 954857686519414828) (lf 59926403964941) (lf 59926403964941)) (node (lf 127556839325832) (lf 103366106218556) (lf 127556839325832) (lf 127556839325832)) (node (lf 1728691) (lf 129751902421006) (lf 1728691) (lf 1728691))) (node (node (lf 149536802717704) (lf 954870334929666092) (lf 149536802717704) (lf 149536802717704)) (node (lf 483379) (lf 1008911877164236864) (lf 483379) (lf 483379)) (node (lf 66526426882133) (lf 630578719186059272) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345131196) (lf 96767358402586) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85232590957989897410068490) (lf 1008922877850550356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 138001394393243) (lf 1144040757645934694) (lf 138001394393243) (lf 138001394393243)) (node (lf 57731139018789) (lf 8707908112678497615880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 9445777891021384646692) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1116976278525575192) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 98416223354900) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930605) (lf 1152998479011282956) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 8707908134668730171440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 963877532842246168) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 1144008871808729132) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173263921290) (lf 130853897093188) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16712114357) (lf 8707601874500905631764) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980732527781374738436) (lf 1035935128356700206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 9150539933640156676168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 738665108498317320) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103914386186389) (lf 1135030264486920288) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 98415417835528) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029942616135) (lf 8559955859918876213260) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227925) (lf 1071960072789655594) (lf 3227925) (lf 3227925))) (node (node (lf 125906229502117) (lf 9150449837458353291292) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 12013748250) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135037413930401964) (lf 8560289126291302236172) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293515) (lf 130854501072956) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 1062977062656868420) (lf 548871)) (node (lf 15637717129) (lf 8486276979910565527582) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 98418102239274) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 90169483231246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 106507) (lf 1008892084880957468) (lf 106507) (lf 106507)) (node (lf 131403519221927) (lf 9298059832039456702516) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 16577708126) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 999880487445495828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893319) (lf 1026927929907249210) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 1026937270790029396) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 8560081958509419560968) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926621089857) (lf 96768029491236) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 87421577519247) (lf 1144052856904466556) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 891811141905858572) (lf 106115557138605) (lf 106115557138605)) (node (lf 66528037642313) (lf 891789696731267084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 17180917802) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3506547) (lf 8781695123058330501190) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 864785693971841068) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57730333745223) (lf 130853897093162) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007267) (lf 8560136005003482988558) (lf 2007267) (lf 2007267))) (node (node (lf 3154370575) (lf 963877533244899358) (lf 3154370575) (lf 3154370575)) (node (lf 7583703087) (lf 900825486107148352) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 1071984266676387944) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 8560289130689348747284) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268876937) (lf 1135012668542779456) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 1117015860944175200) (lf 12953526425) (lf 12953526425)) (node (lf 2105569) (lf 8707754990291166740488) (lf 2105569) (lf 2105569)) (node (lf 1157563659344150720) (lf 108862657576996) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 105563720745112) (lf 9298059816646293913624) (lf 105563720745112) (lf 105563720745112)) (node (lf 4362592303) (lf 98415820865550) (lf 4362592303) (lf 4362592303)) (node (lf 7315742763) (lf 846753700323491852) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 8191246178216592326704) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 129757942218856) (lf 9463472261)) (node (lf 33538393350157) (lf 963864885774172204) (lf 33538393350157) (lf 33538393350157)) (node (lf 745539) (lf 108863664209988) (lf 745539) (lf 745539)) (node (lf 8121131109) (lf 8707908115977032499214) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1026926275673751616) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 8190984947447971807240) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609204256956) (lf 103364428267546) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8043618172539944263818) (lf 116561319690324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 9372081032898448162936) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280612) (lf 5460875833932270125068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 846773490995822634) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923200854310916) (lf 774704905331245084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325167) (lf 999897533499818004) (lf 17114325167) (lf 17114325167)) (node (lf 110016382146554406048989228) (lf 8707754992490189996044) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342661) (lf 9445795912016963928112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 107212585173016) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 7822230230848925761582) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315496973) (lf 13288128563) (lf 7315496973) (lf 7315496973)) (node (lf 16443547861) (lf 9932455956) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190661) (lf 1144021519413788718) (lf 99516071190661) (lf 99516071190661)) (node (lf 466983) (lf 8486529204579442917448) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 90169080578056) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841393) (lf 140747824168986) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12684861581) (lf 1117018065000661092) (lf 12684861581) (lf 12684861581)) (node (lf 35738221912093) (lf 98415418212360) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407143297191) (lf 84671790792716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490073) (lf 122052099473450) (lf 3490073) (lf 3490073))) (node (node (lf 6912598055) (lf 8412616103305648078876) (lf 6912598055) (lf 6912598055)) (node (lf 17248559293) (lf 90163376373796) (lf 17248559293) (lf 17248559293)) (node (lf 69826572574823) (lf 9445777877827245113356) (lf 69826572574823) (lf 69826572574823)) (node (lf 3277145) (lf 1044943972181000260) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 13288276038) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 7084333445201925619756) (lf 15637880969) (lf 15637880969)) (node (lf 98531217785703672605851654) (lf 135802974158890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913457) (lf 846754799298101262) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 7822284280641524072506) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 15839158380) (lf 14698602707) (lf 14698602707)) (node (lf 1121531563521933496) (lf 1153002877057794068) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 1135014320964337722) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 1135023662652325972) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 103363220307976) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002337) (lf 846766895805202468) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122608365592719) (lf 7822194189957278826520) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 999897532962947084) (lf 139101174472877) (lf 139101174472877)) (node (lf 13282196226605860028488) (lf 1044912086343565324) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408175) (lf 1153052355081388074) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 15570108504) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 7822320301741961707564) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166948361) (lf 891811144321777712) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 1044913185855406094) (lf 2023651) (lf 2023651))) (node (node (lf 86871016292486) (lf 1135014319085289502) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124835161333678124) (lf 7896161332227578953792) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 1153052358504087662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 90170288537626) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9372063005305799114848) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 1044909887320686600) (lf 15772475619) (lf 15772475619)) (node (lf 3293443) (lf 1062939679261392932) (lf 3293443) (lf 3293443))) (node (node (lf 123158188490904) (lf 8412670144302153367576) (lf 123158188490904) (lf 123158188490904)) (node (lf 4228341791) (lf 16577052686) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 8560136003903971360780) (lf 15906726115) (lf 15906726115)) (node (lf 3277117) (lf 11811881008) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11074117765) (lf 878288798956634136) (lf 140753327095916) (lf 11074117765)) (node (lf 59927477723173) (lf 9150593961442522431532) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 1466436) (lf 1794253) (lf 1794253)) (node (lf 8389566549) (lf 8781343814799604269076) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 1135012667536048192) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 639585916695986184) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634616894) (lf 10335322138) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 1008923977362178134) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026797) (lf 2023475) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132901) (lf 8707502790911056789516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211535) (lf 11811553322) (lf 3211535) (lf 3211535))) (node (node (lf 12148056227) (lf 7379508363183486566428) (lf 12148056227) (lf 12148056227)) (node (lf 11806208975238779568176) (lf 1112518860265586708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127639781) (lf 1062926485121859596) (lf 139104127639781) (lf 139104127639781)) (node (lf 3260743) (lf 1062952873400762428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 878288799225069596) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 7822320302841473335342) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 1112516664597741638) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 6936768486617095995412) (lf 1040503) (lf 1040503))) (node (node (lf 6641530511650192507012) (lf 954870335466537012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 9150620998433449492552) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1126021967331868826) (lf 891787497708011528) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70927023808609) (lf 846766893926006820) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52228882915343) (lf 126456924340326) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 16577003528) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266164902) (lf 6936714439023520940044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277083) (lf 108857557303338) (lf 3277083) (lf 3277083))) (node (node (lf 15503515811) (lf 8412670146501176623132) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 135800692441124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567834702) (lf 5682263785514463297550) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3318163) (lf 122052099637316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1153030364848652358) (lf 1335429)) (node (lf 1044936279761125512) (lf 7084360466799689891884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035945575462789314) (lf 1466410) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 70926084186161) (lf 1062927584633110542) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3020136461) (lf 1144000076588236828) (lf 3020136461) (lf 3020136461)) (node (lf 1071953480082833550) (lf 9298059835337991585850) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 16577839214) (lf 1744981) (lf 1744981)) (node (lf 8523833435) (lf 9932832788) (lf 8523833435) (lf 8523833435))) (node (node (lf 1253401) (lf 963877535526600768) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 1008923971792142422) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479582) (lf 74772696825864) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224751841) (lf 8781496945983028166692) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15100797085) (lf 9371720692151699734552) (lf 15100797085) (lf 15100797085)) (node (lf 139100905971869) (lf 806225706689396750) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712016103) (lf 6936768482219049484300) (lf 16712016103) (lf 16712016103)) (node (lf 3391797) (lf 891809487940780080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 1062977062656868440) (lf 2483101701)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 16577331248) (lf 15638012103) (lf 15638012103)) (node (lf 2056403) (lf 9445624756539425865742) (lf 2056403) (lf 2056403))) (node (node (lf 1006739465) (lf 878304193461829676) (lf 1006739465) (lf 1006739465)) (node (lf 12953460909) (lf 9298113881832055013440) (lf 12953460909) (lf 12953460909)) (node (lf 1108003719927611542) (lf 6051162634893771505672) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067180221) (lf 1044919782924959770) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85231410240267290920763402) (lf 1117002671837872200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 67623924883483) (lf 1117018059967430756) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 127552476479496) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 963853890657894424) (lf 6644129827) (lf 6644129827)) (node (lf 12953575611) (lf 1071955127135223822) (lf 12953575611) (lf 12953575611)) (node (lf 1126030764565946594) (lf 76971720081420) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3506497) (lf 129754184122416) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 9445795942803289505896) (lf 1006706695)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 127555362160708) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 738671708655091732) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 954870335063883822) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 9372081002112122585152) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 9445372551661757775880) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 9445624763136495632410) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504349) (lf 806225706286743560) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 6493920523659648335884) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490067) (lf 103359999082538) (lf 3490067) (lf 3490067))) (node (node (lf 11611185285) (lf 9297996768450533867548) (lf 11611185285) (lf 11611185285)) (node (lf 11806492703664705568816) (lf 98416626008090) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127393965) (lf 127552744914956) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162443) (lf 1071960072789884988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 878304192388087836) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189349391) (lf 8412553066105004310580) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989263) (lf 122057803939928) (lf 6375989263) (lf 6375989263)) (node (lf 2089207) (lf 846758098370002964) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957683957892) (lf 1035935128759353396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 9298276015816687157320) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 1044909887320309768) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023611969) (lf 11006197796) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10671579279) (lf 136348770959472) (lf 10671579279) (lf 10671579279)) (node (lf 95509714830349899919622172) (lf 1062947927477813256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500755045) (lf 90169349013516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178789) (lf 720938) (lf 3178789) (lf 3178789))) (node (node (lf 11879637129) (lf 1026906484464451612) (lf 11879637129) (lf 11879637129)) (node (lf 1728707) (lf 11006271524) (lf 1728707) (lf 1728707)) (node (lf 110621361574202983892762670) (lf 81373390077966) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359079) (lf 140746079010884) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 17180917828) (lf 286725)) (node (lf 15637815461) (lf 7379472335485979164702) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 1062947929356861476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407344877742) (lf 84671925010446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13490004101) (lf 954870333855924252) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169894) (lf 9371783757939645825076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1671368) (lf 14898937907) (lf 1671368) (lf 1671368)) (node (lf 113643749955258445950943288) (lf 891794094777991188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838725143) (lf 878307492936286266) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 963886876006727764) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424395685918) (lf 7305703361494888349704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889525313) (lf 1153011673150603300) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12819095695) (lf 1135043454868357240) (lf 12819095695) (lf 12819095695)) (node (lf 103916399599773) (lf 135799081615372) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642341) (lf 792710503452721164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 15570108458) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3482023) (lf 140750776959046) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 9297996777246626889772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 135805256138794) (lf 48933166964805) (lf 48933166964805)) (node (lf 111830139851395718072385586) (lf 8781442890692871716878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828892453707914) (lf 878304192522305566) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719405) (lf 1135009369001164858) (lf 3288719405) (lf 3288719405)) (node (lf 134154714497172) (lf 1062971569863491678) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 107215269527616) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1117010363386036310) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 108860778528776) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124410560) (lf 1071946878650187812) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15100780697) (lf 7822320290746845429784) (lf 15100780697) (lf 15100780697)) (node (lf 9298023808194401632412) (lf 135799215833102) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16712016073) (lf 8560081960708442816524) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 1071953475719954480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 129757271130206) (lf 2483200005)) (node (lf 33538393350181) (lf 9150539918246993887276) (lf 33538393350181) (lf 33538393350181)) (node (lf 745549) (lf 12616958003) (lf 745549) (lf 745549)) (node (lf 9224480056518695862450) (lf 130851414065166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 149536802701320) (lf 1008913530458210348) (lf 149536802701320) (lf 149536802701320)) (node (lf 417827) (lf 9150593972437638709312) (lf 417827) (lf 417827)) (node (lf 48934106603545) (lf 7305541231908302716936) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609606975676) (lf 8560081968405024210970) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102815008792731) (lf 1026937276360065108) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1135043453861691504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745918533) (lf 9445777875628221857800) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 6641602571436743295004) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 98416223518740) (lf 12819325087) (lf 12819325087)) (node (lf 68726792429613) (lf 891789697939456012) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227973) (lf 8781695110963702595632) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 9298276000423524368428) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 135805658841156) (lf 1679437) (lf 1679437)) (node (lf 16980549861) (lf 8781388850795878055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 107214061568046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 9298113886230101524552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 6493992579054663139336) (lf 1794139) (lf 1794139)) (node (lf 9408965512754617893054) (lf 127553684439066) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103914386186381) (lf 1144037463741677664) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 846775145363636232) (lf 35738221977645) (lf 35738221977645)) (node (lf 108203214782563847118798886) (lf 6051225687487578062860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 108856349327402) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 9298023790048298139676) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 16577151002) (lf 17248559295) (lf 17248559295)) (node (lf 9298226494919463764140) (lf 8707863078881247084556) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342667) (lf 140750105870396) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 1071984262045827140) (lf 286739)) (node (lf 12416589961) (lf 774706004842872862) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 12013043754) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084202605) (lf 8560027918612425900046) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122891) (lf 1008913529384468508) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 1026919678603984948) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 15570108467) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 1044916484390289428) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 1035935129162006586) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 9150611997831264501844) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 8707655911099364409352) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926620958785) (lf 8707655926492527198244) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 105014032031887) (lf 7084252369413516525592) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 135799081992204) (lf 106115557138589) (lf 106115557138589)) (node (lf 108807751488355205487820872) (lf 76971719868428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 1044957166320730154) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3539315) (lf 9445795924111591833670) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 9150449846254446313516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 135805658841130) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 8707709957593427836942) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044522893318) (lf 1035935127282958366) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477613) (lf 9150485886046581620800) (lf 4362477613) (lf 4362477613)) (node (lf 48934106587207) (lf 1112519965414375528) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 1135014321366990912) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1135030259722092640) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 9445624753240890982408) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 8707755005684329529380) (lf 3162371) (lf 3162371))) (node (node (lf 123155906789528) (lf 9371846792941266337816) (lf 123155906789528) (lf 123155906789528)) (node (lf 4362592287) (lf 9529876494) (lf 4362592287) (lf 4362592287)) (node (lf 7449960491) (lf 7305757406889440149516) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 8560181059691454447664) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 130857453863016) (lf 10000343173)) (node (lf 59927477755949) (lf 9150548925446248644652) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 135802974158916) (lf 876635) (lf 876635)) (node (lf 8121131093) (lf 6493947549655459119124) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 9150611986836148224064) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 8559919828922833928200) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 8560136011600552755226) (lf 2089087) (lf 2089087))) (node (node (lf 8043618171440365453450) (lf 1117009268907638868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 135800692301860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132963) (lf 5682236762817187397644) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293453) (lf 96761587040298) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044026257412) (lf 9150359765465805717532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 1044933529773604884) (lf 17114325151) (lf 17114325151)) (node (lf 110016824881924623630434348) (lf 9445624755439914237964) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162439) (lf 12617023548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 846773498580074636) (lf 8412526041208705155118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1941709) (lf 13289021510) (lf 1941709) (lf 1941709)) (node (lf 16443547829) (lf 1044916484390076436) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 878304193998700596) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 1026930673720262728) (lf 516147) (lf 516147)) (node (lf 14967070875) (lf 8707601867903835865096) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841377) (lf 8560289133987883630618) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103914386137229) (lf 1135032458745249859) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 9127223304) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266394310) (lf 8707556834106585333772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162395) (lf 127550328700970) (lf 3162395) (lf 3162395))) (node (node (lf 1433767) (lf 9150485866255372320796) (lf 1433767) (lf 1433767)) (node (lf 12953526449) (lf 98417296883748) (lf 12953526449) (lf 12953526449)) (node (lf 62129856897071) (lf 8781713105571002810380) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162463) (lf 1071965570347876420) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 999907975236354118) (lf 1106053)) (node (lf 828759099600830600) (lf 7379481350381815316524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023060679) (lf 12013207594) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084202545) (lf 78069889318926) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1171595) (lf 1116978477548462108) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 8412580091001303466042) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 16577822828) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 891794095985967124) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 1144030862041284692) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 8560136001704948105224) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 103365099356196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8191210140077751713934) (lf 7895981166252251250712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 1044933529236733964) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608659657) (lf 1062926485121482764) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440943) (lf 846773491532791856) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3424633) (lf 15838576728) (lf 1089541)) (node (lf 26941055131661) (lf 7896107278036934131756) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1112497971423395888) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 1062927584633323534) (lf 2023635) (lf 2023635))) (node (node (lf 95667109314694) (lf 1144021518340046878) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 8412670166292385923136) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 1153057310265835630) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492541) (lf 8707601877799440515098) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 32437673631771) (lf 1026930679290298440) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9372081019704308629600) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1062924286098604040) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 122056797306916) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 954846691403137048) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 1044913185855266830) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 1062946276331159600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 878296495538143256) (lf 140753461313646) (lf 11074183301)) (node (lf 59926403915789) (lf 9298167914032467279916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 2023492) (lf 1925325) (lf 1925325)) (node (lf 8389566517) (lf 9445426601454356086804) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 878300895061114926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 1144019866925006912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426865737) (lf 6493893499862860808200) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358887647) (lf 1044919782925172762) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33537051025429) (lf 1035945575126450262) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 135805256138803) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 5682263784414951669772) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 1062946276330831914) (lf 3326223) (lf 3326223))) (node (node (lf 15369281699) (lf 9297969746852769595420) (lf 15369281699) (lf 15369281699)) (node (lf 96718788228421268288241712) (lf 1112479278249050138) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127639725) (lf 1071933684510818316) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 108864268189756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 878296495806578716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 954858786031042606) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1071965574978715718) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 792714902841458708) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 963877534721294388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 1117002666804641864) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 74772696612872) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 90164517224484) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52228882882575) (lf 1117019164512288870) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810909) (lf 999897532694511624) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 738667309266403340) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 13288128554) (lf 3293467) (lf 3293467))) (node (node (lf 15503581351) (lf 8486457122796149047324) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 891811143516471332) (lf 565315) (lf 565315)) (node (lf 110620845065368920025317422) (lf 6936642382528994508814) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3514795) (lf 127550328864836) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 122059079008326) (lf 1597573)) (node (lf 1044936280432230536) (lf 7822230229749414133804) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 963880284776317062) (lf 2023466) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 70926084153393) (lf 1071934784022069262) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 81000834017453136196747268) (lf 1144021518205829148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731410574) (lf 954865383100809274) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972369477) (lf 17181335680) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523833403) (lf 1044916484390453268) (lf 8523833403) (lf 8523833403))) (node (node (lf 48929945329673) (lf 1008913531800387648) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120705081) (lf 9150593984532266614870) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621446814) (lf 9127362568) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224751809) (lf 90165859614756) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12953313433) (lf 7822230218754297856024) (lf 12953313433) (lf 12953313433)) (node (lf 139100905906333) (lf 738668407637180430) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257865) (lf 792710504794947596) (lf 15638257865) (lf 15638257865)) (node (lf 3506485) (lf 11811717168) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1153049056546455640) (lf 4630585349)) (node (lf 59926403964965) (lf 9371846803936382615596) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 999897535378866224) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 9530179598) (lf 2056371) (lf 2056371))) (node (node (lf 3288457229) (lf 864785695783780396) (lf 3288457229) (lf 3288457229)) (node (lf 105564995961004) (lf 9371900858127027437632) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553853078) (lf 630578717441228808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653501) (lf 1062934181702877210) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85232590831888008332066826) (lf 1135017070347386952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665770) (lf 1144039658134306916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139264581) (lf 129751499767816) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178761) (lf 140748495257636) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 9150548914451132366872) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 1112479277846396948) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 9395798028) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 130853695766576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 9371972904725949218860) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 135805256138820) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 90169885884436) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801155093) (lf 963877534318641198) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 7896161336625625464904) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769369) (lf 6936642379230459625480) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106334) (lf 10335485978) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10537361549) (lf 1144031966183538774) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860085) (lf 806229004821676040) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 6936642381429482881036) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522835) (lf 12616957994) (lf 3522835) (lf 3522835))) (node (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 11806492703664571351088) (lf 135800021352474) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1135037413930598604) (lf 129751768203276) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195211) (lf 122058407919676) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268778631) (lf 864776899690758172) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060971) (lf 8486340042399976734772) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731087) (lf 127555362160728) (lf 7449731087) (lf 7449731087)) (node (lf 2023655) (lf 103364025614356) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 107214464221236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 9372062992111659581512) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 1062924286098227208) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590897) (lf 999889283538305060) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 12819095707) (lf 136352529055856) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187765) (lf 1071955126732570632) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731273498697) (lf 8191093036038052151308) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195173) (lf 127550328864810) (lf 3195173) (lf 3195173))) (node (node (lf 15637815463) (lf 9150611967044938924060) (lf 15637815463) (lf 15637815463)) (node (lf 1859779) (lf 12013830180) (lf 1859779) (lf 1859779)) (node (lf 131407411994799) (lf 8191020979543525720078) (lf 131407411994799) (lf 131407411994799)) (node (lf 3408231) (lf 14898937924) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 1044957166320730180) (lf 155655)) (node (lf 12416491657) (lf 7822194193255813709854) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 1071946878650048548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139654017663150) (lf 738668407033200654) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13490135177) (lf 963856091493089308) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122137102) (lf 864790092018352180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1835212) (lf 14899634270) (lf 1835212) (lf 1835212)) (node (lf 113643749955258445950812216) (lf 81369766592532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 954870335869190202) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 9150548947436481200212) (lf 1564823) (lf 1564823)) (node (lf 105785658223678075989245982) (lf 792708307113869320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926889394241) (lf 6936768495413189017636) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14966579343) (lf 1135043458626453624) (lf 14966579343) (lf 14966579343)) (node (lf 139100906021037) (lf 98415686483980) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227529) (lf 846753699786473484) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162411) (lf 15838576682) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3391859) (lf 9445732873716808532038) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 129754385449002) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 846754799835119630) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980775231620) (lf 878307491057238046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 9298276008120105762874) (lf 4362477615) (lf 4362477615)) (node (lf 134154714497172) (lf 1071978769118249054) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816747) (lf 130851816718356) (lf 17114816747) (lf 17114816747))) (node (node (lf 84122774184073) (lf 1116998270033264704) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 1144031961552912470) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 8191246156226359771144) (lf 1843423) (lf 1843423)) (node (lf 1157564759124213952) (lf 1153011673150816292) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15101075613) (lf 8412616101106624823320) (lf 15101075613) (lf 15101075613)) (node (lf 9298010295745849426076) (lf 98415820701710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1153018270220582960) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 130856782774366) (lf 4630683653)) (node (lf 26941055082509) (lf 9298113870836938735660) (lf 26941055082509) (lf 26941055082509)) (node (lf 876621) (lf 12617932860) (lf 876621) (lf 876621)) (node (lf 2007157) (lf 140747018862606) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1026927928967725100) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 9298167925027583557696) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 630578720528236552) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606910140) (lf 846761396904886298) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6862900449933387776138) (lf 1035944475614822484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 1144050653250650224) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162274341) (lf 8781713103371979554824) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195149) (lf 9445795905419894161444) (lf 3195149) (lf 3195149))) (node (node (lf 10773132750418740527108) (lf 6862963500321660567580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325179) (lf 12013699092) (lf 17114325179) (lf 17114325179)) (node (lf 110016824881924623630630988) (lf 108861046964236) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260741) (lf 9445777897618454413360) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 1026927927625547800) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 9372062976718496792620) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315497029) (lf 140754065293380) (lf 7315497029) (lf 7315497029)) (node (lf 16980549845) (lf 792714901499232276) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371454885892) (lf 1116999921649516590) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466995) (lf 9371900862525073948744) (lf 466995) (lf 466995)) (node (lf 6376087579) (lf 6936714436824497684488) (lf 6376087579) (lf 6376087579)) (node (lf 2105473) (lf 129752707727386) (lf 2105473) (lf 2105473))) (node (node (lf 10537312397) (lf 1035953271707844708) (lf 10537312397) (lf 10537312397)) (node (lf 35738221977629) (lf 135798813392904) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 693631311247785996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293461) (lf 5906137130) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113556504708) (lf 9371810766343270563868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 1044933530176258074) (lf 12953559225) (lf 12953559225)) (node (lf 1135037413527748780) (lf 9445732841830971326476) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3359063) (lf 8560289152679581302844) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3309933) (lf 1153049056546455620) (lf 548883)) (node (lf 15637881009) (lf 9150359766565317345310) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821735768226848834) (lf 16576446506) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856946225) (lf 8707601871202370748430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 221195) (lf 85771236016156) (lf 221195) (lf 221195)) (node (lf 131404458762415) (lf 9298185932829023305780) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 15570722920) (lf 14430150867) (lf 14430150867)) (node (lf 9445854497302812360888) (lf 1062930883168206868) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 107214866874426) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 9298185950421209350228) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 8781442887394336833544) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926084087873) (lf 8781442902787499622436) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606218076303) (lf 8412417942723020161048) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 12013633548) (lf 139101174472885) (lf 139101174472885)) (node (lf 13282160193960349040712) (lf 9395585036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 1062977062656868394) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3252619) (lf 9445804931310846591046) (lf 1597587)) (node (lf 1417261) (lf 9298023798844391161900) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 98418102403120) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 8781496933888400261134) (lf 2007219) (lf 2007219))) (node (node (lf 96217938911367) (lf 107212987826206) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703085) (lf 9298059838636526469184) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 1153049059969204328) (lf 52232775721031) (lf 52232775721031)) (node (lf 16846119099) (lf 738675004102967322) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 1515673) (lf 1144037459111051360) (lf 1515673) (lf 1515673)) (node (lf 7181475939) (lf 9127526408) (lf 7181475939) (lf 7181475939)) (node (lf 3195139) (lf 11006574628) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507292) (lf 7896161310237346398232) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 12013649934) (lf 8523358271) (lf 8523358271)) (node (lf 8255266859) (lf 846753701665669132) (lf 8255266859) (lf 8255266859)) (node (lf 3178813) (lf 8781541988576371720240) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074084997) (lf 702645114081869848) (lf 140753058660456) (lf 11074084997)) (node (lf 59926672416781) (lf 9371909854331165917228) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385855844362) (lf 12013207620) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8121131061) (lf 693635712381304852) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 9371972915721065496640) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 8707493781512778776584) (lf 66526426882073) (lf 66526426882073)) (node (lf 70927023726687) (lf 8781496940485470027802) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618172539877081226) (lf 1135023667417153620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 16576307242) (lf 1548349) (lf 1548349)) (node (lf 130307497681061) (lf 6493893502061884063756) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326221) (lf 891809487940616234) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927599370608644) (lf 6862999529118679597084) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1581121) (lf 1112516661242298388) (lf 1581121) (lf 1581121)) (node (lf 110016824868412175078228012) (lf 9395961868) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3211591) (lf 999902477678051388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025444) (lf 7822257252446690033710) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679501) (lf 16577511494) (lf 1679501) (lf 1679501)) (node (lf 16443416757) (lf 1062930883167993876) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 878307492533633076) (lf 99516339626117) (lf 99516339626117)) (node (lf 516119) (lf 9150611991234194735176) (lf 516119) (lf 516119)) (node (lf 14698569883) (lf 792708304429465608) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841345) (lf 8707908122574102265882) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 846763051944411276) (lf 1135032463510175844) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311901) (lf 12013600776) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266394278) (lf 738667307521572876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195163) (lf 129749620391978) (lf 3195163) (lf 3195163))) (node (node (lf 1892519) (lf 9298059818845317169180) (lf 1892519) (lf 1892519)) (node (lf 17248559289) (lf 135800692228132) (lf 17248559289) (lf 17248559289)) (node (lf 69826572574767) (lf 9445795892225754628108) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211615) (lf 1153030364848504900) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1044943972181147718) (lf 1138821)) (node (lf 1044936280432230564) (lf 783720900679024684) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127007083520135) (lf 16576610346) (lf 127007083520135) (lf 127007083520135)) (node (lf 70926084186217) (lf 9529802766) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269899) (lf 1116999920441557020) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 864793390553235514) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 15972810803) (lf 14698569875) (lf 14698569875)) (node (lf 8523849851) (lf 108861583835156) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642887) (lf 900827140743299136) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 9372062998708729348180) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 8707709954294892953608) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358969537) (lf 8560136017098110894116) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10671595673) (lf 774702706307989528) (lf 10671595673) (lf 10671595673)) (node (lf 103915996946589) (lf 1062947927746248716) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638257893) (lf 1071933684510441484) (lf 15638257893) (lf 15638257893)) (node (lf 3309873) (lf 103365904662576) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3449251) (lf 15972810840) (lf 872488965)) (node (lf 59926672416811) (lf 8412616112101741101100) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745161) (lf 11811577904) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023603) (lf 1071934784022282254) (lf 2023603) (lf 2023603))) (node (node (lf 95668115988618) (lf 878297596391964716) (lf 95668115988618) (lf 95668115988618)) (node (lf 106114751783085) (lf 954868681635692608) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 5239505895649074839560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 891797393312661530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738724379) (lf 1035937878545055816) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 1035953266137808996) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772442787) (lf 1152996279988191240) (lf 15772442787) (lf 15772442787)) (node (lf 3326211) (lf 127554355527716) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 9150539907251877609496) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 1044933529370951694) (lf 8523341871) (lf 8523341871)) (node (lf 16040943843) (lf 8781496932788888633356) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 122057602613296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 738671712145571973) (lf 878297595049787416) (lf 9445804944504986124382) (lf 738671712145571973)) (node (lf 59927477723149) (lf 9371954890327439704108) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679499) (lf 122057803939908) (lf 1679499) (lf 1679499)) (node (lf 7852564565) (lf 738671705568083988) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 878304193596047406) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9298276011418640646208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972287513) (lf 78074452492296) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358887615) (lf 1153006175592677402) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33537051025421) (lf 117660831318102) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 135805658841139) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611234) (lf 6051198665889813790732) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3375377) (lf 1071953475719790634) (lf 3375377) (lf 3375377))) (node (node (lf 125906229436579) (lf 7084387479601361141788) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705601592) (lf 135800021139482) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127590605) (lf 1152998479011446796) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342663) (lf 12617187388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 7084387492795500675124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 1466456) (lf 5302181903) (lf 5302181903)) (node (lf 974935) (lf 96766955749396) (lf 974935) (lf 974935))) (node (node (lf 7822230220957885309074) (lf 1008913530995081268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 1135017065582559304) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 9127149576) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743073) (lf 891802890870800420) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10551816850382935736334) (lf 1135033563021803622) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570745373) (lf 1044933528968298504) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841)) (node (lf 3326235) (lf 999907975236206634) (lf 3326235) (lf 3326235))) (node (node (lf 11879637157) (lf 954848890426392604) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 98417297260580) (lf 581699) (lf 581699)) (node (lf 110621361578709332567638062) (lf 7305577264003856629774) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375461) (lf 129749620555844) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 127556637229126) (lf 1138823)) (node (lf 1044936280432214152) (lf 9297969755648862617644) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035937878814244998) (lf 122057803939882) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577380161132323209264) (lf 1152999578522697742) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 774704907278172292) (lf 878296495940796446) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 9298113878533520130106) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 17181892736) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114833147) (lf 1062930883168370708) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 1026938370301657174) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 1044909887320522760) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224555201) (lf 11006410788) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15100797081) (lf 7822284261949826400280) (lf 15100797081) (lf 15100797081)) (node (lf 7084401006900703232156) (lf 806234502782550030) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835899593) (lf 7305703363693911605260) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 999895880608284720) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1153051255569743960) (lf 1409392645)) (node (lf 33538124898317) (lf 7896161321232462676012) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 103366106054716) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 122055320911886) (lf 1859795) (lf 1859795))) (node (node (lf 3288457225) (lf 878307491996762156) (lf 3288457225) (lf 3288457225)) (node (lf 1466419) (lf 8412679173491640680512) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 6493884492663606050824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 792718201376342042) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85232590957989897477251082) (lf 1144024269602144328) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665754) (lf 9372063007504822370404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930430971973) (lf 130851011411976) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 135799618486292) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930661) (lf 1044912086343778316) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 140749300564016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 954846693215076376) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511117) (lf 1116987273641852972) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 129754385449028) (lf 1794187) (lf 1794187)) (node (lf 16712114405) (lf 8191093040436098662420) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801187861) (lf 1026927929101942830) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 8412670170690432434248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426767385) (lf 81372987424776) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881521099734106302) (lf 1044919782925336602) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684861595) (lf 123158389456992) (lf 12684861595) (lf 12684861595)) (node (lf 33539064438813) (lf 806234502379896840) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611172) (lf 666609715228344332) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178773) (lf 1044938474622779434) (lf 3178773) (lf 3178773))) (node (node (lf 15369412773) (lf 8412580074508629049372) (lf 15369412773) (lf 15369412773)) (node (lf 12953575613) (lf 98416626171930) (lf 12953575613) (lf 12953575613)) (node (lf 1135037413930598572) (lf 130851279847436) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244363) (lf 127555966140476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13490004103) (lf 878307490923020316) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060943) (lf 837768494254080052) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101173961) (lf 129754385449048) (lf 15101173961) (lf 15101173961)) (node (lf 2023639) (lf 8191201126827155750932) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 1116999922052169780) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 9372081006510169096264) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 1071931485487185928) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 1044925280483098660) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 14966579355) (lf 138547794247792) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187757) (lf 1112519958971924488) (lf 106115557187757) (lf 106115557187757)) (node (lf 66528037642343) (lf 8560027917512914272268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 129749620555818) (lf 3227941) (lf 3227941))) (node (node (lf 15637733513) (lf 1116978477548830748) (lf 15637733513) (lf 15637733513)) (node (lf 55531042054213) (lf 16577232932) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773485231) (lf 6493947546356924235790) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424615) (lf 15570108484) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286727) (lf 3178861) (lf 1153043558988234820) (lf 286727)) (node (lf 15637880997) (lf 8412490003615593103390) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943859833552900) (lf 1071955128611618852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139654017630382) (lf 738668408778031118) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 900803497552822404) (lf 963877533110681628) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 9298023803242437673012) (lf 97318524477583) (lf 97318524477583)) (node (lf 1835208) (lf 14899142750) (lf 1835208) (lf 1835208)) (node (lf 113643491687329514818043960) (lf 9932668948) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671562903) (lf 963877535123947578) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 9150593983432754987092) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 96766150443016) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926621089889) (lf 792723698934480932) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 14966841503) (lf 1144050657881211000) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021021) (lf 135799081828364) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738633) (lf 76970377691148) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195179) (lf 15972810794) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3424627) (lf 8707908146763358076998) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 40136939708425) (lf 130849266098218) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 103363622961166) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 7822320312737077985344) (lf 62126769446959) (lf 62126769446959)) (node (lf 16376307860) (lf 1062977067421630568) (lf 16376307860) (lf 16376307860)) (node (lf 17114816731) (lf 140747421515796) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893321) (lf 1116999922857476160) (lf 10268893321) (lf 10268893321)) (node (lf 1581241) (lf 1026943867859796064) (lf 1581241) (lf 1581241)) (node (lf 17248821471) (lf 8560181037701221892104) (lf 17248821471) (lf 17248821471)) (node (lf 1157564758855778496) (lf 891802892078989348) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15101075609) (lf 900803495874592792) (lf 15101075609) (lf 15101075609)) (node (lf 9298023808193998979228) (lf 135799216046094) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449976939) (lf 8781442889593360089100) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 108863462883376) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 140752387571806) (lf 4630814725)) (node (lf 59926672416805) (lf 9371900847131911159852) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 1044938474622779443) (lf 876623) (lf 876623)) (node (lf 8389599349) (lf 8560289127390813863950) (lf 8389599349) (lf 8389599349))) (node (node (lf 82814444134824463330082835) (lf 107213927350316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482931) (lf 9371954901322555981888) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 76974940848136) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054703804) (lf 846761398247063578) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043492070650799079562) (lf 116557561593940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 1144052852273938544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 9445804897225986129928) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 9445804912619148918820) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599370608674) (lf 7084324429206577840156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 16577101844) (lf 12819226783) (lf 12819226783)) (node (lf 110016824881924623630630956) (lf 8560181039900245147660) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293509) (lf 8781713125362212110384) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 1035935126880305176) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 9372080991117006307372) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 108863664357446) (lf 5167947789) (lf 5167947789)) (node (lf 16980549813) (lf 81368424202260) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 1135014320159031342) (lf 99516071190675) (lf 99516071190675)) (node (lf 516153) (lf 963880278936961096) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 7305649318299359805448) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841401) (lf 130852219371546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12684861589) (lf 125357412712548) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311925) (lf 891811141637423112) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526599) (lf 6936669403027247153164) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408153) (lf 557098) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 1112516661644951578) (lf 12953559217) (lf 12953559217)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 13288128580) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548899) (lf 3342701) (lf 1153051255569743940) (lf 548899)) (node (lf 15637815433) (lf 9371720695450234617886) (lf 15637815433) (lf 15637815433)) (node (lf 98530627489893313900199942) (lf 108863664209962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926084202601) (lf 9445471634152094990350) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 352267) (lf 107212853608476) (lf 352267) (lf 352267)) (node (lf 131403519221903) (lf 1135006070466281524) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 16577790056) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 1071938082557165588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 1117009263874408532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 846751501300236296) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002361) (lf 846766894463025188) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122606218043535) (lf 7379472332187444281368) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 16577036300) (lf 106115557073053) (lf 106115557073053)) (node (lf 13282196226605860044872) (lf 999876089398771724) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 1071984262045827114) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597603) (lf 3375481) (lf 14898937944) (lf 1597603)) (node (lf 26941055131685) (lf 9371810775139363586092) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 135801497747504) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056439) (lf 9530015758) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 1116999920575774750) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 9371846814931498893376) (lf 7583834161) (lf 7583834161)) (node (lf 48934106488855) (lf 1153057309863182440) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372081034554964132026) (lf 738675007189975066) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828746454143238280) (lf 954873081494143048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2039993) (lf 9298276029010826690656) (lf 2039993) (lf 2039993)) (node (lf 15504023779) (lf 999873890375893000) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 999889283538681892) (lf 3227907) (lf 3227907))) (node (node (lf 123158188507288) (lf 8265096191712208519192) (lf 123158188507288) (lf 123158188507288)) (node (lf 4228341807) (lf 9530433550) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 103363488743436) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 9445624775231123537968) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000375941) (lf 878287699444989976) (lf 130857722298476) (lf 10000375941)) (node (lf 33538124849165) (lf 1008900882047959084) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679555) (lf 16576610372) (lf 1679555) (lf 1679555)) (node (lf 8389566565) (lf 84672327663636) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 1144008872681259052) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1116998268758130752) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 6051171642093026263048) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138711704186634747966) (lf 84668301475866) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 1144030866671910996) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 135802302988339) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081112293) (lf 78074720927756) (lf 134706081112293) (lf 134706081112293)) (node (lf 3162383) (lf 96762929217578) (lf 3162383) (lf 3162383))) (node (node (lf 11611185315) (lf 7084360458003596869660) (lf 11611185315) (lf 11611185315)) (node (lf 70922862567473) (lf 1062947928283119636) (lf 70922862567473) (lf 70922862567473)) (node (lf 110016824881924623227781164) (lf 1044912086343942156) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3227975) (lf 1044938474622844988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 1144021517937393688) (lf 13355901063) (lf 13355901063)) (node (lf 1062946280693858444) (lf 864786793483468846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 1044943977214443590) (lf 15906480269) (lf 15906480269)) (node (lf 991351) (lf 1071938082556952596) (lf 991351) (lf 991351))) (node (node (lf 117110136348821) (lf 900827139937992756) (lf 117110136348821) (lf 117110136348821)) (node (lf 319511) (lf 1035937872975020104) (lf 319511) (lf 319511)) (node (lf 16846119067) (lf 846751500763217928) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808625) (lf 792723697592254500) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1302559) (lf 1144039662764933220) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 9127780360) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076843046387410583718) (lf 6493992581253686394892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 130849266237482) (lf 3244315) (lf 3244315))) (node (node (lf 11745419427) (lf 9371846795140289593372) (lf 11745419427) (lf 11745419427)) (node (lf 17248559281) (lf 98417297096740) (lf 17248559281) (lf 17248559281)) (node (lf 69826438291503) (lf 9445804899425009385484) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277151) (lf 720964) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1062958370959065158) (lf 1204357)) (node (lf 1044931881714614408) (lf 6862999537914772619308) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127008023044231) (lf 417834) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722695729) (lf 1044913185855193102) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 9298023806540972556346) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 15973376110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 9445624759837960749076) (lf 8389615675) (lf 8389615675))) (node (node (lf 7895918115861830975622) (lf 954870336271843392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 1008928926708973726) (lf 8781496930589865377800) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304358772929) (lf 8707709969688055742500) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12953313437) (lf 9150359763266782461976) (lf 12953313437) (lf 12953313437)) (node (lf 139100905971885) (lf 1112518859728715788) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835915977) (lf 1152998479011069964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 8707709976285125509168) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 17180917848) (lf 1409359877)) (node (lf 33538124898341) (lf 900814490990870572) (lf 33538124898341) (lf 33538124898341)) (node (lf 12101532535098123534344) (lf 12013928496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056419) (lf 108861181181966) (lf 2056419) (lf 2056419))) (node (node (lf 783713206178758790) (lf 878300894926897196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460911) (lf 9150539929242110165056) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 5682227753418909384712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224768189) (lf 10335109146) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 50031738707987) (lf 109964249923656) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 9150621013826612281444) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 122054918258696) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 8265105198911463276568) (lf 2886000675) (lf 2886000675)) (node (lf 8523341855) (lf 1112516660839645198) (lf 8523341855) (lf 8523341855)) (node (lf 16846282987) (lf 891789696731480076) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 127555160834096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 878300893584719896) (lf 8781713156148537688168) (lf 1105927)) (node (lf 103915728511141) (lf 1026915280557473836) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 135804584968260) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 7305649324896429572116) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 9372062987713613070400) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 8707502788712033533960) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358756543) (lf 108861986488346) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 806221308240166920) (lf 33539064504365) (lf 33539064504365)) (node (lf 1062977070778040484) (lf 666609713483513868) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490065) (lf 103358656905258) (lf 3490065) (lf 3490065))) (node (node (lf 12148121765) (lf 7379535384781250838556) (lf 12148121765) (lf 12148121765)) (node (lf 11806492703664705601584) (lf 806241100657721370) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 139104127590573) (lf 122055186694156) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490121) (lf 999902477678215228) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899151881) (lf 878300893853155356) (lf 4899151881) (lf 4899151881)) (node (lf 1433647) (lf 7379535397975390371892) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 2023512) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 8560081965106489327636) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 1026927929504596020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 1144024264971518024) (lf 1515687) (lf 1515687)) (node (lf 52232909938719) (lf 999873890375516168) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023743041) (lf 90165859401764) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10671579287) (lf 1144040762276560998) (lf 10671579287) (lf 10671579287)) (node (lf 95507501207548606221221916) (lf 1112516660436992008) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454243941) (lf 738667310608580620) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 1062958370958917674) (lf 3490079) (lf 3490079))) (node (node (lf 11208532105) (lf 9150539909450900865052) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 135800692604964) (lf 1630403) (lf 1630403)) (node (lf 110621361578709332299202606) (lf 666610816082149390) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3391845) (lf 130849266401348) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 129755660517446) (lf 1204359)) (node (lf 32438747504683) (lf 9371756731943835041836) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575395639430) (lf 135804584968234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958515) (lf 792711604306575374) (lf 958515) (lf 958515))) (node (node (lf 918820095354028164) (lf 878297595452440606) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1071961176664227982) (lf 9298167921729048674362) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16376307922) (lf 1044957171353976926) (lf 16376307922) (lf 16376307922)) (node (lf 16980599019) (lf 122055723565076) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028832560988180) (lf 1035935129564659776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 1035945569556414550) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1071931485487398920) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 999889283538518052) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15101075615) (lf 9150449835259330035736) (lf 15101075615) (lf 15101075615)) (node (lf 9298023808194401697964) (lf 78068748468238) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712016101) (lf 96766418878476) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 1044931877553078320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1153052355081388120) (lf 2483134469)) (node (lf 59927477723179) (lf 8412670155297269645356) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638012041) (lf 135802303053884) (lf 15638012041) (lf 15638012041)) (node (lf 1859763) (lf 127552879132686) (lf 1859763) (lf 1859763))) (node (node (lf 3288440841) (lf 900827139401121836) (lf 3288440841) (lf 3288440841)) (node (lf 434227) (lf 9371909865326282195008) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 6936606350433440595976) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975724) (lf 7305703371390492999706) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85232590957988797898440714) (lf 963886881576763476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105016045559963) (lf 1117019159479058534) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971941) (lf 140746616209416) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293449) (lf 8781695104366632828964) (lf 3293449) (lf 3293449))) (node (node (lf 1017911383462019235) (lf 9150611964845915668504) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 806241100255068180) (lf 17114341567) (lf 17114341567)) (node (lf 62129722662957) (lf 1062926485121695756) (lf 62129722662957) (lf 62129722662957)) (node (lf 3178821) (lf 8560289146082511536176) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 1135001672419770412) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 135805524607044) (lf 1925259) (lf 1925259)) (node (lf 16712114389) (lf 8560027921910960783380) (lf 16712114389) (lf 16712114389))) (node (node (lf 83417800140907063963435012) (lf 1035923581135798318) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 954873079682203720) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584173128) (lf 84671522357256) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9445881521099733975230) (lf 1071941381092212762) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 74770213584904) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 1062952873400696874) (lf 3195157) (lf 3195157))) (node (node (lf 15369281669) (lf 864776897878818844) (lf 15369281669) (lf 15369281669)) (node (lf 12953575601) (lf 10335182874) (lf 12953575601) (lf 12953575601)) (node (lf 1067481769849749676) (lf 140746884644876) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3260747) (lf 129754989428796) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10268778629) (lf 900805696709787676) (lf 10268778629) (lf 10268778629)) (node (lf 61026049810447) (lf 9150422829054728552500) (lf 61026049810447) (lf 61026049810447)) (node (lf 15034056904) (lf 135805524607064) (lf 15034056904) (lf 15034056904)) (node (lf 2039929) (lf 8560136008302017871892) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 8265105231896812109908) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 1152996279987814408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 1062939679261016100) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10671546511) (lf 138551552344176) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472891) (lf 806222408020246540) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454243913) (lf 8707601870102859120652) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260709) (lf 130849266401322) (lf 3260709) (lf 3260709))) (node (node (lf 12416589989) (lf 1144000075715706908) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943860034904130) (lf 999897534573559844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140203773452463) (lf 6936669404126758780942) (lf 140203773452463) (lf 140203773452463)) (node (lf 3178857) (lf 15838576708) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p31150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314887809aa3130c3c09582d901e1461e3e0873ca30b1b345a240af8252082c0fc9133015e06a240dc287061d1fc63f8881aa3071b342fa5181851e180a057d13301260f7c15b830f00d202ba8bfc06300ca0c3a8bec5a70be945ee20191798fce17223a0c7b30e8120961788623104a1e7a059c09300d60a440595177863e0ca40785175891e13c28b9c189061d45c6108830ea2a71c948a987268edb20f43b6516f805603da3a2c83d0e8945b60ed8216a0d70b248354cd9817e33628b5cdd702aa3b828adc6a70dbd1e168ad8784868f0b241e18346a16319dc858516988da12128b3c2c9068d45963598e44868b0b241a251638a36139c25cc67d09711ff641a87fca2c31a2418747778fe61dda4edc4cd13b51d7e39e883d0ebd457e39e8078a2bb07ac14b4761905a1d828adc83b0f7d456603090ac816b024c05a515787c60c3c3448728a2ab00b4230513f8a4e44fa36cc6d90a311b1e31486370d8d454e32d86c6a2a31a8c1a2514f87f6190a8a6c3c9052d452e8508806a29304a4043480b82560c3c32084b88f63148c242437990160de440c87b08e9b1ecc3a65147812601840584a098cfa19e428a4a039406104c5044f438a7a15047a1514585fe18fc2b651438b1a100a8a0c7330f8d1dc640c8770a27f1b4c28c513d8a7e3c6a89dc16701e50f8e1f183ed061d44e62278455226f0b341658030a0e741cc2e547958fe21e5289ad06d083944ce0bf8183061d437e234803d013641cc2e4480d8fe220324c1c10f096d25e633c83c521bd1b7e33c86de9243248449289830e0625e2898c5290e5144be2338541211d44b604a809305f20bd40c947e38fc61132895c3bf07e11a3e33b868ea2530e2407850b58cee42d2893c0b91a0d449605c8d0aa24714a42425121833e121288fc1a50909210e14a81f30c0120be4178842a10f19dc843511d8662421a88dc42109050cf6160813306794466160833ca22f168c24151158cee0cbc346511389ca05c409d47c1907a1f02888c4550909443e09d910d8ed61d0a85ac5a3216921063a687b30f911eee3dd87bd10811e8e42287a2a21707ac14a88cf85ea0852464c3c7052922ee46788bb0de62322884c1ed0add441e3da83d0a20b02640998d52a1fb0eec87e51038a96190a880c0db1d15208e33b832f104543fe06b87678ece0b5287ec1eb056e0a5287dc6770b3e1a3287cc677104543de0f5829ea1eb18e436147e58792180a244c66f0c961224343882f0fc943ce33382e285ab0afc16a497d8cf21a7436d487b90f61c244464929858e0e3418f866705c120be422882e924324a437f86fb124124a64be8709125143c616486a9069543be14a82f707e11ede3db8833906a20ca876c6630d850a16054828482430484875c737106d43a63cc8830a1cf18dc35f50e58cce1b0a39cc7390f75438e33b8661064a1a323b3c11f0f321d9a870c52f0add1e6641f8798a1bf1aa436f47f9908a1fe2411c65b0d1920864118820a1bb18ec18750db8d3a1afc86cc25f0d851da608b830e8e6f1cdc3b450d7859219e4354864285bf0b1c16f42e3858e0b8a7a9d0d51ea6094c6c150d5847208ec6d24f4984aa3d2219dc2c10675434e7858d6f1ddf090477750d18d3a1b7214dc23919f50a6614c83030535433e07087638f8a1b2640c876285bb0b1c16e46c58d92189c36250cd8cee19744d7434385920d0a863c677218d432e33286c6936f19dc4db455d8cf607c4299856c8aaf155c314855ca19312746fc50c7865e197c34850c5958e2cb43848b30a1870bd41818218a1832b3c5a186ed168942fe38b83bf0dbd42f60289070a17704bc401c165009f0244027809e8b1b1f1c2c687338e66200a85cc09104ce11bc02880a08fcf20243e1c82d0f851a4e19586928f271f0441e87e6850b0a141788793106a1e8220ec3f7083942de33b90b5865e1a4a859c53d137b185459c49b5936a0c1437044a7864e0cb40d744a1894218ac25349bb8c4e18e424f425984b202824dac679096e18e436d421d83da15c210bc21705ee08724d7c32f0d2112fe4d789b5137612fc4de50b186621a4a4dbc3310d2126be85789b7098226ba857c4c5099e26b2856c093016542ae292851aa15307cc297856c8d17197434550a78226144c1e584b70c721b7a852c093016202cc0438113078e0cb483650a38c2e4262838c09120e108960478224a14320ec3c2509f8332121284ec5750881426e1f984650a7a00ec201509988ca14f42e4509787e61514201509587e611942a2804708051e2e399878aa12716bc230509188d61212847c04707e6100c0e5908d8f8e1e063f88780a11716bc2ef4787907a1e1a83ad0750f0d42262d5827b0449421e32d868e904b20fc41247cb90761f2a842c77b107a1cf2841c60d0b9142062d485c88f3b0bc43cb88450f3940662139018a0ff11b4241507d8f0a20ec3a1507b88d6120a837c3cb0d3a41ba83cc25b0bbd1d3e41d874ea0ef049c187476b90761daa83ac83d0ea141ce40687f10e9541c623680a08efb1d1c258c82d0ef9122624484b0a0df19e428787110dbd41b633d81ed061d41ae1e286a9068d41a60e981df0061419e33c85ff20cb07cc2b950638aee15ec579506183da15b282fc1ed0b36104c2b7505d821612da82dc20d03f60c3a0ecc52b0ac5073e0e781d90061) (ReplayFast.packedGroup 6 0x1edc1e951e98bca177c34f91e8a4a3022411c81b501361cbc3a3524f830a02c2926c63d0b71492e13b80b4a49306d4008480f823603823c1c783101d491e0da81c8a48b053c0d851b3818a46ca84bc0470f0a425a8bdc3f30a7a185c8bd509788ca425a921c5af0c0948c63359230a4830324187523f8c2e463291ec08d0b521f8c3ba878d245148ee84681c8a14708d485151d788e6475a0c7c18f016148a6914813aa47320343cf5237808e151420352358b521d6a919c7cf0fb148c60f082dea45f16a43d0522d8b5208d4112522b8b520892415c067105548a60058224a44f0c5c341522588ca1002911c7350f92100a910c3c30295487e13080a0a43b1fa43e851cf84fe41d23b6c76d239d486e2568ae6a4331f3c3b75217822612ea841c5a721054856200879309c145c60fe9170a14716a4851482b883620ac20e481b8162206c85651eba3d6026a148c29105260c3a40dc3c71035484e24984b8a42311840a586ab0689483e0ea8030a41b139409d520b8b560892889c473222545ce0c59172a4130534903c3c50d520d12902c3f72125480e038830ea403169c2f585c8904b012404f43398f161cc219bc337067220928ffc46f04c2028a8fec7610edd03ee33080faa3f705c441351f9895a47b28fbc0f10cda03ca8fac185228d47ce05991f1a266451a8f7c32105bd47b62398561081947ae4208402a3d316c432151858d0246128f3c0cb23cb03c4079866d05bd478e06281511031478613b855f0c05477e11c884aa3bb1ccc2c851db895a103a425c5ab036a212a8ecc02501e5475e2d587a08fdb1e843f651d58ada18f425b51ab88e646aa07dc3250d1d03d607d801701e91fee27686428fd726d40c1817f20b515263fd87eb0a91474e0bc918ea3a30f043de519f82a2467a83cc5af20f1473e3f684fea39b127420051cb884a470a8e4c0070821471e0c191c582fe20ea8e1c541080547063948727237f1a7437151bd878a1aa437151038a9e440a8ddd133016202d4034828b061d46e60588069061d46de24684b6a36b0fcc02d84270e6a1f242004221844204fa8d9c4e50fc61dd409d5077825a41da8d8c40f235e10028d5c541084a46aa8d7c7cb0f7d46b62a08433080546ae20185610f7e1f2c20851a98aa2177a8d3c4ff0fde1f428d2c6650d851cee3e5873aa347019c04345158da614528d0c10d022200c28cfc0c5027541d60559075044946760da82248833159420c519b80ce00c28ccc787011616a413c87a1001e08928cbc0f901e619ac0f0832305bd465600980b08f671ecc112519384fe06d42a28225229617223d9c78d0fc51b4636887b3108d46461f781aea31f056485751898c7212e2425c27f044906ee0dd80308f571eac425484582b221128a8c0532311450e062813ea2271584208510f8822437e2f990d58fe21f4a857c0cb028d429614790aca11313944135063824604ac18749b5851e02d2422c0cb01e520fe0028140907b159420e483b83f2082c187483580da02c2416c3f3228520ae03090a49017042c40548298112437a413c03d221d12262608488903302348894811845e43523fbc6791369096604882588ce7136c8574223811e088a114c08f0451076633981d88ac719cc2b1440187e61002115c08f0455089e04782268fe7023c844440587e61012203c3f3080d0ffe1f983fe88070fcc20146858cde1a12341c66f0d051a1e33786868da319c436846cf8ce21b3a0a0c08d028104e60468138827f023409f413d811a04f2206c3f5081910461fa84108fb715e4831413b811a04ea169c2bf05a502ae04580aa881f0fd4207409b8112026a3dec2c922a11cb63de872c8f571ef43d547b3906a1f6a178c83505e11cd63d987348f1b1ecc3c647838f661e0a3bac7b30ee91d4e3d987528f4320f43d04011907a00423bdc83d0ef5031e3f980c68faf1fcc3eb47578fe61d5a3f5c83f0fed1e9641f87a48f1f21143c747e990321fa2397c82d0e5d1f3e41687ce8eb720ec3ad472b90761caa3f0c83b10211f7e41d87ea8c4720ac31147dd9052188a3edc8270c4511363ef844c8fb31f7422647a18fb611323cfc7e108991d6e3ec844c85e31e8417847598f3e0bc2063c759018d1cb63ad80c680231cb400847358e6a0042398c73100211cbe39780108e571cac008518d87e610cc29e803b22f711948bd514582b6027c2288146a23b19dc88e51098cf644224c1c4931305434633c90d0a1f70cbc87d50e18cf6438285fc679217d429e33c90a68d1719dc34546938cee1a4a4d7c677135d42a633d90a8843b19ec10e4149812a05220a2c0950289052e04a814a829b02540a6509b8866426a20fc3f7083d10661fb8418816f024c05b46db8cf21b6a1a5c2c906950d2616483488dc719e437146dd8cf21b720a3c095028d125e1fc84968147024405140a58122029204ec09101391a4633b86908d1b19dc34646e18cf21b82069c2cd01a50b8616382e08adf19ec2b750658cf641922b9c67b0ae515ae33d856aa0c319ec830456d8cf615b22b8c67b0ae1106e1fb841a8a6f0fec29b41bf859606fa82fc67d20bd02c604980b081430244050409f8122027a82ec67d20b912d633e84b4897b19f425e44b78cfa12da25dc67d097518d631a9144a19b167c866518b8bea140440b87ef90321fba887c08902a2)) (q (ReplayFast.packedGroup 6 0x4df69bc8b6aa6f702ec61a5379887641ea9bbc2390f654dd63358554908b012c09488448fcb1f9430053738f7e100a602cc2704723012857c0cb029642bc1e180cf10754dc622585cca6df057419f817b02894db61bf838703514dae09a80e0a6d305f4275815d028d4d9e13480a0a6cb16bc30153638ac217ca9b0d19f093a1dbc3e192e2a293012c8a4535f893a48da9aed14722b24d6e1e38296a6b30cc434753578f82204a416c56110594d562588788a29f0fe48a753538cbe44522dbc6030c0e0f2c2db93518a1e1b7a91dd23b08054d3e0ce8086a69b10b4889534b8b4e18242e453498346121a874c38523a11eae1d9869b06761eac36742d385a643a49135195a32a4a8a9a3c0cb028906ee1fb80710375476e23891da8bfb17f423043d58d2a1ad41ea41d983d217ac0ec534588be024c4218298a687044c0c9534181fe047a99fc3c10529179632f85e48f77194c16a46b58f761ad2843c32f210d0b4e32682d2a67b199c16f533b8e360cac84350dba1b6180299cc2411c094cde1e486e0a66b0e84999c3c106954cc61cb86c4a65f0f04302532da1421dac11382230896002c09f532b82aa055c72652658c8e4992994c3c924c14c9e21c883ca64719849915325864a0b82991c3250d214c86192866105bd4c7e0da81c490f721ec448512f847244ba679c20119e54c7631b8554a637090498cc46901354c5e3e187d8a62b02e471d512b87ee0fe4964471586561c54895514582f24514989c01f01614c460da87f2a61f01b4018530d80a2098c050530b80a24a8a937c5ab24dd4c260b780b4a60f01b441a841b02de12a427f44818a4a1202982c5ab036a08e42f9881d04494c0e02e9112a603116401852ff851e499a97ec24f01353f467b68dbf047a3f4297dc0cb231e13b497cd1f7093e03ca97bc0210aba107286fc47321be104297ac5f3103b1e3440e52f38876019c20e475f84723db206fc0790ebe037a39dc73b00f14bc60249070a5df1dcc0bbc78b0451033e0678177028d4bb619082dca5d705a404e52e980da20f292ac5530a9a190a8c5c0b1215a05bc13b918aa2ab066441a46d188a2495234cc09509de0d048aa44f98b5248fa1dbc699076e13e4368444d811a16a411f8335089a1e7c3b8878b027e002c93e52e788de09a405152e588564b9212cc46d04b14b9602d84ad234e103a925c76b214204f4111816f24954b8e233804108014aa625492a88823016c20852e18876120a96fc3bb052d4b7605881af00d201ac1f152db822612da96cc45109014b5e0c28834a5ab1f0c1ff52d388da2092901c06f24054b4636685f0a59f1a042178ae0a59b11cc207516f80a645bc0f252cb80da106a964c10b097145568aa814aa52b11d494a51f18c5a18948f852c7800e0712960c2b321594ac633286bea21b143c719c3cb0dc1381e7198e071c1614f47064e339c6615042a28e489c6738cc29f8e30943319bc18e80fd05e1271625b84be86df0da41b7835d14e9270e4e2835313860d3c4e34353938a0d4c1ac8a189b33096c9314a45946e28d42c18a389443443404d4a1d896e107a4e2c9c5142e0d945104a1b94364b049584a1b9436173c6cc823f1b05286e78b8da48cb3196452286531435196632c8651143935b69628d6d258e35fc11b8d92a58f08f41278efe9adb4b14128823f04aa35b2962d2c5145a28741a78a22a58b4b14510835b14314b161aa8367142d4b0e56f8ae30b8228c27f4c24b046a091c7784f499fea405c2138d328b9f09047a44109886210ac7f441058212041401845c78b8e11142e752c1849a3c5a95fc2d103994af6420809aa577100c846d08d03994ae602c805d1985459e08780308287050c8b381ae9f2f159c20f4f0584aa094c7824f179e2e3e5c1278f0a9e2f09241228f16a5634ac46d982431afd04360868030a56f35f42a28de6a56b0bcc34852b380ba11d40554a9986e60d6454c52b1849a091c1258d70a44f193491348339066207a957c45b255b19ec33c86009a07017402c8d02963701bc20e4b0780a603c2582c0c901e12bfe29e853f17dd12fe25f8673098f2bfc26384c3160d2bfe58284d1163519ce26b8673099a2bfa955c59321c1490602980f501e60b1c92052a982de145a953c067083548be047922ea54b017420852a388da027a950c049243d49660a59259028d14063668500a53f0cb410c507388d241cc04d529d87ce0aea94dc187030220ea94cc46b0bbd4a5e256929580ba103a949c19d090d4a46275817d0a2d4a3e2368802a51b1494243528b866a1f8c3c68226a5131d0c04d528782560fac0d852858252012c1ef83e707d64794064883aa50705e4058528182f2451a93fc2d701e149f62d48228a4f700ec21891cca43f11bc90f527980c242922f2c5a3135d17762ee84530bc91a860f9856c83df00c489b81ef061d1a7e34f86a108c149de1da86cea4eb15e40ec5273802600840f24293852649c60c180b4a4df09ec113443d887a019c41e526d8e4e1c9432d89aea4d71a7438886bea4d3193434351678772459a933c06d21590f5637683ad07a9050e0a18346a4cb1bfc18d86850f6e0f52931c5af0bc1498634e86de88ff11ac23f525f87961b8a92ec49723d109660288258a4b716bc2ed5221a44242ba92cc3c30f79495e0c281aea4ab116c2ef52538d06) (ReplayFast.packedGroup 6 0x5860658161160d0b1604682c4988f151412385c8988720d49ad9266986b09ec2f94c17809a09ba602ce5f1cae396472e91f91cc52fe60498061009a44da5f4c06100da11020f1c1e3241d2f7e16382cb03c92ece83284390ad9063e034818e8a3b19e433e81850a392e7e16d8b9e975733f411e8d16973f059c5b5c3e7074d2d7e228845b0bc12d560298b5524e607940fa81ff16420b2c5cd4b55858e0b648dd830916a701ac40d4b5180da20d40bf881a969f19ec33e806d083d2d360ab849d1083026c420840094f329e478c823d1e012c861458183016d29fe82e864120ed29ee1f383ef1fc529e612782391ec1288673481571eb520ae5e2849d18e91fee2a087b9836a48ea3b8c67b083d0436933828b106a49e4030820f04160434041841d083618d4089906c821b082c107926705160a1c41a83f724f20184049913710562d2c20f867b0aba0432310c1b524150ce667c823d1a250b16272875a857b016c9c24141859a0b240a540c18ee20af405f81410182099415e80bf0c42305c5fc912f0587108483d42bd818208b416282bd058601041f98089186a2d4412d907b182e2fe4210912f191618843f58439192a31a49c6805b06711dc69bd8baa81834dec0608baa8e931b342568b2082832dac05f874923ea451c0b78771058a0b04233804118862f7c641824909ca28840a04771817e1ee43a4d28116d503060608c35017e1fec16282c116d62f7c8fa914722b2320c0b7827709ca05043b987710f161d2453c84670082026c1198c1694f30b0416180990446305a3fdc0c1186a02fc16282c1058601041f9808902f24a0405a80b116be09dc02b82330672088a3dccc4302aa2f7a35ac0cb00a60b6c07c462199164bec5b5461f89de1fea175c061229103069bd80c117550b96235907b0b42422a115c185016904462b090de81830af45a987b901820aec19382c5057a0b0c02083f3011202d485683bd0222015c035830f0e5e2d345aa41dd8cd60b7a060c04108ce030411582bd16a629e429c90a905160a1c3dc82a105820afc04482b714f607fc0ee82e50f7a285c04c89cd212206645a742e585ca1884175861f057a0b0415f85bb14fe2a0453e8a1714ea0dac38186b507a129fe602834494f70b0415f8219184e0c84197834514fa285c53f8a7b17d215f46234a798f7208ac060828b0bba1ef414382bd14f207fc5cd86250c5e424429486c294f30b0415f821906420cbc53e8a1714fe29e45f48583188d1ee694e804108ce030411582bd16a62ecc29c90a905160a1c04482b70f7207740ff91830d7242445cf8b4ea307460c602c62f17351ee616082bf04320c841968c2723061aec86891b9142e1ee460251b9a3060e1c9b68b9f0361460e1d3839f02ba0d2a613c6270c6e15625d9c5dd0d720a2c14382bd16a608ac06082b708d641ec84885df0b6241845d981ff088201b441a8b4b083d2ece10c8321088220d45cfc17903320d2c1ce4b9ba26646e25aac2bd16aa44ca5a9c28f0b5e46048528605057602d408883cb064e41b25a7c2c505860fcc83d80b10842015c9114b4b8cfa044c187422b84062d2c15e8b5304560aec05a820d03f60af41de817f02f244cc1a18b9a84572d2c15e8b5301260b1416082c308ce01041f9808904ee0a2c5cf883508d641ec84885250162108429486e10046015c397872b0f121efc20185390bba177c3de869f0b4a16c4361822b20ca199c3dc8c26969b1e245a69381169d2e7e14582bd16a605fc0bc834320b62e6e5aa82bd041a416c83686250cf20b7c3dc4b4b969602d45a58203057a2d4c16082c3057e010413b828b17352d2e94e8203057a2d4c16082c3057e010413b828b02fe2d2c82d4b9b97362d2e5a68b55169616ac115823926aa07125cdd05b00d202c25a9c28f0b5e4ab48528605016a04441e5905a81834dec060907b084210fc5d98b9f225e08045cd4b4188ee460a549c42508052a0e2b0860f0d9a2d02060c061215a0a1c13b80b1078e4bec060927905820b0c233804108d641ec242842108764e442b88c170b5608ac3c487c3080614e42ee87bd20de1ee4100820b26791ee616082bf150629f42f48a7a821b0184049883b010604323abc6630ab1030697d807505424dec17282eb069a0f9c06082bb040207e4105875705161ee41e89147057a0b040bc91330c4a18bc3188b53069615645494b53969615045a95391a4f23252897c2c3057e44ba97dc43f20f548ee023923a87ab1bb41ea52e582b24bea95fc043257d494601f9250a36b00ec8da5199846a46621b7c47125c90d4e1b78352a3f713948fd51d7811e475a8d5c0472355202e33e880aa6bf11949af42d3862e0b4a9c7c46d22454a5e23a929689f308d427c4109886a0422782c24d1e09173e12685ce8ce7046433951cb808e472a8d6c039235946a612d91a8818f0b14063472d858a1cb29b3c46f26cd07662bb81d8a54b11d4952537d88da028a91bc465246d49a618b9268a2f311948bc8402a23b1c6488e49838cfa260a87dc65d21f54dee9bd80b916d6119c02080b9041e0fcc04582c50586322c9be805d0e5608043df91cb17f14e3616082c3271716ac114538987ee11829c0c5ab27012fa611e824f17d14e1e2108486a70b10948895383887241ea9c0c2c1058608f4114537da6fa31a29bfc5252121))) (q (q (ReplayFast.packedGroup 6 0x35b47ae54058082119c707940b2802100ca0687c7101a5012a06c04108ce100c3e3880d1cc6412c30a85c70d663f82a05ce0f0082119ca0084030f8e1e04a058f3b248e3e22a05c04108ce500420187c70e66203470783e70b76155ca0394098c2a171c56486ff0b21501e020846708061f1c3c08f35248e3e0aa02d04d278e414aa01c5a91f0d50062a28ef18a7a3cd2707c25304820954778824104a616ec2ab8e0f01323cd478181670c2a27e2707c53d04a63cd2673d3390b76041c02084671c0e100c3e3880d0f02339c7075165a80245947f154018d66389a707d3e32802185470792471c39500670592471c2d4f8e9f185c8a7ff04a415c81b0a7fb0b5c18753dd8056006407c5339a7ba4ce4107820304a64fca9fdc2c705920e7299cd3dd04064ce29fcc1571d4d4fde78c8f86a7eb114424153398082083c9fa8545212a02e43e3878126714fd610793f3817233a29f8c4671cb6473479653ed817234fa9f5d2971a6d45460659150969b01042338b4ca7bb080c67393dc8217149408553dd840601047048e1506f3151484a83790f8d172e30585ca9cc7182c73153d582ae026a5bdc6b302aa41ca083d3dd020e2dec1f7804108ce14a49ed843b27aa4fac11682530482080415d808504ee46440b78f350a7a100c3df874f25663bd29f5c3ef0a524f6c020846727da14f420187c90e9a026c0a793eaa7db08049ed8529010a4fb29f7c6770cf21c9a9f6c3ef0082119c0d8814f01361d1c3e190951e694f5608393d504a609041008e04a7ab2dec2dd804108ce4f5470384030f921d3404d814f020e14a41f793db27d702140d853d58402041a678d0770361041e5bd93d5020e4f7405c8cf10082119c69c853d08061f1c3c08ce92673491c67a4107a7ba2dec9ea93df020e090405c8cf4820f14a429e804108ce100c3e4874d0f8e20341f780b90136053c0d881ad020e4ce49f585a71a794fae84c86091a794ce629483ef19ea2db45b885a90b9a1ac4394872506624ce29f4c0b919f14f7e05c8d38a7ab4f7c67383ef16f64f749ef804108ce16ec70384030f921d343a085290136053c0d881190082119c70493d519a94f7e9ef93e584823852085c181090a06bc228810b0a2d4f7e9ef93e519aa390c9f3c5a70c1246329f2cb7b1c7d4f7e9ee8b7b0082119c71f853d08061f243a6809b27be17349f1c5a91c294f7e0a786b127bd4f8612b8b9ea7bf0fbc5d68bb10a5206c40d687290e4a0cc408393398daa34be0fa830e99cf094c99c4b7b96f62df621f93da96f7080c69793df19e24f749ed8ce707de01042338ce90a8a42543e387bf0f9220343a787cb0e9a026c0a78529036206b49f0816f020e4a94959920116f62df42d1905b07961c9a9f0c4391a45339e6738cf184a609046704ce7a7ba4f6c29483ef0082119c6738ce90a8a42543e387bf0f921e043a787cb0e9a491c952809b0abe053c0d881ad02de041c95982770c0e07ec10686790daa2d841874ce78082339c2a290950f8e1e04923843919e1339e21c8ce6a7bf34bc66a53dd88424f6e2948486a7b31ef49038724a7af46bc91253d5a732482a9cfd39f0f7d4a2619a8155265a4a22697c0b91a5e094c9ea4d2f8a52121c2108d2f212a4f561018e08a7a7113c2424d2f8a52121c21c8e370a520fbc02084670f921d3404d814f036204643a084870842016c03c4d259a5e108c69253d19a5a108c691416185b605827a7c2411e9d4f3e0a893bd251107be0308205009a47d41fb8b4f17f207ba9e6c33526594f2e10291f2a79340e42a08f30a78f169c3049098a78b14f49e24a9388ce010429e8a92a78b119c0208609084a20b2776c47105893aae16380f6987707cc2b8482f905e1b3a5ebceab02a23bb25dfcc3b17ae42245df4eef84a63bba9e1c7c323713d361208f4ca78309141198efe84c7014413153bf80da10749dbd26703e6310a8a2d3b722894ef623b82c4a39b01148e653bb819a127a98bc5a7262d4ee608d91baa76f004c94153b58162007c078831f03514ece16c80f4a76309dc84b52eb9f6e3e9c2b08fba84c7098c97553af858a1efa28dc67d0cf2146a9d6ce5f1f011ee62a0822f0f714eae0bf9170a75313943d08812a46b023c91a5317a62e42529d3c71321a14e96256893e83df024c1fb9267106a060c89981ef03e64e8e4c1841ea7430eec1f845cd88ca100c3f385cca73f1f2c9cec05b23b54e6e3e19224a733001c03c53978b4e11cc3ad53958b4e11cc3d05393877e1b829c8c6ab06914e362b4841ea703054c8a1537b872e03d2125c3cf04954db6022917a8b97169c2e5535b81f200ac0f245498a5615242b153138b4e18348e152238f163c6272bce570f8d425e84b8f18a42b151472b4e5f8c2e397a907c7c7101a171a8d9c08d2365482e2a2923aa387011c2a2824722f146ee022849d242930d62b08c34a373011c8e1519d8096049406480f2960f03245835183840a07dc187517d8b520b128a5c00723b544be083830ea2330f0c1d050a98f96444a840c6cb22f93c662d4823b2339397e29e85a9046a397c00191789cc7169c8bc4e5fa146452c9164e5d87820a5a61ac5ab1869395e1238378831b0634989814c9a2f260c0184c8b846a42021bcc781248d092e12586190d660de42e54c83848e16a4623914b233931a688c87a50eb1) (ReplayFast.packedGroup 6 0x404c714840322f21f1c3e485a9101a1d342e3809b029e2c9e3598f8f0dca3d841f38b26a0270104a008e629e83404c7a0860b1de1404e12082530082119c809853d08061efc77887cb19c20af477a501384a6339c79a4f418482094c673802b25ae499c7788ce11df63bf413b85a716824d5c84d4f019dea4f1477e4ef184a609047804d259a4a10c4213901298032ffc6008b9a99e710e46794d438a8a1732673c02b19ce10841078cf31a6b4f442188427202133ce2438525169e20d4965818302fe12dc320905a99cf080c372802b19ce16de14789b519e6114c24184850b3616da679c28f04560a4c9568d430c09339e015820f19ce01047788545212a398c3e387bf206a34f43c587cb1a6a41149ce902119e6499a778c02b041e3ce467485a70c163cb479c86e508ce02241f98ef11e6611dc36685211e823ca49ce84ad0f9a4ee43d08e5b09c613948e98eb09e8310e496587f715ed3bc65fd8bfd0456063c145905a9a871fac31d86de9a6b08ac679c27727ed339e1018ce6868f1f048e64107820e10bc2198d34820f350c218903a805733cc1a3802b020e3bc2781c5450a7a3d02778d04d085e40da695cef11a6a108c6954ef18862406270ed0370846408a679c02b068e041c81b8431041e34fa1a3c02b19e642cc1a34cf98f32441a1a3ccf30056108484c8483280216ec2ab84870a4a147c22993f5068e041c2338f031a4e34c47788067216e452420d84a1095233e430a90311c7e4104750847926be12743df8e1d16161f7c37786fb26e213f267cc98314ae2ce458484d31c763a6481791fb05663b6c67c8604a13300ac67990992167349c1008ef09a6334c42178425202134c681884232039349e2198431206134868598d27085e10946904d27a16634c42118d26a16710cc21884272029426667983470056108408384870a4a16ec2ab84671e06426485b85450b4e182c59c85c9100e38743f084d31c7640c4817847b0b024b4284cd04b085e40d2781cf35085e3cb2778cd39085e34b2714c5450a7a3cfa70ec04108ce20243e192371de2101a679c203005610842438525020e33cc70e8483041e114c9e88b1b8aca106458d86010fca12dc31c86de9c3b38742d394029c3b38747148cf3068e119c1078d3d19d2182c8c94e2999e6083c66a4e1d99e6083c67a4cff874643cc1ce4cf399e600aa67cd0a712f20532679c43126290d1e015825304820d1c217843319e63bda00cc02100310d1e1208253005633fc1a38f35040233e200cc019010d33fe67f820f0406338267fc43104063bda510c0b91c511ad631c86be868f10c47bd41b381723382015c1070082119c01586b5068e06cc29e84030f921d3404d906d0082119c29e84030f921d3404d861522f216a451043478d6a0d1c083804108ce0f9c12b81b30a7a100c3e3880d0e66387405c820119fe185469f4cff8a7a45e42e38a290b2216a437f8cfe9c3b010423381b30a7a100c3e3880d0d6a041c9f186151c89384630a909883670d1c10081b2960f483c20141b3836602e499c8d388d6b0d1c9f280b90402090467a402b868e4ce408386b5005602e458382011a7d2c1e0208467160e14f420187c90e9a026c0a787c7101a18542e485c70b521ac43598f5b04ae0b6c5b54e0f8c66127a5d1c4d70d0d2c1e10093de80571ad4083804108ce00ac0d9853d08061f1c4068e450c2a17242e385a90d6638420d9d3391c7d00ae35a83472672041c020846707ce095c0b382db16d60e7435883330056385c29e84030f8e20342e386151c3900ae02985a90b9a14e40f2802b036603e4114849927361e2235ac3470482095458386b50172080467746b5960e08b41a381070b760f9c0b382db16d60e743518ba31c1e0aec14686bf0696199435a4e0f88ce14f411682db02ce2dac358804108061f1c40685c5048202e41008cfc97472c1c1208347267208049f44b0784aa0904708804108ce4ce41a382411c2e14f420187c7101a08b402981070b760f9c0b382db16d60e7435886a30592171470d8ba303fe0aec0fa828d0d7e0c3c83180c923ed17162d386090b892a2e8318b07061d0d1e99c81070b7601042338557068e339ca0084030f921d3404d8e0f1e060f9c1f582dd20da010423384030f921d3404d87c7101a18542e38a8b0d6639ec06e84a116113c0e707804108ce339ca0084030f921d3404d87c70e6620342dd85571e065024836d3f91fc53c0e67394011c1e010423384030f921d3404d814f0f8e1e0440685bb0aae3c0c9238f89164f18542e38ac90d621c1437f86ed164e42cc59d852521c625e41d04f038082119c20187c7101a3cec30a85c90b523be2707cce72802501a673c24104a63be2622c2411e050d1e083933919ce01042338e0f2816500420187c901721d3404d814f068e3f8c0aa8d3f1dd204a4025820b23cd0d1e083933919ce501402084671c1e502ca0084030f921d3404d814f0f8e203405c834720da18542e485c70b4a1acc9568d11188a4a12836c3eb07be053c69c81290096479416680c9250a41b415b86078cf2181a1a3c107267201042338e0f2802100c3e38733101a16ec2ab9409020e4ce4673804108ce383ca05940108061f243a6809b029e1f1c3c080b90b76025c79a92470d8a07341678d390252012c0d480f501e226ec065834704e6)) (q (ReplayFast.packedGroup 6 0x30ae75d82391d6528865108d12985300ac6a080b91c912fb670682391c31140623d84e502e214025aac3bf0c0929ee21f8482831b0a240c649b7859a3aaa38cc5a91c211ade316868e831b0a3418741118872120a083c51f090d02b638c80fa8057044421080ad0056041c08693db1c39041e0c68111084202b49ed8106831b083c0c643798a8a3c649aa9246831b044421093db005604440568cf31a550446015811122b20444100802b050e09dc0c6811100c22c8493c86b714f60de235bc18d0056044493c825304823bc40868f008b9b094c62245b782ba06a20c6c20f022300ac088828f01660a4c933822b031a1f8422986030c0a15bc31b89b70dbd063601581110b6e4f6c891859b08a64602088c0ad0056010423385cd0222499c11590ad016a01ac0c1818d0d6e100c29e8e29195232ac5bd46b78f7e1f2c35b89b788824f6a35bcd47205a41549ce903e831b02d40c190ad00d208ac6158cb11966416a088c02b0b9a044413b8287051606341bc86b707de14a49f781ff192e2e6a35bc1110b9a09dc0158287051606341bc80ad196232cc5bd4379805602b402084671c52100c3e387c90f161d3404d814f06f20fbc29493ef035a06c40c291c1066226dc3168b9a86f33d1c78c8f90831b080c015828b0b9a04440568041012e33cc61483ef0a521214228837927b206345f643798056010405681110b9a30a4294848508a20fbc679828b050e3e1c1bc8c0716aa1ada614cf4706f23e422e6c111015a00ac2dd8041182217341158c29215a02d40358183195a32bc0ff8c71164e14a412b93ef173618ec92f9152995f00ac05680410222304461485cd016a42b40358cad030608ac10c832f195e14a48e04caf808230448264cad87de0fac638ccad195e44ca614c02b0b9a08ac05a81831856080c6144c2b87de4f6c29485a3238130a608880ad08ce3cec90581b51f1117360208111182202b4015828b0b9a41349ed84410a520fbc01592d7135f470493689af0c4e1b8a53dc04118223cd453d8f829823169c29e860922f1202e27884608b9b080c2e6418d85160a1c0c29257031a145c0d6880b02d92f7e1a281448b9b00ac145828704ee169c08880ad0082119c6088545212a29ec2e687c90d621d3404d814f1f120fbc29493ef0e4a1ca40d68689030a2f7c8994c1199e63cec1f78529090a11445aa8bec8d6f4fbc5cd82f90d12455c39386b70dc52fb61f7852927de4f6c1458287041a168c5cd872717bf18ec3714b5585160a1c0208467030a495c28b81ad1016053c95e93f094f742543c2c7850c410446056822d0482044453d8b271f2129ee120802b050e0a2c7788c2b18522dea088c255045a02b40888a7a964f0fbc15d4a7b94f60aea088c5a70482094c015804108ce09dc143828b164e2d540888bdf0a7a182420187c70fe22fb4239936297db30446078b7a97bf30846118b7b83fe2e6a088c5a71dfa338477a860902212d560158b270b4e0904129804108ce0fcc96b883502f22d5429e84030f7e2dec5ef8477058a3ada5efcb4f25ae30747c54b7b9df64ef47564b55969e3bf46108f8a964f00ac14582870482094c106820317d62fb45cd40ad8056339c0568b55051e49e45934b5580562d540568ce7021a34c25aac02b015a339c593802b015a10846738d21050e4b5c41a806d259610740bf91d4964f499c69045c789ca4d82056c0ad040200ac056915904ee4a0493c91f519ce16ec020846707e6155c5aa90131c52100c3e387c9101a1e2c3a6809b029e2dec30a91790b8e16a45934b7b9e7e3c647c74b558112094c1208ef11df63ab42d3860b1ec102b60158ce70dca02b414780b30526499c11587e108a6180c302856f0c6e1b7a3f0c441090502b60208cf7015a1f8429e8615280645e23f0cce72095172e0ac9150815b33dc7a0802b19ce01042d3860b1cc614f405680b502f22dec372802b1e8233dc056822b016a060c37090ad00d6004c93380411cc614f429c8ce717be07fc5cd8ca10d9a110451d40ad8082398c29e85390c1600ac67386e50b76119c1f9828b1cfe3ad437080ad04ae3aa436286b3168e1b3482040ad84ee182c04487e1016205e40568c710d662d542e547e18dca49cc15b90e3145229843798a5c815b09dc2d3808902f205fc0568c7116aa3ae43f04c718c16169c6388ca117ce2d04272939510253ae60ff83e716aa206c2e582c705921ac41cf4eb585160a1c92781850a4a004c28d81ff05662f7c5cd4e7f84ee0104731853d0a72182c2d3802b19ce119c1f9883502f239fc5bdc2571d522dec7714ea98082398c29e8fdc9cff20d40bc8b4f25ae169c5aa85cb0d6239fc35987e09cff2d3c1f381ff16a20b1c164839e8fc33f9476593cf1cfd172e30585a70b9641cc40387e116823aa40a88eea99ef339c1208cf70c1618547c74cf784823e1c75c82410056010423383f30b4e406429e84030f8e1efc3f887cb19ee42b411580b500ae05e48898eb5277a3dd267bc277168242647ba82bd19ed4266927805722263dca80cc24119ce3e0a75cc2411e8200ac5a78eb918523e2e0ff8b509d7300ac9338277106a05e496b824119ce0104233808907e6169c75c853d08061f1c3f88b411f013ae67c58eb91ec311dc9d48b409e83339c7a0860b0c2a412a7a0cf4119ce16ec2ab804108ce) (ReplayFast.packedGroup 6 0x67c94091f522b20a2c143853904be4fec40d820b1775206e8a390910332067c107928123ea4564143853908ce01041f9825f27f6082c5de87fb10352f56233804117da2f545a68c1582a23b225fec09b18523cda5fbd1590516306c60c883a97cf45641458bfb17fa20ea5f2c46700822f945fb8e8097cb119c0208c1501361d2c3a3878b0f8647345f38be4980b30143108c22985700ac6384c298e8e4f0c8244c239caa46e473545b782f216da60fc2d1211d30560ab81511d99300631590f496eb119c02083f30b5630040a893cf01362dd47974c019dba1e147574a1d8c8218d450e4bf79cde4a247284bed9cf605547274be79efe4a2476f4be59e223d643108fd897ab3b6c7bc92891fa92f4e99581511d8d2f360ee933d0bb92f2e3f885f0977705bc8998c0117ee2eec2e38bd2977b05bc8998bd5177a30542e38c1e903705fc40d4baf829a051c0ae8344903747d4030927902f22f2c40d8c2319422f9c6558baf17992f2e6108be5179632a45d78c9e8f0b1e148dc4bb78f7e1f2c8f64baf8b564f3a5cfd0390846409a5bbc2530b4e18244144b75a0fa18825b5cc4504a6090477a49dd8c5e4372396c6290b7114e6210802b20f6083c0869049084a407a1cac523212108a60b382db073907e616d80530a7106ce334849f0c7a156209ec09b25120cd43a5874301521e2c3b58139827204f4005844b045103ae7ef81551dc9031e39680c681d30e5407b40c780e6031c0158f370082119c8dc87c70f02150401592471f09039e24e8ea2818f039c0638201005603aa063c0e70056031c05c81f8818f00ac06380e7813203a403980e7036608045b5802b16de0f9c4ee815d18560104233802b16de10043e286c90f7e1dac06291e301c2324c64890430232149494d81ae93bb15d42ab89dd0a823cda5b7c49d20652dae100802b1cc208e473649fb80ba46aa4fcc17d13e314940d649dd894227c243fc1ff1a5d14e620184010a7212649ad40e981d21cb607380b90402188e0158d3a8a5b189c98e41f99a2a08f467d40e9805603a4075c0eb0472093c7af40eb80563cda074c09901ce01cc2ba85570056119c0b383e701d204a408085ad0a5242dc79b91b90a821efc4ee89fb0f9627e4384857d254a40aa074c0e7017200ac074407381d607e4311807308ce3a849ef937f206247343df87cb26f214b2311c0eb1c7d126e3e7878885cb019c21d841a83f303ac015904881d703ac97d807301d60b9405c846b0222119c9bf8cdd1a4634dc69681f923990b9666a82e508d604442338e3726fe38f471d939f24f50b96235811108ce01046fa937f1bf637dc9ce87cd0f82432420040eb841e06ca063ce2b047a3862039c04108ce01cc17280c701d6126c311853908061efc3e5937f0b5a14b2311c46700824dfc2d6862308021efc3e5852c8c47126442285ad26fe11ac233804107e60224820901d1dc640c4296847902e2139425687cd0fa21f3c3ec87450fde169404d84ff0bbe053c28f93fe8b5b019c21d91488a5b410480e92972061126e07593df018d05ce9c4844081d7083c17280c700e62dac020846701d6100c3df87cb08d604449bf8d2327d634b2075c46b02224dfc06080d508ce01041f980890a7203ac691847500ba34b469b9297095a1f343e887d50f9e1d143e087ef013610040a7865509362dbc67a8d1102aa337c065887f08b6138c84891a90fb2147c674852d0b5a13fc0da862302e61cb439a4b6b8172031a545c65b0d85288606581590295031e063820f1c7d1f7609f800b04510ce6025919d01f20b3418740c79c7e031c71d410182ce0f9c0d840c785ca01cc233804119aa031c29c84030f7e1f2c19c40c799aa4dfc235811101820354233804107e6022471b805b01d6389c5d78e3d0672385423887cd0faa1d143e0809b080610040a781550caa126c70180cb10fe116c271909123521e8428f8e090b5a14b41b781b50fba1cd408080c690ff051c0a5817b10fd03ae235937f0222097c0b383e727f61b442ee908b057607ec35e829f060a0c1c1e083c7097647a41ce81a9019a03ac24b487f868a1ef42d985da867311ac9bf8e3d02224e7471b42e5836600ac1079048836700ac07380b91a75039e0158e4080e706cc10080e700e60d3417280b906710b960738073047a385a0d9c0e700e6093c79a40e7841e080c039823d049e06cc07341f9a35e4a5a073c2031c0901ce03980e7041e080478a82391eb9039e0398a210406389c05c8ce5047233ba039c073041e08040fc8167045a04a41f381a90362039c23582bb078e0a7c24185af2116498c21d90e120de180214dc49f01e9039e0158f3d04723e32039c16700e608b4073829b01722ddc5ba83e705ca0aec16d81ff03ea0e741e08a8a85cb0f9c15d81eb08d6430c10c832d05ae03d45b58665093e18f414f855921150a6e1168bb5176e0f9c15d81eb05360b6c5cf839d0d720f041a5906302c10a6e70582391c2d039e614807382ce039c116809903f6080c235807281cf039c0158203017203a614d8cea81cf059c04c802b17da11ac116820303f601ce1f3811105ca4fec15d829f060a0c1c1e383c100e606a40d683a3073a03a429286b90d7a03ac07384bb229e32b42a585a1037e21fc0184cad8da249725f6c20317d931c67c282391e6d31167bb82391e55)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc7f141efa5e607cc33d843b00ce106c2d6846b08da118c8fa9281228e02746bd817f096e05bc0f7862b0c7219041879171064e0cbc19093db090e1afc8aa826f069635b41d08fe31436382c4e58d7d138e3b226bec4a11cfa3f5c7f289c3259d272e6c48d7d1395271e6c79089138e27241578e709c1736a47628e7921123f32203c041080d381670292b6880f101c04d4e058a7a15046bf4dfb817638c26fbc46f104937d602592e482d7309c2ed404f82d6013a6f1c06b1cba02d235dc6bb24c51eb602493668a671eb41bb41f183e214cc2b74a4d813a01ca26cc479095a469c94a448d891a42dc532448d8df640ec26c84c909a6137452a8a4d148e2664246852520b9371e195865d0e3e1a3a638cc71049209147874c719f26093c7834125894236b4659804d18e204948c14c718942032c4dd91f702c2127c2478c709b5b189470749d59f2636a405d8e24938712747e5435393860d4c4ea89cd06a2273a4eac36306ae2752598cdad1b8e2b0c37b8b30963326e458c84db1645371e37a870d15ad36b638487070dde2b1a6c8c05305b607926c7c3531b12054473d4d8986a636ba2d8cdcd1bae353c94b8dc48a6f16c429b4d7d9b621a046d64d7ba15a0f1c05844938926043c0694d6b8cbe1a3a3eec44127e91e363ba878d0fb90e7e35f839e981301b420e4b6198124a845b04d6585920b340bc81590289358e3168641058e0b3424f80f89aab0b2416383e704be0e726a3c46f100534be0b492e69a2f00ec0228b589a2b024c16582cd07ee4c3a689c129136d285e19a8a1699f70b24163825d19f520960ad882499f70f9c1ce4cf785920b340bc815d028901fe03f807b006133ce47d834f121933ae2eb855a94fb0d9c1aa8a7c99cf12c40e240af836a010c0574ce5851e4d92670c2cb059a0fdc8cd4cb38c5a190424f49e393c60d6c4ea4cb181e60c8c07c4cafa1363762656c06d07ee024c96592f71a2d2e0e2a28b82995712dc31c924c994314c42b64c9f98224f1c00090a9100d2f2e5e587d298e30d140a54c2b836a023c6154407880e1d1a632c05b2699317e0629250802300448af4c4588e612b49ce86cd0fa21fbc27e4c2b818a0cd43978789177530a611b833517750af684d91af0579058e12e816326f92ff6216805b0e76444a310c5a708e617cc40988150f0e1f3c8e4922a813b080404e458b8d02162a04ec09d24f22ff43108c6298471ccc2c7462197fa02745a78c4b22b23034107827717e2316c3108b8705664bc2310c56108e608e498286210c12183c3c48c5f18ca1f3c1ca8c5717ce313a3b6c4e50eda467a5fec09d18a22ff260cc4730d9a14842568502980b00fc97e4bfd80c22c848e2914697ef023c2d581b526ed2f9e21491f897cb16ac97a862097af16149234b9597ae2e546b94bd784a62f5a5bbc53f16ed2f5e11d8d86977706d49c54b9584823bca29cc25504a63c3a0b2c4e502a60cd40da85ab046e4bbc8a1410d821a093c11e8ef2821b3c3c11c8f56815f0b440e5409d840214e404e80ae819b08ec923409d809605948ac82b3013902be29c8061015e10848a440afa4f2033408680611b0202bc6f58bbb2159043608680cd041e2e545e68bd6972b451c05780cd172a2e5c8e34bd7821a49e41079159050e15c4057855704ee03345eb8d751afa158429e860916692f5e2d39095212e1f1c6c48d910fe211cc2b086090be514e6100853917ce2f94066927917ae36025f3c0cd04022f5c1078d7d021a10946ba4be597ae08048fa8539015e03341f98d7f1aaa35ec23285a7008a4a041078d631afa4ef429e937297a3204c40a87c10f9e100c00091128a732f5c29c4bcf97a22f3c1874bd7a5e20acc8ac4bd58a82412229cc0af019a49e429c8deb22b2083c13b8bd517752ef62d48d9497774ec46ca4539815e033429c84651bb514e629c9159041e09dc5ea8bbc8a7347d405780cd07e64564940820f04ee2eec29c8477011a139498b847707e6379c6c991b90b564eba5eac0cd021a0de46c884251b110de6023823b06f12f365e68dc7085e370a5e6c4250846373a5dec0af019a379c2178dd09777378c84b8d8e970708ec8bc45399ad6425c6b240af815e4a8406682011af102be03092a1019a024c0e09159228e4bec84881990a72012c1598757226e2e3c0574539a542033493c8ddd20f610ec21092fb23ea4a84066853897032e0c5c0830e964b1b34592475787f6113c22c85e10eae177a5dbc5411059101e3e184068eff1b243bf45399abe37346e28dd71bb21504022849d095a2edc20240cd840214e40668c2a8a7303348a3817f041e4a048ac828b050e14e4015846700822eec094820104160adc15989dd23e20d2c5fe814f01d606c41d185290d7d2eee066820f2502456413b8539005649e47c2904f1776080479b4bbb8c42119c02087890f161f0c3a591b917ae026a066d14702fe08045f380cd228e05fc11c8bf6903717842ee85b10ab103368a39091033a08040cc819f02fe083c940915905160a1c29c84670082206c025820b056627748f8834b019a4fec1ce80af059e323c5f38b75a372150484640cda3ca2f34066829a9037080483d843b041e4a048fa915904ee14e4233804124f2206c5f28bd501361d2c3a187470f161f2c3e18401180a12745ba8f789037451c84882010332) (ReplayFast.packedGroup 6 0x1f2c55686931c412ab694b8aab81763ed253fc02b14fe14f4554cfb7017638fa53fc02b0082118c13b84030f7e1d3c3e58a471c4238fc349ce5f1c2906061588487087e10840e8846b08da114c228846304ee36ec6ec8ddb1b8a14f453f8d4f14b637742d881810c2e18546cf8ddf05120fbc3698515021618041ffc4b90c7a15ba0c0c2771bb214f42d88dc51a9e296c6ee8b8f171a0ffc1e38aa9030220ec6cf43ff8a2e12a494a87cd0f820ffc1ea81290d2606ba2d8cd4f1b8a375c2d887cd0faa1f043a983ff256612641ea8171108a35a2349cdd90a2e44fc2548ddf0d264a5434087cd13822ca43e084d107fd2aa613b8a671bb129fe236846b1bb636ec243843f1bb2108413b809d1b3e299e72f8d8c94b74c0c86a8a06948f114495992a9252929163ca81ee9477013403e913883df07bc0f58b9b0529281e30485610b4e11cc2f944d982e213623cac30d0c6619dc6d68a0913890ac6243842108d611b41588dcd013a031c7f742b19f62121c04281eb03de0a54243808503de020c03e9139087e1084235846d08c609dc8a3817f140e40cc51d8fef2062010430b853d08061f1c3e487950e9a0ac404d83cd2489281e13b8db9140e374251dca3b171637448c182471aed28ee126824518fe460c7984a0d893a400a505c24d23f5281e6e78e5f1b15281680b84252071279625083d513c9280605d8f9a93cb155c7028bcd15b926fe063802b085e2e7a4d5cf051e2d171e80f8ee520863a8c21185c6934b108c8e149a1817639d24cfc24d2111267605d8e3a932b38bc05d8dba907b09141268f368d0f35ec14b44d39b5a32cc8c144379b760f5624e8d5e86a7190425c42e1a8024f220f7c3bb078e06ba0e8c43b090e07440f792f303e619ec21d8067083616b4235846d0a5214941708087009a0d4c0d283bb10790d4e979843b00ce106c2948525140211b423585ad0cf607cc0e882e1010e01340f784a1081201d41a989950aae42dc21b83d509a61a1c4ce8a0f0b0e2c224cec4a114091a1e25085830b122b744ce89a489a712844d0868715da2b842df89e4886f155c250843709a6268437b8ab7133e2aac56583fd09aa16fc7fa49a193822c3c59c8af309aa0ff46dc8ff504a63c6a269c4a1167a2d1458a8afb0b7e0ff47ff4437886e1bcc3848b3b1626134c57b4437886e1bbc55a8aa91592134e2698a06886f2b3456989a1155e10dc55d49a989421a1c57c8ae10b822792343c4a10b0a2c2c34389be87ab3cd46f4825320b10eb61d6831b045a12844d48ae515c64b0c1b5864707a926a618d864b206e135c4d589a906d617041ea43ad89420eb4502cadf134e267626b9036875b128450789b316262c4426e83ad06d649923ebc4a1141a1f5c55a8a0f15511f5e25087d7133a170455389e59ffe039c81e47d795722814556439f931e287c860435380ce10ec043804d03a208b418282f5078e0f041cf81a885c308b409681a3034e29fc82e83c9078218ac31c868f0d7e0e8c17083531fc612345058a1f0fae279250fc98f143d282e11689ff0faf02646c4448d85ba43044c78a0a85bb1bbc37b86e915a9074621d8067083611ac227845505ba08240268205010e44e4093913507760f241e084870a52068c29290b7130641740e79069006218ac31c81d10d7e0e9c1a9848d1fc620dc3eb4a2b8c7a417216ec2dd08da11ac515483d833e20f2515c2b304dd287e3818b48931f1c24379898e933b1284507899d156613742de903c941f134c81b4a0d89422b3c55b8ad715aa267c55586e90d0d282e37786e715a1263e37f8b468d0f135481b42dd88760b74343830505ea0eec1e383c126920e7e21d8067083616b4235846d08a2021c0d780170a5214940a684b702da18ac31c82e3073d1a1e16e81ef0b5a128421d806708364bcc204846b00ea1a1c2438529034a14944ca8557216e263c4cc8a018bfe1fda4cac1f3041e159414e498f931e28ac52e8a391486296437b85851401263e4c78a41132a28dc52b84dd140f161c1fe8ff2931f20dc4c78991146213742c4903a931f28144c78a4509ae40ea502c58909a640ea4ccca4714c228ec4cc8a5b14ca10de18e8655086d12365308a3b14ce296c53285830919271e1808641096d1a1e21d934885bb07bc97981f30cf610ec033841b0b5a102403a8687138e05bc16e883d251a29fa41ec06703520adc193829d107a0852501c1a913970adc32cc32727410b76250846b05ea0eec1e483c113e20b740d681a906a614a4292905d1fc61b1431586590d1e1f5c41b8a1f148e299451d8317086d20de37786f714551f5e5148a5f0dda2982343c4510d0e0f1c1e081488d0f11440a080cf03de4bcc0f9867b061e082c14a44378b12134c21b86870fae20da4e3c1ef0b5a1284979855f0876019c20d846b138e272c14c883d0bfe155c9ed8487216e14944f89343140a280c5078a07141a282c377858314030ff480649f185ea0f741e08cfe93974bcc0f9867b0876019c20d820f07ce4fec4e5828d090e41dc29293430351271e0f785ad09424bcc2af843b00ce106c23589c7041e4f6c2ab90b713960a342438525268628145018a07141a282c2c183fd1ff9272e0f9829f0ada0c141dd83c70c7a27c425b49c7a5e616b421d81f305320a5446485ff05ea0eec1e08a0b14024f6c50782dd06a6)) (q (ReplayFast.packedGroup 6 0xb744f24127919206a203dc1eb024e04b40d181a7033a01ec4dc8295078205244e48209053218041d19109039e18f406949c984de27c24dcc3c913ba1b7a4d5c0bb1c89196676c8e971f5e38e48158a0b204909d624e8e9480c712840f58a050cb207ac3628075141a0be41828063024e0a740438601009a26e413a82151356165450789e51391283e36284231c3a12344cc49c9a0da2722506c4bb0cb207ac36289b9141e28344f2906c941f1b1416e8e1c937342dc349c5990993180414c42dd891a13220a1c4d309960604080847d0a4a14a40e8846b08c604a48a4804b003e01840328063137212ec0a18693029e06940b386c5141a283c5028e1d05ba1322507c20f137d13261cf8ad709922afa506c6c5018e27244f28a0587920a524e4c0c70082267404d89c91fc51a4e00f804b025203c407983210d25272612a82491f9126763a187cb1c8a2ab481144d389960604080847d0a520744235846d09a627244ce8167056609c24f2c48d073e2aba4e4c4a107aa16c456f82b3139242dc4f28ae103b62b742c18de91b4618646f349c98566082413745b188463712269c4cb0302040423e852903a211ac23684d309420f542d889c908462f346ce8dc9140a290412382091ae927261ea8adf14620ab46cf45b1841e08044f244d389960604080847d0a4a14a40e8846b08da114c2318277025245240258019003e01840328063097626e40a184d306421a4c0798167139216c41078a050846286c5014a059b3a372c30c8dc8940728c451c84c1146516c65e68e050b61272610082091392379c6f6861b1b4927265e68dd90a7a16c2349c2c7025236b4077869289a7012c094827701ee03c44dd81a502ce056495883491392080410481e5053243843f284d2939335b46d58db31b0a35c42119096937303ec1978d6b01ed132e23684cb1b991a4e8bf83bb078e06a2265c18108d6132c01590328997132c080847d08d611b43498c171329269e163832122652676080847d025245240258d63133a007c07983c701e236b4190917e933b040423e85290252452402581a91406007c89444cb88d6132c8194693933a3ec2265c4cb020211f4294846d1f621a4c05d8e3b250201848a4816d206e18644e48bd317d926568a38061269d1e562508a59147e28d452b8a270e12283a349c1eb1f620404229899d2502451c0308d7b0332067c14b93fb255a47cc190839d074e1a8c1a543a3878227c41d1839d0412199c87391088b8f04a40b381a8899706040e8846b0996171c1268f4e8b8f3ecc1198f7c89970274144c20f005607be50280c683033fbc080847d0a5207bc0c081d108d60a2419ccffd200618547ff42898a5242dc29281430942171c19c84cb095a3a220a1c1290512050c26484cd134d0ce650683391ff9171e56f853988523ff2158c2b12012403c30d8fa085630ac47cf86151f49132e85b82891d163a4419cc68108522bca158c6190c2e4032144d14900c612ec09481431372137457341ef88d63ffc7f78181020211f4292852903a211ac2368dbb1ff6400c25682891d0e083c7cd824d0c3208240f742898512083c7cd428983a2040423e846d1b7606042928ffb095a035425082890a52400c30c82b115ce02ec26a8e2f137206748a342b1a42e451c4ca42898a52400c292820f1f36186458180bb242e451c71741efa292018c25d801f009604a452489b915ce09d426e8167028603ec078418183a23f9a0a1caf3025245244e08063099612ec591410183a20ce47f385c706720604158848703a211ac236846303de47d49409147013a05fc25d816f02023e6c7fd8ed1133e3a1a080c0611af60274228844f08aa04a402581010f2a0a2489b81eb04ea14e45cd8327065e0c840d884bf1376432c0a192c51f950a2604e84511476081452241ef867238bc2e3833903020ac4243842104ee07bc3a790a10f9602ec94b8a471f3a3da478c82011e3d07be2e3833903020ac4243843f0842114423182770e863ff46298c5114b640041448e87025204047e581ef1e3a30140a780bb03624a147cd4289807a0a247e5825527a90a26144824d04a63e6c1008f1c851300f46288c53013602ec0a78f9b07ce0a241468cf0820304a40258167020206c46b183e5148907be0948a3b040208140f745c7867211ac7ff433983020ac4243843f03a211ac19c85c7137e3ee405d8e408b8f0ce40c082b1090e10fc0e8846b2502451c80f91f5242e05bc0bf80611af602748fa8c93208641247dc85c7192212b409481eb23062e6c2ab8f37064e0cbc2a08b19055e2af219cc1810562121c21f842103a211ac229846304ee00ac34991f52502451c0308d7b02fe05bc90b8aa915961f1c3f88ab7029e2b8c58a8acd058e0bcc17f8cb317c20ce40a88bc4962b4ab46478a0719312b8e13b9041275a3ed2566c02b02fe2b2c3df87cb0f8e1e2c1f984ad23b6001c566853d23da2b8c7608eed0b523d42571c277245a185c58e855727963e1a566c2771f6e48b47c14ab780822b3455b4acb9526323c6468aca959b1efc3e4876b0f961d348ed809b000a09349068ec0959742545498ac9a3063cd255bc04120823ed4549824d25792aa60158277203a3e9c72f8f728d27060401581d10d2638dc53fc0bb1f4d1a4e2438421087e0ac40c0802b04ee29fc5548a930f7e) (ReplayFast.packedGroup 6 0x30dc04e862d192e42442d7846b0bb6177c29490da992f30dc0638c50983b30dc64b848300c63072651c62d05e630dc9ed868f0c7e0bfc241907b08a6018c2ad820f0c0a15bc6118ca8983f080461b4c1d8906114c31f8603138e083c953910897ff1f343e091b89793307410092a125e24a3c83f8bff194608b412e8bc9084215140da8465183e3f6a640cc61146a3202622c42b1889373e05c8bac943b0c0403690a5143936ce2cd848295b310fc946439f891a0e7c56c4da38c5a4ad26c7c19f0161362e21980c6980709646014d89808230426c2cc8518ea14dc6354d7d8a7e291257fc469211128c657f8d7c91bf4b4c51892f08f6b237c470913685cf1ed41734d7d8a8a3162289d40115fe316225ec5130796044c36f8639097904de09b927c9aef180c36e4d759aea3d2c1208d9a9aeb08d41268d869ae319ac2ac4d6d979a36f2141c69b0505350e1df86de9a2709346894cff9bb636ec2a28d78941733fc5054d1d84763632689c2411ea133fe1238d7888bf117c980445d88ba115c018483d907a282a5a9c30b16a533ee24e8eda99e3377c0a88ea699cf02ec7014ce5889e11642f1433d87620cf264fc075025d1b3e2f682a90d9d322e84886c498ff0cd47a84c3381763ec2618c051013d308e2c38ae8982f11bc2ed4c1599be331c0aa8d1097fb3b8c76d86811dd11466228851897db45ac7ed4bd381620a525dfc23d25112cfe04e8440967301c49c64b378ffa158a576caed166e30545f64b3795da36ba578c1551dc52bbe7e586b31ffd1f6e11e82551ed9161e3ed858715e2160c5774b359b5208fc6c34aed95da357c0a98d6895db055c5f64aeb82ae3a1a574cae915d62cd42c48b3695d716042bf8b3895d32bb4574857d15d5161e2c28587167d2ece0d393d2971702f46634b6b80d602c24d0d2a51b891e464d08df88a93340405c8e1e875f11a46dd433b8bd61522141c3af0546087c141833b0f4a1e42350c6a1083d2d462a08079230e10125a4c1291be92cf6307868116892cee2e986c49667119c2014b1d8b5e02cc1478ce5255602d4302906f0bb51a2e88a868b0cb6176a58cc1d7144d1ebe26693408d0719242c1868286ef06d419a837719ce1eba58bc6a50db52c562d4817695c712b429084de880f1514203429d83d60a72570c09321252b3690f846f04c2028c00990911597066405846d78dae0f1c28c41cd906a02c403484ba838f073400181c6957f151429f8ffc957b26ec8ba4abba52e46bc84a4ab98b56473a55bc27f14b52ad61fb8440955f3dac19a8ed2955b44f47f94aa98c7a18dc2784aa78072491a550c33515410a1e933828717d220d41478a818a1a142420f8ca1271129660238d429017189c52c4535805e06fc31e86370a6a202a53ac63d0c52127a419c8330d05296631b855a94af166488448499a423fcc0848d1c882f260c0188417022a12ea410c5ed0d9f1b3c30e88211091292618182f5042507462d5861103a12916066878319152906302860103e615ba3b6c1710ed928fe11d884a947703140a980e0947303140228151219e4b8a51ac423252d28ce2928484880f094c20343d386ce0f4a518c16904d9207e3fe881e906720cc30e4a2786424cf250dd0591e064032507c2c706420c3a1edc3c9237d0f5e0eb932085cf0f6c17383d6941b1bdc599435f86e20d7c53a43d387a61edc9134a0b9ea6434a1b1c35106d60d8c540498f891a43044c78ad2940b308c3e9448d8d961232203c467080d27c62128c9e93cf0fd477649e583e62eca339cb4f16a1131e33984c693930fd48eb49b9845e4c420dec54d037926a60b48cfa9347032c910499d8096344a03dc11300f5043e0879212933311dc8c548c9812a484219bc2c1066d1f5e0ac90ae8f67023c3d940df806e037a3cac6a508c11cfe886933701691a4e21280c68cb3056c95145cd8e661cfa29bc42b273913762368a7a89a700e45fe40ab8872121a004c27908f205c48cc923d0ea2002405544cb8a4a45a2264c0b305262e6a22ac3f5272d06f60de85670a6d0eb62d3923921050ca613385de85bb091c0e441d18ac209ec86f41ab8c021f948ad4181937646920a1c079210a491a093c22d182104060d581ad065204ba03dc50d236d018e23581d10302132c2698063013a00ac0638423203d018e0a184a109a6132c0c0810108fa149429481d108d611b423180632502451c0308d7b02fe05bc0cc819d033e485c0f5807b024e0b7413a92cf075a11547d58c31186645c222ac619203d0eb656f89b309ba2c3a16eced91d2e3ebc815899f2049049e19791f10d1d01ee211807b154e279c56f81cf01320abc33b90b7177e45c203dc423093a039c7538e9f1cea12b430c8ae680c7114c228844f08c6115403181eb00f6049c17a8294824f07ac09383050529049e87e8126839f2b844d184cd15b5049e0f5812702ba053c0f589b9097601d416e82150d26073a1d1c3a3075a2aec3818b16875b1ba437b8ab887472c4455a86ed1625073e0f58215137212ec25081cf053218042ca83a3075a108c5b589990f2a20dc1fe8a40875b280c41e8eef1f710e8e32c8423140617349e08fc8839f053c020822d0736026c0e7899d0846196216ec1eb041242dc26480412212438431486370d7e073c32c8423133a026c3eb83ad05562bcc4d48fc4839f))) (q (q (ReplayFast.packedGroup 6 0x2de42a080bb1f812de605d8f0a941720f4505400989ca0022583c43100e50c960f5832494b314f42178b068f272ca459586ff1581054652c815101aa025c0a78aed19be2de476083e70f2606c404284868f2705445bc8ec114b2337c29485251dc21e4c10780d51da2128467d8b8096f3054452c8cdf16f214a42928ee10f262f8c5f080d51da2128467d8b8119ce45648a383c727552e067748edb1dc642dc96747939dd23b6c210843f08762ff47688ed708ce33ec8e6879315c52de605d8e0322b2018c2424b73884647325b4c68115c52d9e36684770ac22f2c63249f593ea3b125b1c43908fd29660a88a59017e3b0252cc1511da2054476d815100563b9404b80d515da097c233803d023610c424e927b09421f243a080790172026402b8e0314b226422eac0dd05a917462e885d508c103a607480f296c309ec4714b5f88b2113c1348b1c96bb16a411d85c896b7113c00d80a096b3109450b4b578cd603e258eca6b0bc12c56332849e96031ba44914ae988b2113c2f04a6b8d721af48a74a1d8a82491a50bc5a9046a45ea288c51125b527de2d7846b0d1527d60158fde867b1a5c19e49f3864e07ac10944e789ce118231ac46b0a9e18d42f049c7885e47324d4c68115e52676235908a933709e472f441d80e215a420e485d8ac209ec5f246218ac209ec310482b903a1fca40dc6810f6b47743e3470f893a046c01c91cd0f8a1f24364874101c2001403c466188ce46aa31fc46b2122120c1479267163918d635c86428a271c3c93044b986561a3220ac32b0e3e35aa192c3c7225d0b8e32f9358859b1984992429f8cc20c941714115822a459a14dcb1712fa1782143c5211889073e628807d80fa30dc25c8287039e2de45ab829b04c247fc12c8b611352056c5ae8b630a262d6a0e7cc37097201f431682ff05fa0bcc3208301058e0a7c947846d135242ec25181cf180631f45e78fdf093a046c168899a839f30dc14f89a904b24a3c13091ff02b6073c5e18bf51882304c2898bdc839f0a7c2189169186e4a3c41582610996271c3168641094611b4179830100fa42ec4d482590c7614a434786c3039e206c2d085dc853f0a1c5c6429b850e01f45ac928f16ad0a1e14382c30f690a1e14d882b050e30dc3da937f08d618b432084a306020bcc03e812f08ce010404b863f0c760bf4166807325c615d43e48691090a1d3429486df133a026c116829f0fc216bc83d908b0c020fdc2ac841520d22f145b68c750236217214fc57505fe0bf414f8635057606944fa89f70afa27ca4cecc370c7e18ec316814f1aaa1b0c576814108b62d7c2ed825b0ab10a1e3da937f08d60a6c03e80932122120c14384211056044497187bf0f96285a3dac4b919210a6e25c8c910f6a004c4ce8a1d212202c43168641058e067414d4a59a1220674058499d88d626742414a31884e01ca50ec07d1b9e2db24cec7b500a642440098acb1339285e6c28b6c850f01f461b8441050e28724cec42100fa30dc17f82f300e615d410c47b588d6358c65989b703461212208c4270821144e16482c7046e0b4450b44b980fa0bfc61b87b504b20bcc10c87b508da01f408884b90a2610c42138c66897330dc3da846d022218fc31685bb04b2156c947807d0c820c044ce8b6716b22d742a284b916d2128c24e8b01095a132c5b9499d8f6a11b4088807d251e345c23284cb105610043df87cb1b091ed65dc8c368a272d9c2118b68859708fc0da85450b52119484a8a59211e1f1c1ad8b1480fb0b2c2f38a310c6a18fc3168c1f0ab230dc4ce809d00fa368c6118bb51e6a144c610827f06f229aa289c09d0bce18d49798c6f1726108c63d407d85fa0b2c2f382ff186e027414f8a310c6a4bcc60f899d05e60c04210807d0106144c5748b930f6a2e046078beb16ff119c4fd47b584fe1ed42b08b7f171208e45f94b9380e62e4a5bfc56117122fcc233878495d32dfc5d08b9d176a119c11c87fa8a270c0432082cb0bce28c431a92f309720214041807d05fa0bfc61b809d053e18fc3168c1f0ab2267404892a125e24a3c89b822d0946144c574827f17322ea4703849d12852ba66078c2513e23082289c63f0c5a156446d88dd11b2215428984c3279129ae9508ca6933b30dc100899d170a30dc04e8ba505962fbc605820f23be1e243e784b1047209fc01f847b0bce316431a92f3189215849818bd7260928c61078c36933b30dc04e8ba50596179c31f862d05fe0bf4163820125424bc4947855b17de317412e8bc118160a7c61e82d104fe29ac1078a308597267460f82cb08bf10ec94642cb933a30dc22f85bb059618fc31682ff05e6156c107851318b21a442b78ae9010601f489c8a3288bf2674165937f18b90b2e5e482cb20f63242165c99d186e18b431f843f183e156416584cb17190b2e3168421013a18ec16582cd018e11ac1ca808300fa117c2ef90d90bb52f264ce8c3709962ee60158b8c972346bc51a499d983e2ee45c889c705ca18ec17e899d08424f6c36f8ca2972330dc62a8bc91721267661b86410c5a127c4ce8c51105630746038bfa983b02743df8c6b175a1f2c02e91db18e9301e0238401080a118c2a08483087e32325dccc37138e0b9404e863f0c5a0bfc60e8421087e15bc60f8559192e31845dc8c73194a32046038ca908ce1f343e091ca992f) (ReplayFast.packedGroup 6 0x113c12f85e10cee19e45f88beb181a31064ad898112f61bcc4914c0d84be113c00d8393014a303411c8b86987f1a744ad4c3d9ae608dc6c34c05980a25fc4bd86ff1245307e60f895f12c21bec4ae4c2585a23a1a610c897111e1bec44a4c1f983e25fc3838984983f1c0437e897a981f1a745b2c95b13021bcc4bd454f854203bc00d921f16ca073c2a74b658036487c011820f08b2113c8d486770cf22e1c5b28bf1187e093c5f580b925822e9a5f5c8d1118e1bbc465454f8a9e36ea4adcc0f0dee1c244c349598dde23a22a7c0ef0a9e481c5f5895b12b2307a5f5c459089e176c610898112fe1b9c5f5897a9843116422785db18421bec3748beb130d308622c844f0bb626243778beb130924fe49f86f70e06262249fc9810dda25fa2a7c459089e46a449f80ef08ae0fe42a78c210bb625fc88186af184a248c37f859f12f5309622c82b520f642442c986030a4a4e4a610c54f12b6307e4478023041e42440cc8d1b016202e47174c0f925a1bbc4934c05980a24ac37d8926980b1c2438189848a9f116422791a9127e03bc4ac854e97d7167483d454f88b2113c2ed854f08ae006c1fc802d212241ec24f859d163a053c0a5919717e92c7658e86fb0e0622540d28926963b225c4c281a50e1224aa4acc45901de42449bf907b12b625644be89e3a4c226ae2cd87e492b73f2c22b802d029e055492c8ed092b30fe41fb84b51fde3f9c7fd84ad12b6221c37b81a5123124fe0778459089e0fe42ef85e122061a7408688c711a21bdc37a86ef117a230c6e388ca92631d5c34e925491e711642278b1c82730cd409c48b7a206176a3a3c45904150f660f6857286b3240c43e89e306b22c64476435186a222f41ab88ec86a30d441a788b686ef113c00d80a1071e027a194c459089e1544194420b8566180a0eec459089e097c58e41c5866a06d41bb82a5038a4cb43bc414181f603da077d3d301de34fc1fb80ef0a4a0f648018d2b07f212d40a0801b005a07740cc819d01e6082c49f893110be42d44a584cd206d077601180b103ba377a1ecc14101de006c94792a30332069480183f71a56082c49888a7122e11041d58949055e42d42d0894b07b2250a336c5a709b750048bc43a782d24a8a0eec0b91c89050626d8ddf0932006c1fc802d0942127c33486650cda1d1c8fb900307ee03bc695802302824f4c0ce81a701620e9c5f58fbd04be031a0a0c0ef1fc605040ee474781de053c0b3900303bb3f8c017801b07ee119c0208d2b08021f243a68c05013608b412a823d03ca339477f40ef87f20fdc0ee93d30a4a12d481b874709b6128424f8dcb1bca303c0778665095a059c0d288f312b23f8c1b389188e8f0fe41fb93d30a4a12d40ee801b20061d1c9518c0f1b96379410593a48e8f400c1fc83f727a6149425a81dd0036008c3a381a3127e021c42f90b5099a252a4a9c941098a252a26dd28f094113161fc83f709b6131442f92c9127d1f5e33185548e8f377c947820a83bb113c24281dd1ff20fdc7f687d707f6006c1fc80230346149404384b5200e10fc85a9109095a40344aa89570afa254a0eec7d7089e008c0ee909f0161077622781dd0909082e81b849d1d4d07763eb81dd0036008c0d18087084210fc4d580c70402097c3ab41dd8082119c3eb814f0036008c9e981a30332021c0588421087e077436289ab00e608043ab822d01361d1c3e191b91e75077600d8023010e108460f89ab08b2113c00d802d0416031c10085db03ba06cc07b4c1f9fc6116422789ab018e17841168ea7169a40da4d5c9ab1f7921868f19219252d1f5e3eb809708ae113c01693d31466120c21f8c0f19e21284430819d028e0544729486187f20fdc25a83fb216a442460f903710c2255c261886a90c3130426b8860983f25244a589450afa4132607c01b07f200b460747d780360fe401687d7181f04a497c47d78942220c7539003093a40da0a0c45707ee05546078e451dd205048019023193a4fe405d8fbd0fae00ac69f9051084e307683d8c13a13a01ca607c15500464a0c77449e390fa240c1b0892a89c3487427049d993c60d3c1b389d882af055c6024c0788d6096c2f04c0381ea4eec0784bfd817237ca5fdc52921212fd60a88e8694cb33d41198d068e372ea4870860089731c6c25c4a4f949e299452a86ef14a12fce7d1883d1c69299637a870714c9293e52e8a610de2293a5f5c0bb19b12f9605f80b91c412f86181856f0fc903a607b80e926412f5e2ac825b0aa92e8e239910e864b0cb4192481f82a2367a367c3b50d9d1d9e06d8bc48d0b33e42ea42ed91ce1bfc47241218c8e499434282ed0241194e96a87d8891f123c24f464b877a0eec05a433b8c962e8a173c31501ae194c1b9876685ab195c0f4833a820b0b543cc82e680ff0cb4082807f025d1ede1cb8b188d070c9c15c83f087b30c6c1ec87b70d0518762f581d9103e18725e7d203083d2f2e012801501e12f2672781511ad12f1618a87ba9783037406c88569773193487f411fa4d243ac08f4bb5863e0e241f841f38cf607cc1874ba98c0207cc3024ba184ba4bc25cec1f10ade0fec0184b998b5e18025c9cfff157e3c725c4c05b023601e2122c245045e361a5c0c0bb1f8d28768ac81eb26b9282e0238a1c907b09e413e8f6e902308b49788a0b107a364c4088d7e96f3)) (q (ReplayFast.packedGroup 6 0x2abc37f86ed221a261a16ac0ef1256249c37386fd125a443448d415f860e1a340ee80ef02be22dc15382ed18de099a153c459089e167c2ed426797e6099c41e827f1e95099e709827b1c3d057e0ee868d04ce057c3de92fb1491057e13380ef03ba1a3418382d5089e006c1a880a1144e077407782a702be0f3c78383590e1a33ca1acc44f0036027c4018199188a39ca0afc92311da235c481835905523d2c783833505a23af40af8e72854f3e4c15389230552235a153c2a7054a238a153c0ef0e120a9c84388e486a3008c05b83511f263d5c71282790a93235c15788e286a3008c05b802d08ae053422c8549079e0d447a58ebd0b320cd4301890b11aa24342f58bf28a93008c05b892311ae229415480a91c3d0d461e78f4b1d7a0cd4487870912190ca64658709118d0b56011826b0e8e2fc457488bd1196289c38586f311862344903906f117202dc1a889d484cf1a34183854f03ba03bc227801b05aa099c05042d5865215440e085bb08b2113c2ef8b1918de152416a856b8b3641ea2a4c2090ad60f3c2a48d9a8ad73e4c68780bf1b510b5649188ed11ae247416a891e88ff0fec1fb85730b36490c837847e8653154422c844f0bb50c1e34681dd08b2115c22783f9064e0ca42b583f1060e0bf41df83b90d5d15ae346832915d207740778265174e15ac5f78f071de627cc45b8f230c262d822b5cba7005a1a341948ae906fa115c1c7814b04ca08b40ee83f70ad630b47cc8f4b1d7a06d44f988b71f4630bc6378e1e985f11cc2d5805d04fe41d446a813310e927ce19383bb13e515ae5d3832915d209a4132832703ba15ac6058d8707ba30bc4f9c1eb052a27cc8f9915c985f31bc05d8e12916f116422786030b2a176a2b5c68d065207742b580ee8d5f1abc45b456b88b2113c01183dd0ad6176c2cf8595183e180c0cf81eb17a515ae1ee8459089e4574637856b0bb6167c6334ba786522ba413481dd0cf60c1c1858679185e2e6414b8b8718de02ec5d34329864e1a340ee832907e20e4422c844f0bbe31462d0848297e31164227859f0bbd0ca60ee80ef060e0bf41df83bd077229ac5f88b1918a20ca499d802d08ae053462cd3d301de006c01681a7034a03c4576888f11361bbc44a4c5183ba0c9c18192fb0425311616888f497e3116422785df0aa2167c5f5844f00362fc2346c68d188a0c9c0778c51180931163468c450a9e07747cf8c5918b603bc22c801b005a29ac7e783cf18d6184c80586010d3a43948d2832711da245c196885b01ee4402635c32712452d7e37e891a955f1bfc382895e8d1b311434680ef0a9e07747cf8c5918b629ac7e783cf21f22abc49189270c26256c383900b0d3a246c49886df234a142c48b8ff309822462557c54f1f9e07747cf80ef08b2115c01693a107e2180c1de83b9201605343098aaf12191a360ee80ef08b2113c34685e10bb6307c6028b5f060631c25afc54f03ba3e7c62c8c5b00460fc40cf8b5f016231aa637c023215931ae6fd8dbc988b0fec1fb9108981b0fec1fb9109123d23ce1fd83f7221225923abc50b0969153e2ba8459089e1a2c0ee80ef0eae186c6168575181a153c1fd83f711e630144ad8a6b188a4424624c9730b062592479c57503ba03bc3ab861b0c1e3e8c4988c0d064e23ca498c45907f60fdc5f048f383ba30b40778457003600b41f883a714d623cc6cd8c1f176a0df41c78b1d034e052c0788bf48eaf15d42a783fb07ee31222a7cc6b126203bc2ba8c0d0eae31ac2af81dd08b231bc30d857d185a153c49389690fca180c19383f103d623cc638c1db042931be0778575181a1d5c635855f03ba259c4bd89230d020c9c6388c4d18dd31c60778459089e17844bf81db0dce309c10a8981060607ac6bb4c0d88b23032637c5d7118e198c22c83f714d6453c62289cb0d461c6c4c088e318de2432635c57518a11d5e2ba8459089e1a2c3ab89318af215dc4bd4757879a077407787570aea0fe44bd8c0512d2186c4ad85d7185a30bc4984757879a15d407783f90cfe1c2434086f3180a259c4c085d70cf21a743ab8c4d24a930f633c869d229d2fc6050874798e236a46cd82431ae515ae13d8bf285db0bb446b454f87ee3e8c2b08f9886bb19742ac410d821a30f46d441dd8542153c0e78459089e07742ed835d1ffa15ac4b38579104625ea2b5c5770afa208c4b4435d88b2113c150854f0e8e073c0ee85db07f60fdc2b5897112ca3ff42c1882312e5077622c844f01de153c3a38c6b0bc21d5c5f881dd07f24954622835c97e30fdc1fd856b1896316c5f88c6286bb43ec22c844f01de153c3a38c6b0bc21a8c1fb83fb0ad607745f58c7312b631ec640898712261c1c2be89631f9e0d740d2889a99031bbc48782b718de239263dc9730dde25da639c0ef0a9e1d1c6358beb08b2113c2f086a307ee0fec2b5897b12e2260448686f3124631bc15b88e298df087c2f78f6e98d70fec5eb85d70cba0ae46024c6791c6239437d88e698ab116422785e1056a3012628c459089e1a2a346c459089e43e4346865d0bb5312688489708e8f07742a783fb07ee442422c844f0c021d1c931908b188b1a7487641dd8a9e03bc22c81dd181b316c60692ad18c530361fb8c4b0cf62fc62b0860f12e1077615081dc8a9f0a840778459089e46a42a78bf103bb073c0ee4bf188b2) (q (ReplayFast.packedGroup 6 0x2752326c15f0562053c1c480ef089e006c362839705b6193405286570de622f2326c2c70cce30f4227801b072e0b6c052865711a10c1e18385d58562053c00d802d01f20cee33283f9093d0c1e158838902be0fe436088ed062e1934362834d067620c43cc85d5060e245a19dc31724d2128448b833b0982216c8958918912f31744918619039d1b0607783f90de60c1c158815f0d8a225c36088b98562053c22b802d111e052c9b48978912f0ac40a7844f003616640af8e8d0d8a0ac40a78457089e006c016814b067e0e1473380a51aba4da4120926111a1223e0a7844f00361662360c94f01ba24021c0c6670d460e04360487387f22c540af86c501de0ac41c48927059e053c22b844f003600b44bd895b24d641bc333814701f21ef42a3838501491ef60a7801b005a03e40a78457089e006c016814b0b33027c2a3440b81ba3a1a167c2cf12bd0ca61fd9374859f1c34385897a85630b3c1c4815f01de00bc00d8329056224ac36283990736102c0f2866321f61afc61f892288170e24158892b02be1b141cd87bd11790ac61c4815f0562102c2ab8b931239102e077888f071221cc2cc85a31246247c48a87010dd2102c48d892d11162462158c0ef0d620e2460280ef02be223c577838912461c04374891b125a222c48c80fb0712248c0af802f0036225c158825721f6079244bc8970b46245244bc40b0b32247a194c329112e21ca45bd0b50905225e077888f0e0a1c0c35883fb07ee24fc4ae888b12aa42d445b89372212225a45bd0b50b3224dc44bc40b12e1223e1fb8fe691170fe41fb875690e703bc35884a387123012194c2cf0712057c077802f0036128c43986c507320e6c19481e50cc6303c35f432982be1b141cd80ef1116195c194488b82be1b141cd8b5a90e7128c41ec38909ab301407744a3859e128c26a47f98cbe127a26ac01b005a03ec47f832f0ff225846b590b5129a24ec0d1886d01ee036c26a8e848ff303bc386897e89470b3c0af80ef0d8a128c37b8399073600bc00d865b0ff2079446387bd889e006c050865689470b3c0af86c507320e6c017801b0cb61fe40f286bf0d3a234448084a312de16fc3de47f987f6167c2aa44a38cb6057c35f869d13010b3e1c4815f01de21f42518895059e1c1437c88971136129632d869d0d7d0b3e2518895059e03ec43b42cf9116128c44a801b07f200b4167883d109e03c43fc88970cb6129444180db1d0d1fe61c4887d0ff203ba41ec4a3112a0e2443e80ef223a225c3fcc703111d128e1c4887d01de1c24447441581e2128a1c4c41527a606941c4815f01de1b145778896882b0e249e9819f034a00b422b8147082a0efc227801b013e069c3fc83f1063e03c42a347f9a7a606940168457033e051c1c4841520d6113c00d809f078a057c3fc8563057222e444e88b5026602a470047f98712272a20ac38902be1b149e981a5005a115c0cf8147089e006c04f81a70712057c0778aef12fe225c4c48aed0dde03cc20a89848d5f25ec4c086e712fd047e4ae88ad10d225ec4a488fb01fa0c5c26780db023d0e3e378897a8713057c0778457005a0f9c41e86af07120e3c1be839102961fe41bb8873034e21cc2a38c2110ee213c7cd84150c32220c06d8e8c90e7151c44b870111151abe227911f0d5e006c1fc802d10e603e458a87f890e72d6c1f3815f08ae00b4513837f029622dc2a38872944f1abc5ad883d07ce057c07783a5116e233438086e911862344481c52512f11abe5ad83e702be0e3435788b79aea3e847b682331b7d1abe07780fb0d5d20f60af8457005a22dc5ad88c713e6240c1bd814b0cae0b6c41e49f3889e447a481cbb3003600b4078890293ab052c2a3490396b6115c227802d107a44840a348b788ae00b41c4838f06fa0e440a587f906ee20f62a3888e8ff303bc00d802d01e203e40d382e3183d195e5ca86568feb11643edc3bb16a91ef60e18f208ebf16f44624747889e006c04f46af919a232c37d88c68d1b143c4bc46579b7e1d7c79045c381de113c00d809f034a1b1423f45639fa22cd412087db1ead153e4b385c312fd151e5fa8dba88ff11fc2a389630dce25822a3c6f10dfa262223fc985130e1bac4af43c58046363a1acc3bb17a50c1e33284a485df08c477942e9878a43c2153caaf130a1c2c4b0415f854e421c0af41dd962a25220afc1dd060e03bc5b282a702be113c1e48a3324c1077615383070d1a07740778459089e0fe41748bf1117a0b5433c869d0bbe15448818bef185a08bc60542e9860e0a9c077892305d2421c4ad42e9860e0a9c3db88ed0bae247432b892302be153c2dd80ef07f60fdc83383c9123e4344930852b0bce151c3fa87f90ac60ba41778359210e249a1acc4f307f21c1c48d850b1232122458a8916854f0c1c34680ef054e30121a8c9870dda2612176c6a315150b564ad892284cf1bcc4c0415f860e1a34077815f04ce235c16a82a705d90b5607782d511d219e422c8a6b05fa434447186030e12166447242d58dee238a133c15f060e1a340ee80ef08b2099c16a8c410cee29ac3028c2d181609ec63042d583ba008c33c82d514d602dc6168c0b04f22e9216ac4590cf20b54535860305fe11fa16ac3cb21a1099e183868d03ba03bc01188b7054e099c05b82d506a2261438586f312c244344c4435181de) (ReplayFast.packedGroup 6 0x36607e82a701ae0b8c48b815f125a222c48c80a5089e006c011802d10fa036407d93592162067447680f90cba15d4058809f01ba24746fc8d5f07fa02ec0398e7481b321f448b801b005a216c07980d909863a6207ec0d702be029400d802d06564f4c17181a5034e0f1407980ff07ce047435b80fc823b113c00d809f05c6057c07d894f1136240406e817481fb0f9c1ee834d034a00b417181a708ae067c0a383c5065619dc011888b022e0c3c0f390f101fa03ec08e40fd85c603ec451885911d6241443c890701fa130c173411d805a006c0798457028e0474450885710ee23c409980d91c9d0476016801b01e6113c04f811d04ce05d63c88d5e823b0b044418871109e221c1d8831501fa1d9c33a879c81ff0694016801b034e03cc227809f08ae067c0a383c50cee008c57682cd113621dc441884f077e1c54445906b01b60a8408b887900fa20ec1ad8cdb17fa356a06bc0ef060e135406b8c1f01de1bec0d3886881af03bc06b84d5014a0a8403e83070df603fc60f8175023a03f44564175805a008c08c83df07d6079c3578679061e222c08b411d860e0c7406b84d507ce03bc37d866f01fe307c35788ad034a1a348358c21121a04cc160869706c20ec463440ff833e307a06bc0ef180a03bc06b8c1f01de069461040d781de0c1c37e815f08ae00b40a78175067a035c23f88f506e603fc0a3836481af0ee40a78457005a067c0a382f1034e053c00d802d067a03c40cf83c5089e027c1ac88d110de240404c80d71a9204744594359889e28cc4bc411d91a221bc1ba8099063a03f408e433d87720c7c1bd83f0823b21bc227801b029e027c01680f11202035c5e28d590f3602f439b811c8337053c0168457028e0ee4227801b013e0cf41a586a911a222cc47480a903350cf61dc82f186fa0d0a0bac0ef060e1bec0ba890c833702641518d4c82eb00b40a7845702960bc41b082c1060e19bc0af80ef0046066c23f819f034e22cc43783b102660cf418e80fd0f521e943ac877703ce05d4054835911d1066e0778307077e2ed41b68c1e81ff0c5c1fb819b097a218c4a880ff099a2ee21b6c361089e006c0a7809f07f200b41fb819f034e0f1407890fd06da0e044508851062e035c5e2879b0e6e1ebc3ab88a8870304cc0548d4b02a237c21b6c14f003600b4078889f10aa234c09980d71aa637c405d8e4a85e30d8416080ef060e1bf4337815f00460db446188d1033e069c1df889d10a60ec4099833d063a03f43d387a905e21ddc0f3817517a602a445a436d81de0c1c37d844f0036053c04f80990702307c47183c521f90c1e0af82a708b2113c4938987077e0c1c18f836d176a0fc44658b5b0716225404c897b0bc217041568da487030a8c10f8d8286db0a9c49380ef06da0a9c49383e702be261c07788950e8e307c0cf83c50d1a22bc835890f02660d846ff8d67015227d462a8c6686db069460f430791fa0a9c493815f130e03bc1838c1e86cb0efc8784307833e06940d388af112a21ac1b9831501ae1eec3cb87a3067a240c487415f81de1b2c0af86af05d31bbc374898482bf0294077815f060e0b8c1b2836d1b8e0ba44b6436d81de0c1c17186e902be02946e382b086cb25343748948860f0c1c37486eb12b90c1e4bf86f512c1057e153815f01dd0a9e15390fb060e02944b682e3129a0ba61fe90b512750ac615882e886a324f44b783fd129d0c1e15380ef0e060b8c4a4830721f6259a183c0ef0e0602941fe82e9a16a24da171c3f90ff10b561c19206859f0f2c9a842b192ce0ff44a442a781de0f346024267978223c406b885e814b03bc15380a5127e0294153838901de24b40afcb0112550296052865b04ce0ac40a7815f08b2113c00d86c50d7e1a642cc426784ce0294158814f003600b416742a784ce0294158814f003600b415382cf81f20b8c07842a787120b3c15388ed12560294158814f02be03bc1fd83f915de0e8486b865f0816245a167c0a502be1292153c0a50562053c00d802d04ce0a9c17180f9059e0ac40a7801b04ce00b405282a705c603e447f840b12990a9e15382b1029e099c00d802d01e20b3e158836d11723f2a153c2b1029e099c00d802d01e20e2443688ff01ae0d9473c83a112f24da4447426781f602961c480ef180a0ba415880a505aa243c133802d029e115c0a580ef059e41bc457813317b230f433382a685ab0ba4133883d05aa1b04163866718790ba61c480ef180a0e2449382670946057c0778897187a198c333891d060e15e460642d584ce0ac40a780ef003600b4326830701f21a043328c4d1879099e01682b1029e115c052814b071203bc1338927125a1b9c49582d505d217542a342e981de0e2413382d5124e24b4373892b0c9a195a16ac8310561099e077838912b6099c077838912b625ea153c3f9162a1ef2052c2b1029e0e240af80ef003600b4052895b054e0d443518381256203e4360897a854f03bc1c482d5014b0e2407783fb07f2435c4bc82e9014a0a9c4938b5f12550296158814f02be113c00d802d0702199407c86c5070a02949b4854685d30ac40a7868d05d1128e077879909451a3622b802d02961a340a3435186a21bfc37989888f3315d443983070c9a1e62418c14f0e8d1e66158814f02be113c00d86572662029232bc02d0562053c22b815f0702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eb47d18fc70b7a0dec2ba84250432120c8639323010a082a1b6c8e311c223742f4837086370ebc07441d981b203a422c860505aa036c22787230e420c6c2ed836d03b226044bb88e912de0aa41aec5eb06e10766372835d0d2a07644b88965055217b41b8c5bd1f8d07660f485ef0242211c3fe81d912f649d44b341d98242211c3fe81d912d215f4367436d81d21b9418ec97f11ce25d44b682a90aee187218dc45901b2181416a80db063a25fc47389750636261218ec0d90e42036c18e43678152388a18ec6e5063a23a41aec457089e006c1fc802d07ee0fa429381a5033e12d404f8875028e227c46d84fb17d90c7622c860505aa008c856831d12e225ec4c081e90d2a17bc1da8121192a211c0d3819f10d22864456431d85aa0aa418e85eb0636388c054819f115d0c7615489770bda388c054819f11550c6e154844f0bd615f418ccc511f8504ce2cf831a81b303641df813285ab0fec1fb83d885a707b4153c59b0add066e2a482a50552248a06cc38301b204ce1be80d681b30dcc01190ad01b611642278133130a03643018a330dc104ce07788e712fe0aa4365867f183e06940cf8b1d0d1a22c40cd80a9122204cc6fe429f92a60a7c26b84d112bd0a7e431836d10d507ee0f592de8383115c016814d032e052a0afc075088104862f79276820b1a1c85640d7854e035c49540e981ae057c4c440db88b2113c1fd83f7038215d4884812101b603a403a820105a607ec042810512ea31244b988670df60b52082c5750542116422783fb0afa15dc4c2886b12d2035c2ab85590dca178432286690cd60ae44a588fd020a249a074c575053e03a42be8ab512710a7e227911a81b704841fb83fb038215d4884844f0636036c100911b043315d40748577156a24ca074cab51269036e22c844f038215d418d85db02420f4c1fb83fb2212006c01182d301b6028419480e9056e42b430180c71bd6364c7028d5104fe2372074c1c10aea0c6c1e9812108b2113c2ed80db003602841fb83fb22120b4c0fd80e90bca0cbc150802d057607ac10c809d018e38144b6820b264244ec14f40db8aea0fdc1fd910905a607ec07485e505420ae406d40e9810a2ad206dc01b005a03a414f80db041625b206dc5770a7a1504433894511f2036c730420b81ae1b944328943123a23dc328810586320412090c3d307ee0fec0e0857522121164227801b12e204844bd831b0bb6259c2bd853d0a8224dc55a8201013a3cac06385611afe3d0c10580a08637116422783fb06ba19740ed8374824325fc06b86e507ee0fec0e08575221225c422c844f0b0215e449b8967156a01d410080850aae156443485e10cd219ac18e82b9129223ec0908922820b0d9c06d810485ab155c2ac831d0bc219a433582b9128a23e448f812189ae0d9c09042d38aea15fc2c4858512e60d7447941fb8aea24d42be857712720d7449941c183820b5419482b305720b4c0fd820308b2113c2ed82a106e2035c37293d30906148c2d1859b0e460ec430191bd071216f448e88dd12d2259418d85eb10650e2606b86e51246238c4bd890d07520c6c1aa925285ab0b4c10681fb08b2113c0e085db00460b541e98389056e42b4150807d089e0fe4011802d07ee4f4c241842100e62e5c51983df033e069c25a876887a70df40524389889e120c16985a3180a44c407742d585a607ec22c844f03820a8400d80a105720acc16a837192fe25b449588e7054e1b941b8861d12e90dc615386e507f60fdc06c8573130a179c324831b10650b5616a8db30c050b5600d844f0142097415c82b308b207042ed8fdf06e2035c37282d303f60a841fd83f70ae60b54491891f0c3a247216ac3f707f60b4c0fd85730036113c050825d05720acc22c81c10bb63f7c1b880d70dca027c150835507121c8c16a890d121218744854389889e445a1b8c0d711ae0d9c1aa88d311aa0f5c1c442d383820df41694329865223343af88c68653153c2e085bf12d90b4e1fb83fb2212116422785db054e035c4bf892b12da25d415c82b7119a239c30185bf0bd6415a0e0c459089e0fec1fb81c10dca0a9c06b815f1256262415c82b7077e178416991090aaa180c31386dc85a711641018595101635da0e0c44f06e243344bd8c5112fe0a841fd81c105720acc5eb892311c619ac1e941c192fe116422785e1118e155c19481c105a623ea1e9c8fb07520c6c1e94371881603bc866842d06e20ae48984371a19a116422783f70bc2155c1949009038208046908ab5127624e445f88ef05a70dc4169442d889e3142205c44f18a216ec1fb85570402076c55a88491276170445f43b187f6191432786470ab625a21d7c71f27a50e2e2f589768713481c391438381ae0df629493d286bb0fec1ae437b876a20821bac5e10aa90dce38b93d286db133c262436b813a28721b2c3f909cd074621681d086bf2654243435986d60d7a19ec6f7143d0c560208b32860f11941d742f18cb612e2173c4910a210b361df93a681af1ac406b400180024b1a160c2371855079e09593b482eb00f49e74141808e2dd208ec465188d03fe2328c8281fb0fd49ca40dd84864afa06cc3fb07ee295a06bc2a701de03f406b891b0e02248a06bc15f054e03f449680d71116246406c81a305c6006c016814105c6245c0d1885b098603ec47680db1d31) (ReplayFast.packedGroup 6 0x3a72014cfbf1c8e02ec6f04023a46e1f9c08e401b81b2040c4918085005e02b4081897b01b615d41be80a501de006c0148023005a0fdc3798981187a0bcc17f807d173a0a8407c8c7101ad036e2ba83fb07ee198c06d4103815a00bc2ba837d014a03bc06c808507f60fdc30d895b00fa30f4331910901ad02b61be844f116d00be1be80a501b20484017891d015a0b8c48b83fd216a2452056c0d9015a00bc4768121123a047c1be80a501de4f4c042845912b6249c34e906f062e075c452891707fa2454445891902061224279897d0dbe26ac498402f8242047c056837d014a03bc9e980850e120abc03e813320de30f40eb86450cb6252c47e8969115e0ff415f8313075624e444589570cea040c0cd897303b223941e4802f0382070c46590e90566243c1a786851f2a0e6c44a402f83d600bc00d81e50566008c5e941c1810a0df4052807d187a196c4b483fd00464f4c83780b11e1201cc0e041d983d217ac14241c192d2021434e837d089e006c1e482b30dba0284465908b0b7e35fa0cdc3fb07ee0b4a099c37d01de1bdc05280d912b60b8c85a83508243047c1be80a501de03640428663024201f461e90fb12b50486042866301b20fec15782ad117a076c675411f81b2248c04293d306fa03bc08f897b0de6260483788ad07561a7405688fb0626075c4a4888b12aa0484081848924d213cc41c89790dbe1ce448683c9069e066c1e8411f86fa029417182b106fa43ea056c37d01de4f4c06c8085058e199c61e811f1246260437980ad12f5047e0428667058e30f41be80ef27a60364056895a81f30aac15788c681b3047c07c89f3005a115c1dc814b089e006c04f80d9010a4f4c0d3801b005a0cec44180f315d903e608f83bd0772008c6bd844f003627cc04f80d9010a0fe41c680f8823f021408f839106fe0e34227801b13e6027c06c813327a503e658a802d08ae052c00d8883114e03e4482838121fa2362099c02d08ae052c00d81a7033e04cc0788883114e241446082672209047e08f844f003627cc04f80d9010a115c01693d30e3a0fc40cf831f0382051c0998aed1105070600d802d22ed04ce332801b07f200b40d38414823f0214099811f01de070414e81d90dea1bbc4af41d9871e25720e0c11f0542029403e80850382199461e80ef12c62604383933b130d070608f82a1014a01f407780d9010a25044a486f50e0e253c4a5865b1879047e227801b13e6027c06c8085005a07040eb894f11061a3408f80f907ce2bb20e0c0ef03821bbc1f3844f003627cc04f80d9010a115c01681d71296220c88e82ed01e6052c57641d7867602120e0c0d9010a0fe40ee411f9252006c01681a5034e03ca06cc1d70dca0364227811f21fa0f14242411f810a1fd422c844f07f60fdc302860324c244242cd848081b31b9404282cd05aa076414181fb04320bc424c86e503b20a0c33f82d5010a0b34227801b0382027c05083770b8606940d081970f6e175c14f80d9023e0aa47d841c1804609dc856867f010a0b34372821f17d60e443db86830772070462c421f8546388c6d38f55063602a404c821f1146065c43c42838cfe0b5404282cd089e006c01182b9056e02845f590ad0636086417883e705060ba41008319043e243437789128433256447141d9810a113c00d802304320ae415b80a1215a0764153831b8d460ee41bf8344854f0adc16a82cd07ce0a9c47188e511d2238441185e904060ba414142a785aa0b3415382f185e20e2c4c042f18bda17bc4b841d9814a232c41185a30b3e0762153c283054e0ba410182f1121e087c18cccfd1c3602e46ca42e994f2360411b8d94854f083c10082f114f2243c10f8d94850738b46da80b91756080453c421983f6021410c839106fe0d3416a82cd053a25ec4b9898711ca243c46585e903d20a0a14ed33b0109086616a8085059a0c9c01193a107e242b41de933b12f625cc4c388e5115e17a41548366841708f47ca41d9918a0ff445f41d7810a03bc099c71d27a504864bd84c112a903a602091ea81b7442406c40858706021206bc0d712f6036606b89710af2259a06bcc490aee15f44b44085810a1164227897f01b24ab406d82af12560eec07493d311161c5c06b863b146642fa074c08508b203640f5844f0c0203a424140db81b630dc22c80d9255a02140f5844f27a6120c07487e50c02222c1be80d681d30fec1fb82a681af07ac011802d01ae0c9c0d3819f0ed1036601180db010a0fec1fb906512ea25fc06c85e913120f2414e80b127a614a488640d9810a0fec1fb906512ea25fc06d844f01b204cc4c2857d063203644bf808503d6036c22782ad055e233449581db064e314410a40d992fe02140f580db01b20abc96f892a81b302141fd83f720ca25d44bf896d0aee116422785db03d6036c7d68fa31f8e3f0c19485451cba3c34488820903ae343447f84271276168c4c280d9229a262206cc2e907661a6c4179226810b116406c860505aa03a437281d902660c7422c844f03b204cc2ed80d90c0a0b5406d831b033602144c0897711d20d744b7408581b2116430282d503b204cc18d819b089e176c07486e501b61a541b6808512e2259c0f485ef024214ac7d18fc7108e14f459b408581b6116406c860505aa0764099844f0bb60c6c0cd836d0d2a03a437283f70bda)) (q (ReplayFast.packedGroup 6 0x14522eac11b1471079e058801303cd17062e08cde87ab0f546e645d18116169c3f6850080f7059c09582d7250e01ec07a45cb8a8a02ba2e1c623198d17060b28cf48b7f0a2c938445784a20b4422b4373811e1394945429d9f023b84821901b1e66351c1b9805b1d3e0a747ed45bd9f0a0cd4772459f82ca3a8a2cdc4a115b9095611d823f1e2500f612a803c8b333b440bb8e868b2b3b447e58c291ecd162601c80371cb5161611d82511eb5125e24b86e90dde298a174c2e90f99134e08d84d28b03046c270c537095a138206fc0c502a60b4406f40a9815217da2bdc6ab0af50ea61a286ab075115fe86190f68afb4f746c8457b8d5a075a06ec0c501b915e63e089c68aef1acc7dc411f84fa047c02e8561088a2e8a2b9d1f7091e03ca22bc54508ad06ee59c89830375071e36681c6823f109408f441b8d7217821ebc27d0aa90eee1dd90ee81cb106c97b83d681bb10a430b853f01ba03943bc877b0f96200494a84c10b2113ce02384f28ab7185c227434f8e4a1ca48359323069d15562148a5a835b05740d6454f885e14f4074454b8ac212b458f454995d63f2a29acfcb02aa3b42071d1af2605002e00580e2807b00f49ea452b9f6e10f47dd4511969e312a0fcc14f03f113ee2178a1689e7151472b923689cf169c01144d988e248cc29b44d597222dca268c11515cd13162118aba897b10f46ec44b980da310c9db93a303750cfe79a8ea105a23f7216ec53f05b90ade4d182b6839b485c0e6414982f60cfc0a444a58f1a1f52251c45306b90da615583691f29125e52f86e714b9123601c800087970f2c5068ac4827308f409c42d5962e1b6c35381d6838f09ec0e3400185a208dc27282d5066a054c8a180010ee5071e2d5848d1371055e16881570efa071a249c5ab04fe477c246c81d0be9122652e86f314510d66598835909121c2c37c8b4489130d645988ad30de22b3a0a4c15d02910df64fe837d13bd11fe5798af70dce2bd21d4c3a9068602540eb43d1a7220f42230c0971829112e3088c3485d3023c1744417846a112a117c22f082d0f2e38183ca8773119c1dc42498aa2092220ac42b0829102e17f840a88bb07ec9e544598a9618d20e2c2310389009e013853488af011c95d444f88ca2962225c60d0c4110b6218870e882f184442e4009846a002220ac0371711102e1848b5287fb11ec55c43fba8022ab20c9c26703250fe64f586f313dd0fde31486370d850fa622e8496852b1f6c14a43e188f21db21e9c70107a50f665968b2b0dda2b021adc8911102135c426434f869e2a54542835b15a10f5e2498030878b262c4ed89e086c30f1454c8a7706c22a221e9c7070e1a2b521e8d207265e0d0a1e6c793079a2cbc3848ac4879b1c0c38086fb15850f2e3748701158d0f164f689d706b627421aac9d9139a274c1aa89ce877f294c52886ff14490ef61e580a48773010442043b3817e3ed21b1c67d0ee10ab60658362854b0a9415682ab054629ba152c3b3142a0a9451443b3855e0aa4508429597520a54302434f94fa2a3c1a78aa2876337645788fdc875f0f2c1e38604873f3f8c6ef81551dd10d8e30f814686b32cc48628b290de62b021abc363258a0d645438357152d0cf6246839f131e0cf437d8ad686c70f341b192c48757090c1178f5687531ab41a24397a40e4cbc1a240018f0200021c7c3cb24c10dfe127837e87171b541f0926c8713014c16d816702462c121c1c28d07be0aea09ec155047a04f2090c15302410e0661383410dbe1c6a1bfc54101d3119c07440e580860b4406e877f01c9050612182d1028105de047817686fb1bcc4ff4121845e04821bdc24f169904960268129108a0564972817b024905de02181b5066a08dc16a80c502ed0dde0a88c5e822b045425d437582f203ba0c3c1870db10dce0b491fe86e3309c55484f10c5615621b6c69d0e221b0a1b3c71124c10d7630187e5052903e607c86c286a319940ee86c2869b007c0a24349886e37321a0c30321c21f92124c2652115082e124820b19d90926124823319dd0cee0d681b1064a0aea0b0c12902c10ca60ae834102910c7e13f8d8c863b38ec04e8d2c863703140a980e48633382404e8ce8862f097c94e411d851e04743f5431382de463a178c56103810bb67dc90b91e1105de398844b02ed0ba6021924885c738fc04e8d3885ab054c062808d036a0cd4397876f22850b4e19a924a859b091c1218fde85834ecc92042bf856a180a15cce091c4e38541658e2e856f033c2e542b1a0023ce47f082cb1f0d0a9e5779002853f09dc840429d80860b02142d2af1411070602e81c085070774278401b8036174203fc01b00fd099e00d91a0822b006c08a421f80362b8210cc01b082d078e00d81e283f7006c5fc41e9803617f20f2c01b226d077600d869e83b3006c46441d780361182018c01b0061070e3e687c10629070613f85ab1745066e11b884a81af011c06b413789ca1362099c6ad0691048602182d10389047e0238bb6823b19ec30340af846e02ba081c3bf0e26498207cc62b09e103be0ac934681b70e5c99e40d9a51e373206bc4650b5206d484a87c70f7e1e2c3ad81370e5502b67d88f9b093a39d2052c01b22b61e5436f4085807a054404d402f805e41247dc8611209d00be0178fb70c123eea017c60d0c2e412a016cb6f01ce) (ReplayFast.packedGroup 6 0x26946dd431f9b8a37341078cc70406376c6dd842b1af2131484a8dd70f7e1494519874f0f960c7a222cdc51b9a353c6af8445198e115c6ed937f1bae105629b87d50e82105222bcdcd1b8a357c2158dbb076a1efc3a787cb0a6e375c2928a33063f0c7c52344459b8a373402f85e716fa10fc6ef8ad91b7610dc2508dd7084612b43668adb0fee2b92216c60d09cd094621c907e8397011424e80c5219e1012005c25105a2002c0e5441797220ed21fec3d7198a36e42138dc287af0f5c21584311b6d0f5e6618423198105c60b883fc87ab139414343b588ca49ea1a7c11b093a0bb60628153147647f440c4281999610c46de4127824e10bc2198cc4824f36e421a8cc081cb2f346db405f80be03942f385ad251e331c6a78dd91b9a02f402c847b1b3e049c1768ddb08d642449bf825b0a52375c14d82811bbd0bb69478dbb007637646e68435171a182429e8307213630443e3822d101a171435893e11b5e1acc6ef83ef0a520cec0ac834e824f4a3c6dd8dd91b9a10d46bc80390a820bb46ed909126fe147c2948dd71bbe1b3430786810b2220043ff88050f821f7c3a081270c0d0bb66bc8dd91b7600e421a86091a3a19b2140d0b702ef183c8c24127880a01e422184c309f9039602f85e702ee0a0407282ed017a38bc71f803b08660a8c85c90bd024e3902176cd1b19ba34e46968045085e0a8c85c90bd024e34ea151c2a1042d0a0602f81770bce353c6ec8d5f1b9a02f413e8611198e4bcc21d82e50abe15742508dbb086e011421780c3125e29c46bc8063009a120410c41c58a8216448a0840482ef017c2f38177050239d47108fb11f6e3e6c0568045085e0394683811b00b207145a882ec838b071484d40e588da02440248067087620940724281845e09642f3938f068e0a048248ffd1d4240c469c904d1e6a169c232860b280201142189179045a10b40a7937c85030a8c140434784b247fc8488261034a15fc15d42a384b212842ab82a31d463a6466e8ea70c1214f484d842f10350a8e12c8045054634b48198f2d086611946088457045a3f540b4937c8547011412c849d085e0a8c08d83471e6e41442a08681136242c45854347893a182429e8b08854709646748d3b182208b4128937d02d23442140c2591d0e3c747178fef1a36400c021843502360164307868100f2173439e8fff0f0e47fc697815b0b2908be23692e082ef017c6cf8d4f1bb2357c6e684a11b7610dc2178177198e046c02c822f1bb642442948ddf0c1e1a044d990b1161d08be08d8045085e48940e2c7c90e8201e20bbc43b040241ec2fb411f88ca115a06cc62113e20a8c503405f80be03649478d4f1bb2371408f937f1bae02a45fd8dde815310a402e91130fa21fbc3e987f10ac211ec30786cd0152306208fc05f251e37146ec80d90852179c2f28dda815f1a042e6405f80be02bc140846f2172047c71b8e951e5234bc05e80431fa6348c16892d3104a053c76b81c51ee5047e85c822f1a62047c6fc8e3f1c76432470480450c221584061411f9a5e0fd485c846f017a01740bb827d00ba18442b0811f26062e8c7968e5b0f9a11141a3422f88e642e41da8e3f1c1208bc70a43b59a5e0fd485c846f017a01741da81779a723cd44128176876b18442b08fef085207047b3428180be353c6ec8d5f1b9a371402e827d0c22158421492a517461f3422287c116e636ea061c5410b1a1012057c05f01860a0469883b5203a38dc80f8e95017a169c02280af1a450ed61da82a10bce00bc6fc8e411c7e0114232853d10590ed623682a10bce00bc05e827d076a412475090311a72119496992f1104a47340a78169045a3b8c3df8fdd279a3e0a1dac27d0ac2296c30f42819fce3ff41408e411c7610a420b8e1485030a842f3802f04fa15847f784290aaa187a061cd4f1bb2376c6e683d71b8902be140917a80bf017c1da80c3203a3e9c6e28e371d2a09646978f291fa602bc7b940c39a6216ec1ea84d31c4239d47db80ad05da4c0c02280c289a74a84220907a87ab11cc6a78dd91abe37341ea937f260615840228dd70f9a1f4c3e887d5095a1f043f887e90ea6271c20284451b1a0c7c0e085f92566160c27a84de876b017c7f38dbb1f3642e49508d1b1e3a3a1c7fe84d31fdd017e2f78d3109420ed402f901d1f4e404480f8e9504b209d429e8609008a155c56e866d08820a0611692f080bf17bc1da84a11a62017c8248fb71d4240c42368259093a155ca008add088201d45d088250bd5017e2f783b51a62017c751802d1f723904022825926063cdc061c7cd0a820a0202fc9f1057a08b406190bd25e21d54674878f00bd0ed66988d4f1bb2357c6ed8dcd1b8a10dc02293d726050a063e0840480bf188450384730c1215842d385f1076a14f4232909523561f1c02e805f101a2d7414046218a7a11945e840e381c647322e6c53f00f217342c8461f83823e122f7cfff1ffa38bc7f38fef085217ba30ec1bf00610cee1f793ef0675066e24d819a8c0f46e46ec40af8a8202ba18dc763063515de7ca85771f79174627285d08bfb42546bc45f79c0a155c2cdc3d50b3517966a78ddd0bca37122fad3cd0f7d17be55b8f668bdb1e0c5ae45eb87ea0b8c79a805d02ed02be057819a8bd309347a640afa6aa02ba2f2cab71b1905de7ee8f831dc605dc75045e18826))) (q (q (ReplayFast.packedGroup 6 0x498a249c46b20f111662359204843f11ac10f40d7811a035a178c45925310ade2d38bbc8533056415b41c1860e449c015937f04a21522017c001017602a4104802e80bf10bc3048d8900be17a2017c0010152179c14082990b5a124c7a892eb1f4e34c40e0937f005d0a662f382f1040210ec7a88fb7094202b414c827f085e29c2178c4670926038a02fc05f05e21f342bc8e6489274dfc4df40e39cea3edc7d38d3101c50a061008f9a824f049c140410f88a205f4948810f0a310cee0ee86be85e310a417843298a520cea189c4ef0651094e2b08a048153139c05484930afe00047da91271f36119c5be8fbd06263e9c9c18fb90c16094a189cb7d1f7a1b34290843f08f628d426a84ad0fa239d43f785010a064fd41898ec08aff139c2bf80008b133efc02f8fa88aff3e6c7db8f090a8210bc18a87c70f16477c7a8449389ce124c0548ad9224e0002129c0411e123ee42d382530a8a398c2e4842310123e9c3e185ad015a48da249c49309cf02ec00044938152139c000849326fe02e46848d0b1a0210bc1298d8889cf00047848f9b1f6e119c2a0842f23721efc3e5805f1f4e10ec2d68481015a1284235855715b9124e05c8ce288af12b43098b2488ab02ec68340a9800202a42ba8455160e01cc22b9383041e34d222bc20f0b85115610783078172346a054c45709ce0c1c054849308ce11542bf8b07203a16b469c457f8926119c22a846b0a8210bc18a87c70e662fec2c6860f09fb1a042c8449397f6124a054cbfb1e764fcc79a8f330b5a02a479444e788ae4dfc183c4fd0aaa0c1c0158abf04a63ff49a5880701721f2c68d805f0b5a13da22bc4e7094215fc2358bfb0b12124c233845508ae2c1c80e92e11a71115e235858d0a8210bc05c860f062a1f1c3c591df08ae4b8467a44578bce406c13a86cd128e115a2c6d02301724b8469f449388f63ff47fd90030c1e1b342498f668b13162497093f28b13396c7998f1d1e52160e23384d48aff13f42aa830700562afc1298ffd2696201c8508a3f1ecd15265838d4089cf4dfc27384f509fa155430585488aab41241288ffe8a93169c0158abf04a63a1c414814f02a215241f389f889fb3cdc0158f1c89ef3f9c015901e89eb400c015905089cf4dfc1f793db0842031c78e8e871ffa3ffc5bb814f13f205421edc72707b61ca226fcf291e663cd45418f3a89371d443e68a4688af0b54589410f821e482222ac05d235609f220ac47b01160fd4919805e863f02ec685429da1c64d4c07a427d884601ca01ec4690079094621780c6839701f45c2419b867a0d5c7f140e581ca10a46b64171999a330c66084c5199102be6669095198100e601c80ae82cb108c98941159456418202fc4292605000602f81150bce4a3c00081651c4238ec0b890b9094238bc7208e1505324324306827b14e505c60b28e3b1c424a3c6fc85e71c12128471790c9085a39046978e271c2a0a64168827b25da29a20b2c16500a24c2c13190b9217a19640a7822d09ba05c423d928f033609f426580bd1a3634ec6888cdf19ea34dc1f985a708ca0dca0cdcf9b1a0e39d47dc8f951ea23b041da827f0be9059626e816502e33ec405e8d2c82cb137494781cb09ba059423684cb02e234bc128417182ca13742658171251e128423685e7053a09449c18299033609f418f849d1a6a29c20cdcfa71f36341c213819a84a30444128431f817a346a14ec4cb02e2108421c819b017a348c67a805d23b6126c4dc419b9f4e340c7ca8f510336476a128c17109a602f47d38f9b098a3ee20e5ce75017a33720b8cfb5017a34da0b2cf09017a1374674400180be045494782510996083c0008e371bf238ec66a84151c79000610784cb04b2094494781651a5a3a648088f2d205e16241fa8fef1a6a05c48198d2f23fe3f540ad8f7900023b6a0b8c2591e5a3fbc04585a708ca151484a87c70f7e20343a787cb08aa279c94a92a51db613dc0ad92b326fa08b49004165841e132c12c8251251e072c2dd921f1a5e47fc019815b063e016417681651d3e39ec7348e4f036a08dc0b84165823605941f98431053a1cec29b845682cb3fec7e58f6702ca3b42176cf1d1cb6127417641cb841e132c12c8251251e134c02c858903963a8c80f90431ffe046c215873b1469072e265825904a24a3c20b81cb1d2a3a7c2628e8683974a3c12882590996105c2d3847b0116046c26f83f3093a1194218935f0a8a194c3e387bf0f161f2c0e58a3509ca3b5c0ad937d045a212c7b941cb83964df4116884b1f01072e0a7815b03963b8226fcfe7082a3fea20bcf1d1e52396c20b8f3289a734dc6748d231a36131469d44579fa63b5c0b28f7285db162472d8f331e263ac408d82ec863f337469b8ce90b82344208ac05f1a9e373408a831f0b5a331c21c847b0bce02ac9ed938302224fd4946851f1bbe376c2318dbb1bae182c1f984310d9a174457b8d69221a463a222d3831bb50c7e21c8dcd0bce4f6c9c1928d1bbe376c6eb8dbb086e128430586cd16262b7c3fb843105ca331a08acd4f00be111418f84571b3e2e2c6e28dcd16fa10fc025812922922b646ef8019003a36ec6eb8613022a108c90d44579b8a3734107937f198e375c29b87d10fde2fec6ef82871832138c272816f231e35a218fcdc51b9a0c7c6cf8b8b1bb618342d382091af2) (ReplayFast.packedGroup 6 0xffc2328067005e00ec2188e0508061f1c3c08d79019a3632033cddb07fe00bc05e802f00ce10c451984530b82035e6ec909b0a7a1f1c39980d6815f149414283e704ae042c2f540679b3e073c01d843100b2376484d853d00ce1f1c3e4822d0e661d0405780d79bbe185427e40af870614a41f78b2727de07fc0fa926d0bfe01e45e78119169606ba033d09b0f8e20340338d8d0e32377a033c529224611446eb847907de4fbc84d87c90e821efc232803b086201641f98d8d0b520b146b481f500f20a6408d8d5e805f019c01780af063e019c057802b005e02ec89340af80ce00bc1f98ccd1972039466183d7257205c423a80af0a4a1efc3e5840f09524a4465b80d7197503961ff8067005e085c03385c3005f03940178127027a02ec1078fb8827b029c4df8160824f00bc07285ad087a10ec25080e70aae049c2179048824f029c0638b7915b900be072802f027a108c093413d81ca00bc09e8a7b08a6018c301855f017600ac1b185451e110d8e01583150f7e1f2c9528fa6827b00ac1b1802b01763c247db80bb0056119c20c8f50824f00ac53f402f81ca16b421e843b0aae5004017842f027900be250802f15b903966ed812701ca105456c8594883b106c5194415824e16c40728415087e29ec03182a1102209bc51b82a91425105609384148837018c30140e5824e106c56c80e50836049c2fe87bf0f9628cc22980630c06157c4d0441b824e106c10780e50829106e6b78d9d098a368220ac5fd0f7e1f2c2328d7908360862093c5ad087a10ec20a85f680cf049c033841d063f029c295831f1a5114ae05384230176031c685431f863e09441ff8d40883b019c09380bb0056341a033c067024d08668208a352039019e033820102c1019e0338423085e00ac10c8a7e86c702ec2c44219887a04f605d813c830f1274750413d80563eda033c06707ba0494015804108ce02ec7ca8f51027a3b02033c02b08ce128401792e30f7e1f243e5874d00ce02ec0c385251f4e11d402e840f09524a4468980851ce9061e05d802b1f4e28d47da4067809a10ec497806703a6061a017c02b005d061e015802915ba02ec29e852a80cf019c21d83630b9a10746708219030e41da093c1271bb507065be81c08c6b28d490e8ae2824f18d420a83d707fe049a0c3c52525b2061a31ac6450c6a191c2e28cbc8c8f16b46cf82090b290f76094805302ce0e2416d8d6301ea300c6d6866523060f7488c85c687ff10e41ff811127b6114c58d46458c6a331c104804d08ca19146cf859508760b942e684a90232041c8dd46459aae35642858d608c6b08042e1456582ce49fa251c251160d01c62b29327022201c4251405f812a017c00d442988522da2311c66b24622f5c17c863d096e3e5a310d3452485187e440888509822242303c26b09cd17d623585af133a0e6c2ed45f18b5e17a41c0826509cd17be331852f0ab10a0e14181d68bd70aec146887e84330b9410c92f28bd31c6c1a092608bcb350c15a92428bc310e458d45d188d616bc60383810bb5071621781c48b9f02ec7dd45cd8876468a2e4d04f049a3772291c49d2001145622886d30a46145428c9153022646222e0c5230b82121a2e2c0bb198d170636985230f62180422885e08b2b36ec0728dd913363632285c42f133513be74a8a351d3d135623284d489db108c217902889d71a0455244bd8a7e115611d8aa68837363420cc23b0ff51056211842f097a37121ffc4390aca120c20c84530c02142c0554039886a185401c41c18da6148c3d88519090e11442298ba90a2a10ec300811307fd05f669a8d1a82ef097c20d40e39da233ec72740a99e3a127472d405f89da13bc92a86d0805f02ec0564029814e000405c802901c6017a014c0e3014e000404b80a9005200bc0be8203017211ac12d85e717f634e485b829b02ee34fa0bec02f014e000407180b91a6d038e053800109d6119c04b80a9005200bc2f3811525f605f410080e3024a02ec7db8fa71ea23b042d584e50829038e2f38029014e000404b80a909d6119c10092fb005e045405d80e282fb029c000802f1556029c000809702f900a6053858d09d6029c01481c1000202ec053912504a22c1c69d4115809a082408a41c1838200a4053800102c302ec7dc40298052165405380010172017e0538455000100a605380a90412029c00085950152013427584650b4e0fcc01785e7022a02ec014858900be170429e8d89062a173c3df81610f964ef451a8ebe8b83029c00080bb1f6d017e0538001017611942e0805f1f5517062328a3509aa1f342e08e768b1310bc2118faa805302ec05380290b123ea43e685c18f822a4a2cac4eb014e00ac000459182d209749be457f814e00022bec6a30d7e1994331857c89d715fc05384eb0b1b025c00041158876019c17292f3022a021a275c1c1014e280400041c1814e05f610080a882034a3c292817d09d6056c0678100805f029c00080bb014e000405c80a7000214942c6802f038211542ba938700e51636017857f814e0c1c000402f814e132c0174037806e1cea06bc23b01ad0d3e01d834e8187011c06141c5808e071226cc3f509b115e601b880e8273055409c429da1620a722a4c4250c4106ae22d81aa889711cc225450388d61aea124c46b0491102e17b840a8a0311ac6cc44e788d6)) (q (ReplayFast.packedGroup 6 0x490c15a80711bae36ec21b8dc51bbe12b431a8ab10e122c0a038c0a7017201cc68d40338012424428f846b090610842d785e10b2616745cc86030fca029493086df012a139c0bb816d15da00cc15a887a802300440388217001211ac2d7801100724b841c085db00e2022c9308303119d022e004801100e2029c885924280e3002401c89f7002216bc0179379218601c493092430c0217bc159899c80e300bc9bc846b0b5e139c2ed8c270bca1b7c19e8070805f16bc2e88381133a097c017403997f60022008c00908d616bc5fd8011007246a4028403d885605f201cc00917f6004401c89f7007a01442d792ad08d60a8412d8493039e0e0c876805f24c207740b68aed1132223444886ef00e100f600484a117f6004401c86b90b5e09944ce85e903be4ab435e854d007a014602880bd0b8901c69f68dde80a3449c6cf403d8542073c0ff838303a621fc321920301a212cc1f440398b5e11ac27381db0bb50046004846b0b5e4bec97080110bd22674132802f87ee29045f0926080230024848851f20f610842d7820108d64b8497d90b709ce176c132871b0682029404a820502da2bb401983f110f5002601784cb002200e4004802f1f72237c05e8d3a802300e4017846d22464a3c004808b20fe108424284a11f0a41447ff8ea31e6e410c28f81b507e6039c022803d1dca031409b901f045e34ec02c811b002100f62368485012219640ad8163024e005c36283a9014a0e8c0cf8144807300bc2369123251e0024048825900a2098c32c813309423f7c0538f8520a23ee42de8fff04f20f3c0738a6d07762a42019d0471dd204dc8114009801200bc2369123006600f403884dd090610e401c40718d8a0a842ab821708da4a3c9698825029e08bc0388f1d1d0e3f2c7fe8fe701ba3b42038d28f08ca500403880a91a6242543df87cb099608640a084ee81533f8c73d8fdd0c321a044e181c480e3128479d80a91e261acc586403d80660a84004802f014e05a496982a300e200e626580bd09a500ce01780090066024423680390266448c947907f14661084242851f007a137421c84d3082e033c08082cb1f0239a41a78eb682033b447fd81371fcd00f608586c5251e155c080822f0079042e12a85851df1040636280cf02023e0475b81371ee504062ab810b0d6604045c98aa11da104062509401059602a458640cf823e3c4a01ec0cf007a3e047348f671d6e0d3c67a403d82161acc01e805905da2afc165896b0b3100f667482cb1a3500ce2369123251e029c0b483a725a6028c019822d04ba3ef401e8071099639d47cd8fa709aa3ed201ecd071f363d447db84310c2a16a426d8f071a023e7c02c803d023639ca01cc009005e11b4891928f012219640ad8825002e028c080822d007209b4362907f08421214087843909a6105c08f8127075202940ec81450356067c2cb833d02163e22093c46d104a056c18282f507be05ec85d81a8823f3f6c7e584c51fa5043e3628557019e430c1d480a503b2051422d819f0c0a09dc0878e691ece047c77c410f8942042c35983a3067a02a49918abf212e3094546410ba0060b2c79d40cf9fc63d6c7e58d111fba16a430a918c807311b441281010cb2004c891928f02c63ef47848e751a0e3e6c7da84c500b2046c7d38039264e3eda004c02f028602f401784cb005e050c067809108da098c02886590266448c362930b029e42f4116928f021e002409384dd19ea346c0858d36824f04f485b8126819f014432c8cdf09ba033a0a1d28f00a21284048846d04c6196409991230d8a09647ca8577015a2a7463f8ec082674e4409981d6827b3ff4820810b1f05049e093855b0a16011473441279ece400c19a84ea8013043c15386b308ca411c0048f88821f3f2c7ed8f5b0217119400440cf9da23adc2858ee2819b09e49e640af8c561ad201ec53f0476050a017c0cf015e00bc500803d15b202bc0538555007a1494243843b15b228cc229841d0abe10840e080af005e13dc95287d30e663ff427a86150d02163a01ec0cd007a083c067c0af005e0c1a01ec03d019b02bc0178a00807b00bc7ff80cd015e00bc01e85391fcd00f61838c531fce3fec7fe92970fa21fa401e81290096033c80185210852126442281371da1033e15081cf0a52448c8c8838b2222114c031883b0c0607c4133403d9fce3fec94b87cd0e8a11d41fa8c5308d20a840e78e8710c200f47688fcb02ba3d9c91784e3019e052441d40cd815e00bc06683ff140202e47ff842127b60a8468d8ffd0502400c85b855717261a044de40cd815e00bc1ff80cc81cb14a42f0845302210336066830681af2c444118b0e819b16b421d82e5130612a49ed8483090e4fd485b845300c6147c3028979214e053406680e501ae3ffa072d0051d160f8476940cd819a401a06bc6151351033674883e11da902be0178dba80cf0f9c12b83890bd500be01780b9005e02f405780cd0a4a019c01784311466114c231803b19fe371420184750f7e1f043e5849b23c21042057cddb1b3e033429281cf00ce00bc03a80af090e28cc087844108a6035c36283d11b1a36bc6b4823f066a377c3598aa3153e288c383870d154a2a5c2cb82be81af28cc1f78514819b019c0178ddb019a35e46e284c51bad033606682031b3d033603a844108624f6c06b40679bb6) (q (ReplayFast.packedGroup 6 0x176c2fa937a817b40742198d22809f11b402740a9995e376a04ac99d21da139a008c01101720252008c01108d628cc00480951a5a0044235800925c229ec891802f186502560088009014e00546e6402f8b5e00bc2e885e9092500460088058807b02e46dc4011807a004405c8011012a00dc00480a908ca00ec004825920fe500421084030f8e1e0479684551ef102560088009012a02a605e8fb0812b01d400483ff1b9a34d412c85911e5a3de41658fd48023002c008805880e300ac74e401180e2004400b8009014e0a22038c03d002200dc03884dd00123ec4698903113363de2045c41b224501c60048dcd04b213745d0907f08423f5474c800905c240cc022846508061f1c3c08f2d0b963de2008c01100b300247f740118022005c015803d801240ca01bc0091b9900a667a90a31a71005e0048c328023002c004822f1b99002e6968009802e02e400480292002002c00b800900520042005c0090052002c9478ddc8017029c01480090016005c03a803d26fe10c402c8ea52042411408d80370a6d00f62358111068e377200bc009005234f400b808b0079005e03880168117005c2d6800b26fe083c0458017251e002401490211e7241148008ddd209634c451a846717fd022e0048017005234f4100803d00e34a3c045403388be045200bc0090052005c0388d3d1d4a3ce47dd8033005200247dd800b1bee1eb47738f8702423f82038c0170016002401490b91f7600ce05d8ddc802f002c004802926fe400469e90451d4a4a849bc8ddd0b064082008c0bd1f75002e004802920020024014904f0016004400b800900523eec05e8d3c802f0024014822f002e108c8104017809241c411692a3029e4a3c32c83a7001200a47528465239a1efc00480291f763f847c380cd1dcd002e0048029209e00449478017002200240148d3d001600240148ea4801700ec2c88259001200a424e83b502361f1c3e287810d923ce42a2800b1fc1005e00880090052005c117820f09d9005e0088ba1001200a412c82b08023022c00b80290012004200bc0170052002480040178052002404580a70066005c5c0403380e2022a008c0330021022e00480291bb901c6015803c80a3148c7524033801200a40538033001200a405d80b91a1900f600480290b9d00ce01584a31a89005e0158251041e415a008c0b91a3d002600480a70022005601e8d2f271e132c947809108d616bc0ee8c0121da0e5c141899d0cb2056c6fb8261002e00540a28033075e039a01ec46b0b5e02440eb84cb271e06ac83d90b909ce176c1308593070208bc8b6401180220024848846b0b5e1494294803d0d150046004846b146600240089090802b040c14a4011801200442358a7b00a2002400a907b0842147c008801d264e02542358a7b0aea01c46e28d69026e375a00ac009002a4242012c15902ce03e200ac0090a5211ac2d781d7002215ac0d54011801211ac519800921220044004846b0b5e14a4054815902ce068c045899d0bb630040c08283004a00543db80f6811702a40d28199034600440b38159001214a4037808b184e43b4303408b80120044054815902ce068c0cc81a500de14a423585af011617a49708050811700240ed84e680df41ec29482a10116073c220806f184e06cc1b890ed08b2139c012801d002a188c07b406fa0f616bc95685530a9a096c280836d0bd6180482f80c900de045a054c0090a52004423585af01a21f6c0d38067015226742ed8bb50722060407a40a98b5e1f6c95680db184e06cc6a18ba90c0214bc054406788d616bc033899d0bb60ad4081924280cf41ec0458441034e14a406d8067184e350a06ec665091d0346004846b0b5e029c00880d10bb6033c29480dd03520ebc1c780e79086490a06ec009002204a4067805081b711ac029855318060b6c0f084e721da26ec8ec81dc81a3033c29485af255a41ec068844101b606a41d780dd184e06cc1678ba90c02159c05440dd8b5e0ebc29492ad00a6154c6b18c0303c20754273805f24c218840c940dba0f6034422080cf0a5216bc0ce80db184e06cc06e89790dbe03bc3f283710ace11642ac8025002a2d5a06ec5af24862ea430085670bde1564273866b267e0e8413540dba0f6034422080cf0a52154c06e897901b60db48b684e681bb014c6b1819d037a16bc9568553055a41ec294846b24862ea43008413267e036c06e85d721da077407389bb0c3d039e1cf83b111761a041b4892481bb139c19e81e11fc60e7c1aa40db84ca08a2068c52908d616bc2d68129070217c438d83410bd206a409282cf014a24841cf89bb06b5033e294846b0b5e120c0458441019e06a4068899d0bb6124c12f80db17960d4407a40dba1ca036c89681dc81a311ac241808b088214a403382cf071e140461340cf8542073c2d792ad024604ac0c68603057615a412d929e80cf0a840e785290b5e4ab49218ba90c020a348318567015226ec33481b30c8614040338c0081530b046b880f4811714a42d68201005d0046004846b1466004201ed07b08d616bc2cb859d17321f9428985da806749841c7830505ea04bc0d44011801211ac008803314f6014201ccd35007a3f9a019c0110072002423585af090600cc2ed89e3007200242d780110bc211ac01985db133a097c60084b50906108497d85750942) (ReplayFast.packedGroup 6 0x14a469f40119a6a00ac663928f04b233d466e8ce9008a2e0a007c00919aa0004683800f198e47fc90f80131595003e29280091a6e022466a80011a0e41ec21080031a4611cc1fa831d039a003c1018ce91a3600fc2338011003e015c8ed8cf50f9a16ac11c87450f0e1e845dd809b09c61394199814f0296337a008c00919aa00046838d1b08ce000c691847307ea102c5b68b71215a02c413b8cf517ee139466f820d22e5003e00480031a460004683831d095a335420585e705c615c42b08b1f0c1e010a001c0090002341c66a840b0126179c0368835000634ec848846b27060044663800f150234da008c00919aa42448aa91fe801f002466a80011a0e33d40368d7b08162db45b8800f04722dec18c400f801233540008d07000634ec83d8d1b0082119c23b83f327060b8c2108cf50b56499c13b806d0f0a0c6412d928319be4ef40ba83730e861efc66e8d1103f2026a001c00919aa00046838cf50b56023c933827700da00cc69b84770022204c3f887450f0e3c6418c8259198e11a41208225044e000c007931b0f3e04d49418cde8067002496b8cd48023002466a80011a0e33d42d5926704ee2db45b884771a36004417186090be6157c60484210056425c6638259063100460368d7b106a10e4965811320b500060048001006634ec0088cd50072348c03692d7250634dc66f8477011a13940618d391a360fcc232853d0759030e0048477000233549338277006634ec30685a7087230242af85f3102e1fbc08393068073002400080331a7600442d38cd507ea11cc01c800700ae42b4927928304ee34dc66f84e51a3611943d98cf4807300242398409000234b40198d3b0c1a335468d817d00721f3440991db259a34dc254818504560a7c8554039801200040198d3b08ca004466a87450f0e1f045b98cdd251e331c0448041263203f427191d319be04d49378cf4806700042358bfb1a7e184c0198d2308e633d42d5827b146634dc0e38b4119d2204c40a90b90f0e1f3c66382330fe6001c696803923b503065198d36806700240008cd517f634fc03692d7250634dc66f84e500121b340008cd500da184c67a85ab1332148469640018002179c1b540018012030472080cb001238fc3088e3b0bce38bc21780011c6e4bcc2d680330abe43240618e08800300247178001019e4e140038e15046620ac22540cf80121f4c3f8844b1c29032e0048e3b08d6179c21f938316fa12047178e371c8a38f42118613095a1b3457b87f715cd030600480c1019238bc00480cb04123822065c0091c7610b40b290c90b5a38da064d159087e018c24140c18bce030404b836b0001030600480c11a9e38fc1268e3b1c5e10bc6c440c18bce18348a3915923ea018c24192e1090a485c2108c3b0a5244340609313019207ec26f40c9a28e05fc0308d7b262603246478ac8819303646e2824d1b1103067fe8fef1fce152c7fd40b9879e010e5fd8d3e802308b41268247198e42f4674400b85a2010c18d923680130024008800b0afd029e19d81dd0e5901c627486a503ad01762d380d080b303cc07a80c927f9005e2a48a06801702e400580090023004481a400b80b2005c10780170016002402e93790b5a01c202ec0db0016002406a805d1d26405406781251e4d017606a813101b6005c005800900ba032c74d405d80ba16ac13f8467008211ec0538693084a15849c280c117461f343e987d50c1e1f044e487f10ea6100c97185f92566195429d848b0ce20eda06ac0e70016002406a80cb1c99035606d827f08ce01040048bbf1faa005c06d85e700160024053802b07ce0394100831701aa0f1c2e38e9b019e3962073c0db002e002480a80cf04023c9a072c009014e07ba06dc0e50b5a036c00b800904023dc47bd8b7f1ded039606d80170016002474d807126f208047498b7f1cb1036e10780168197017400b8009014e083c01580db0402032c75786611db9036e0638693173d032e5a4817b108a05640658129002e012c2f380a70ae626ec51080db068902e600480b91a59036e9b780d5a1ee0c5a067d1df26aa033a068c60b1681033e11c8a0a801702e400540378b4e18245b3400b80b2002c00b80cf040200dc210843b149a119c004901113f63cb201bc20f006e00249ed90b701a24de410e90310012161c808842503864c0a068c20f27b642dc100802b006e035400480a7207a40e479882e10aae1a4c06890171fbe4bcc1f39061094200b4314863716162acc35f86ff161903462338541049e055a067c037001240d205dc4310ba901ce27284a50a6d00f627284d8805f01b496b9267106a2aa417386a08023002401b802f002216b4947803d1a3100de01b85252122036a01bc02f001200442d680370176033c01b8011005e002406d80e5014e424403382c3029e059c0d28199034601cc7ea806f06fe124c79640cf806e0044017800901b603942d6815900ce02ee05d80d080cf424403380ce81cb03945b140db8022002406d928f1ba200bc2d680b91a65034605c8d04805f00247f78037017202ec00480a701b6034483d8421005e304c682402f806e02ec06d80d108d628cc891800914f600bc7d840db806e02ec004802b1f61034601b800901a23eca01bc011251e00da068c009202e3fd40538693018e40e41078f48819b11ac2d785f1133a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc09c81511a0e34e40bc936d16b220d405e418582f206b20c0c4c9052602cc001417382e604d20bdc375250605e46f1417381f20a4c05980ff093203cc0bd8d1b1b5a32cc4dd84a10992000c696834506ea05cc210842325d2348a0bdc0f9052602cc07f8177093201fc0798d1b1b5a32cc25084c900060be40bd91b7259634841dc814f02fb11840bc81e682f7346c2108be907724a0c2304177827229920b9c139041611841dc415b88724efa09cc0f31a76346c01580fe826715ec1a5412194aa0aac56340ff8022331a079c0f901e6341c31f813481e70a84079813481ef2fa424140f380fe02e46838011198e03e4235912313ee424483d8441084216bc9568093043e0a4c0598be9106a4554052928302de067c0ce8d2d09c6346c2338d3f1a7233d466f833d0f724d8406e8ce90582337205cd3830171036604981d6817303e40088cc71a5a027e03f8d371a36119c020846b090a147c241842117f601fc09a8d2316e22db4059821f099206ac23884ad09c6157c955840d133a1f343e8822d0e8a1f043f7809b16e613fc0a78cdd02de079a00bc3a90316005a048c04108ce026c5df874b0e8609dc3c5876b0271004609a8091013e42940088d06813f00440098d0708da024404f909f136902460088015024211b407b848301b2108411d81b51a36119490540118172004485c8ce8802334ec2369123012203cc618930d02b634b409986c519be34fc0088cf51a220cd435983cf153e069454b40f399d202e6079846d017234ec07c8d1122460e9c68d8d3f19ea004c30c80ff215903ce947846d017234ec07c8cdd228a448c66f8cf51a3634fc19a81530b52119412540b9812e03cc093846f19ea01fc8a28803036a090c05c8d3719be3374272817282eb0f3c0b9c2d102a60cd4169853282c311ac848840b012601b441a850d0a12107c650817281a300ac6c580d080ff1494848817500fe040408f85a90482033c020802b022a0584077917b085e03c20b0c07f023e05d4067802b02c204520bac07f0996042a0b2c041006a346a0b0c0bf00fe2b6407c41438286045203fc18f0a4a4b5c03f8161030a28cc228851902ca145a0b8c03b084e46c20b2d189027501fe03f81cf05420bf40b2407f830a149c96b818f045601fc36b83c922c501fe29381850a362dac96e9063249e008400f8093002601fa0b2c22b030a2dac0b0829682c70c9c507835682c305842288a3282c3493c034806d030a1474292851706a6129c264415d8a7e15048074157812612e20a5c45b250605e400f80b5029a0f045d7400387ca059c83180030a5206c2001c3e502ce418c16b85b701ea000c4dd90ad25624cd2079c01501e503fe13b80fe82734c2409c413b8dba064409d41498a0617c44ce4143802a02fc08541419b6232fc7ef8db51b560af46d4413f818a011451d875d0d921dac3e2813f0886100209bc3c90149049e2378091024e16cc0ee8c17002a049c09b90b9184e41ec2ce91690b6611bc04881d70d4e07745fd8fe3067a06940cf9194826f16cc31d86390c5e11bc13486b90bc642e41788c26816f4ccc1a583c3016d049e2658015024e34bc2d7813d1a8e04da09ed25f0dc604ee1e480b4826f00542509169027606640d28bfb01623f8c00990710ba604da09dc015094245a4237809f0146004c2e980b117f6067c7f18137874639ec4e18fd4824f42e4093862b0c7a34bc09b813b0ab2305c9c78c0082770054059846f090602440eb836527064e3c60081ab2556176a09bc46f002a02440eb812706ca34bc09d848322d2124409b8131088204f400992a3271e30047f186db034a176c2ce833c827b18ac6bd80b1020a1b8c17b8bfb033e30047f1868f067904c60368130827711bc048801503ae02748ff9091027645543ee413ba0f609842d09298826f0dac00a4135800234f2098d3b7083d049e237809103ae049c26584f0824f451400a410f8b1a039200ac58d002a0392039c33500e503de087825901ed049611b931e801b0034224813a801300248b2412380124322090c00919ad047e0048e40822f0024701411580123882087c00919a5042e0048d4e820f00246fc41038012389a080c0091c2903f60048e3681f3002466a40f78012333a079c009196903c60048e3a81df002471f40e780123912072c0091c85036e0048e3c81b3002466840d580123822068c0091c91033e0048e2e819700245d840c380122eb2060c4770c26071a023c0471326292c26b8a3c808f011c4c884cd1485011e26184c1132d010e02384fa8073185c6be4033808e119452282a906f1005e1e080b48007007c00980f0800300040018033002e3ee423584830876002471080171f724bec2f392eb22b230ec7d38fb1228e2fec8fa8fbd1c663ed40e68748802f00247108f9b22b209dc01c843f08763edc00b8fa6807300247108f9b06be0bac024804d1cea02b46cf8f09080e4a0440f40338012000c04e831d1c5e00cc21784231c7e38dc9c1822f1c8200ac6a740338012000c04e831d1c5e003c6a78a4d018e119c9bc8e370ac2080418c91cb0a821f1c3df87330f962f9c71e83951c8a183c2c5400f8012027412c92a117420ae472040038002341c00190911a76003c663802b1a35004669f85210181003e8b48003801e34ec2d380030002341c68d80110c16) (ReplayFast.packedGroup 6 0x474c00f8147025e06840d1833106b10296004807f0186005c0498483090a069c82d90b50c4a0cec052408b818e022a065d145000903260158dde818f083400e408b800a024c05e80c308160c3c64e80050186102c00b807f01261b8405e830f0cee18cc31289dd250605e435f849f0116007c19e89c507ce06945ef40c3800a01a40c480b0817b0a840e7401d800a02f404f80b1081620d42b8809300fe1b8407b8005016202ec05a801f0126114423e814d028e2ebc00e81a50c4e4454611833d209902f6002809f0162007c00b8093017a11442968bae817b001404f8835013a1f8205dc00517d2121a04fc1790009005e0028179000a024c00b883501332cfc83d4093800a0a2c0c580b4802f001494182a1002e073c0494017800a18bc00f907b02f22ebc00b825f0b421b4200bc0050c5e05e45fd86770c4a007c03f909108d6005c3618145034a029464e4093800a01a482d40919ba600ac7fb408b800a40cc8a28dcd00563fba037cb9328022f5479b40679436019c0ae8f4480cf500429f8f2480cb46040024051805a3ffa021c051206900761c391d08033127405d4015800a08f4048400f8012001403f8ee10526003c6eb846d251e448c0998e9f1f02411c00a90b9024e18fc10f8f331f6a138c0da823702e90056002928f1d3e0314022846d2246411c7c08c89190a1324188808d190e410c23285a9002a004400c9041023a044481784a11a4a3ed40e6901b093a08d430c8b03153646d48bc84af095606e40db8543066d0066232861509f205dc7da82591e650056002809d08ba237a007c0051912003c7da80152086006482080bf002211748178f8100863cca00cc005003203240084019801e0eca00ac005001e3ed41498bfb043e16bc83d915b155240bc00a92fb270602fc04f4015948210ec05e400f800a00ac31f90428013024c002c00908d6001453d80050aea003c0088009002a042c00c8a31019d00160048015021600140b280fe800b003c20480cf001241ec22090910b5e03c400a810b08d601fc8918065000a1f94300835d06ce1b7c100816a800b033c078800f0812002483d8441002a042c032846b22460014094807f0b5e4aac2b785db14ea03341fb400f81fa003c004938301dd003e007801d01c9017e9708010803b03f407880cf085e15d400480150216001403f801d2122019c0a7816702b206940d18199020601bc1bf849301a9007602f80198022050c004400f800a003c2d680fc801f179c0c6800981e200140678009002203cc08f8be5000a4a3c015810a80130024077811f019e01d409c843d041e03f408a842300ea04e421e80fd087e0014025807f16fa04a48a480db01ce006400e84ad0c321342004c005019e10bc08f853d00fe4a3c06d810b018e010418a81150f8e1efc30b824d01321e043e59179017e111c00881390b5a03f425691db081a001c2af82dd0116035400780088133010430b824d089d01e621d801080c74e640e4405f8b5a0012007c3dd000b01fc07880cf0942048c087800501de003c085805f002210f421f80fd04fa108c08a8adf055229ec0318a7080bf033c007810b000a03c45838be4801f001407780db020e033c078801508da137408f8011076a1efc3e58537022203f2002c10f019e041c02280f1024610bc002801100be01e40858015001e030a03cc005002201e4100811480f310bc97187c50fd21efc3e580050022011406d807901fa11c4256840d0abe05ea03cc43b0202285c83d811e80bf03c40678123020e043c0028011085e15d406a805f0216119c1bd810302fa031c9bc825f0291017e07880cf085e048c08380450a8210143df87cb0f8e1e0408780050022036c00a800f045e047c08a80fd22960b72002c42f008a046c02f80d50a8210143e387c50f921e04364874100f2001c00281c90af208b40a7809926fa042a02fc42f008a017c085801504b2030e08f8115142e040202fc5750196030c05d811717ca034412d84e700be2672087c139021e04d20c6c01501fe042a0c2c5210b0105de29f85ed0979029619e892101490196233806506060bfc185830902ee452441d8421087e460c07780d502fb04543dc810082ef05dc0fe80ee82ef05dc0f6842f25c61f143f4817b80fe4bcc03a813901fa036c21480e70117448c229808a82ef048c0674173895a26b20b2c075027300040724135821601d407fc01101e204d407e842b01fe02fc08a8c1d019d04d607f8011017e0454078807f01b611ac072938320f603bc0678bfb0842119c07386cd0c1e1a0409a80d50a821ed48d6413584b642dc14d8b3c81ff004405f811f022a00ac06740f982ce0f9c12b82db04524f84194857c81e74a3c08540bd817e004600880f8805305ec6b2817902b2079c2644011827203cc5b68b71026a34ec6838d1b00221d2c406802901fe33d40b2921519d2008e10384c8802303cc07f816519ea04d45b88b6d1a76004498d814f030205f426440119a3603cc69d813919ba02f46838b6d16e204d467a85a9002234fc30c84c91a5a1274011820719d1004605e813516e22db466e80ff02ee05cc03f801109924f6c29482f907da1a246968421087212ec24e8b4d098e28e41dc8d11030a2f2205eccf501fe01042338177027202f404d874b101a34e48518d06817b16a466e80ff0082)) (q (ReplayFast.packedGroup 6 0xac06a8b9b0662005c0a8803524ce20d4006827702de3dbc2d480d2806b001403e8065011600ac02e801702a20274008803500ce4c6c03b8743006e3faa033c08b08d23dbc2d3806680ef001403e801d0542073c205809300fe0194045802b01aa2e6c198805d001a11dc2d3846901763f9a033c0050116022404e80111eca00f47b1400d800a11dc2d380c50116005c0a884e5023200ac234809d002200d4933883504ee05bc0ca819d01a646cc0068f651112224c3ae84cf01c1007603e801d00bb01fc045802b1ff5007600282a1039e102c049807d00fe0194045802b01aa2e6c106801c806f00143e5808b08d2005c04e801107ea14dc2388ecf22fa3d9200ec0050542073c205809300fa01fc032808b005603545cd83eb003a26bc03e808b0056019401b801720063fbc8008ed109ca033a01bc07d011600ac032807f012e00da00ec00500fa022c015809b002e2fd4032809d002200d404b8529003a45540cc80b504ee3d9c98d80c7000a022c04b809d00221d2c3a187f10f96036c02e853701210076002801d00fe0194294873f00fa022c015809b002e2fd415081cf0816024c06a8b9b07d6025c04e801103fe01542ab832f195a01dc0e6806707f604241fc83c4803b001415081cf0816024c03e807f00ca022c01580d517360be423e801c8137001415081cf0816024c03e807f00ca022c01580d51736027404b809b041a11049ed8037806e3ff206ac005011611a40448017013a00446278c5718c62f6c28885a70079026e00282a1039e19cc106800500fe024c032809b01aa1b8415081cf0ce60fac0458097169e102c00b80030d8a09cc1a1832f0642066a06ac0050542073c33983eb00ca024c03f8529135d026e002807d011600ac04982a1039e01fc2058469013a004401a8097002e03e429a856301361d0c3e580d516f5036e7f6805d1fd50356002809d0022313c62b85370a2101f67ff8c93000a0a8403e80d50816036c1458b9a81b70014150807d01aa102c89980b481ab001417a82f705f640cc150807d0116005c04e80111dca006475180031fbe03ac00a8f84801b1dac00682c481a7001404e8011011600d4120931b0e961d0c3c5876b245102ee00280c50116005c0a884e5013a004402d83f5006a02244f387e30e861dd439a8221010902be045801706ed022e03280bb002e022c94780af0b2201fc7ef82591dca410c8278f370b3e3e12061cfdf1d46054c77240bb8176022c6ed40bb80fe001405d8b8f0542072c2058093041a2e6a05dc00520f60274220800520f6424400b82a100da2d3c41a92671af602ac0e5841f0226260c8db915510fe00240029091002e0674205846b013a009c0188055134e03d2057cacd000902ae23580d48117022c049c5bf0009022e2dd82a1039e022c241809305f20bec82d801d800a019403f8017013a2fa422090ad005e035400e80d8812700142dd80650542073c03f840b002e2e6c31786310c6613c42dc80d88117001415081cf081611b40458b9b061a0392045c06500fe0fac055808b0a52470434480ba811701fc236808b015616ec03286c50dc20014036809d07fa0194008820d065e2fa406180928157022c23680ab000a005c1a1820d016242b41f585bb00ca01fc057819902da03b40298273065e26bc06940af800a005c1a1820d215a0fac17d82f90b76019415081cf00fe0274057827300aa0ca414e832101a71b1499b819a815f0a840e7887e8157001400b808b068602c42dd80ab0a52066423e86c5041a001417d846d0b76019403f840b013a32b41fe8141134e0d82055c08b07d60bec17c846d015600142368065056e118c03f8017013a00446b48dc51b9a375c046c08d007902ae00480050b76019415081cf00fe102c00b80ab015e107c2ae856d006218f431486370d8e29d4069813d0e4a418c88a84bf06b23752057c009000a0a840e7807f0816260c25b80310c7a21fc0df408b800a00241f582fb05f211b42dd82a1039e102c00b809d03fe000c02a808b0162039c05b80af006206fc31480db0b7614a40cc86bf01dd02be002808b002e102c17c81ff0b760bec15081cf00060274236805501ce02dc05883eb01a6036c2948199015e03be19083a081cf002431c863701a6187206dc00508da022c856827703fe121c21080e68117001403685bb05f6102c15081cf000607fc236809d041a155c6dd8e05011602ea049c0931bd1022e236847d07fa166a032c005214a0a840e78293023a4bfc03f840b01ee114c03280db0ade18dc04586de81cf36ec6c690971af1039600282a10396102c5c7830e81b70014147860481ab00144f2853101a32aa406c40cf800a169c03686cd0c1614844cc40cd906a0012064d2670009030e23f80c315fa1bbc57c40c38dd21bec57d40bd879a0f4c05e87050dfa2b3a05ec3d315a21c2c5a140a587960f6201bc005013a004406380370056377415e8dc4806f3f9c7fd80372001024e0498dc080ef27a403b898c8127372c15e8dee811714a405d4017800a022c00b807f0186024c20582a1039e4a0c0bc852907de02d405d83db27de4582045c08b0009005e002801701170a3c0bc80b4803b00140368cab083d005e002807f003a024c3708017017a022c052914520a2031e0649002814b0014061809d014a1144002928302f2) (ReplayFast.packedGroup 6 0x5ca02ec05d045a11b483890bd01460124006814102d23fa20a0c05d045a41c4024800d08da028c0a0823102d23f7a0a0c05d045a41c4024800d08da028c85e8eff02d20b3202ec05d028201747c2823301d901766ed805d046a02ea02ec05d027f08d46c6408980620412043c06100d901d603a808880fb01d403e4011810e0042096c12d002104ee1028010826f0844008413383fa0042098c1f7002104be10480108107020c008408181020042094c43f0021044e094801080930124008404b80960042026c04d00210186030801080070bec001403d807a003202cc9b700b1042e0a9813e8067151401940eb8b92031a004c0090291039e1d580b081c3091405840dba47e0032069c3ff02b103460e8800c817313e4006409b817e0032043c061010d01ee97d80b88053027c1894019847615140da84652475003600680d100ea00649c1807a8033034402a813d00fe006400680b107e6026c0ac8d2701b600a407580e701a6169c3df84652779026e006857500a701d403d401980ea00340688055264e01ea006c00d2122003406880cd00aa04540858053016604e403f813d01fe067400c8abd0581014e06880cd00a61434098405381a2051c0298018801b034402a800d264e0562006c0e10166034402a8115019203340e7807f001a114c2fd8485083e2d2c0898983236e00640298199196100660688055027a03fc9858018801b04bc23680d101c202cc0668055022a042c0e78123027a019c00c80530296003483181330686026c09b83e306ae1b1c3eb916f1376432a09bc13301c202cc0688055022a042c3628162825f034407080cd0192042c02a81cf026e1214173841f0bfe448c09e80ff033e04bc985801902960a74362833c803302c405a80bb0156006406a40e181a2015408a814501910346068928f01c10026004813a8207141c287810300ed034606880ba81c3056c05a40d182b602d403f80e501a2001405584e5012205845fd812f0162073c84880d50a3e0a1c1b780c702de048c08880e102ce057207ec6cd01f9058606a80b108ce0fcc04884710a6e034407687cd000a02ac272922f01c10576099801582aa00520adc15b00fe03920adc091016200ec213805b08e2035424e811b095a13848d8851f08c612120a6ce33266e01da08ec427093a0612014c0b11e6a4254075400d823a01fc0a682d901dd0016002800d0051008e0118004826300340988004827704ec0024159801a056c0024105801a041400240d981b20012001c0030009052e0c08004816f02dc00240f782960012038c0f7000900260048070814f00240534157839a0012017c02f000905460048282829b00240dd414980120b520a3c005001a055a0a2c00d22b9006e004801a8287192c0024141801a344a09ed283000904e610f8004826f00249c4413596d60012099c00d1f2904be0068fbc8257269c002412389920012056c00d0159047e6048004823b3454002411799ee001208acd7b000904460f38004821f0a44002410b969e0012084cb9b0009041e00481e2820700240f44101a32a001207fd155000903f64cc800481f300240f240f380120772078c293000902ce059800481df44cc002406b80d60012034c069000903b60068fb881d700347e040e7801a3efa072c00d1f6903860068f5081b700347e140d5801a3ec2069c00d1d8503460068c38818f00347dd40bb801a367a05ac00d1ce902c60068f9a815f003414b40ab801a3b0204ec00d07e1026e0068270813300341364093801a09ba048c00d1f4d022e00682148113003410d407d801a084a030c061000901ee006821680ef02d4002407381620012036d0ad0009019e0bf800480cb060c002405d801a360a02ac06d000900f66f78dcb03a2365a01ac25318c900c6002806b03d642b2015c009000a0ef409b80b4804f00142da80d0802f003405f8fb0801b00140068027002e0262013c005002e003483d863f013a0a840368b4f106a058459081cf02fe21fc0134017800a00ac006808b002e02740089383040600c41f98467006a3cb47bc90111db6016c0574035800a022c0188467001a01fc9c1802b20f61084848851f002e0274008811b003246ec76b84ad1dc100c6002800d08d6448c03f93830c7e005c04e80111da23fbc80090031ff60f547f3402b80fe001401582a1039e102c006846b20f6022c0448017013a00440498027006200d412f820d0b422e6c2ef85a518a631dc6368be31912119c01e40358062083401a40379da23fec7e580731fcd00d60048005001a11ac31f912305aa005c049813300560a840e7840b21222e6c312862f0cee36b436182df178e00dc07a8199034a00d201bc009000a005c006846b012604cc8919091034e067401ac19b056602d2018c0050542073c015802701320032013c0050012102c006846b002e009c83d90910c7e022c04b809d00da19cc8aa9267106a0be4055819d083e260c8db84b7006218ac02a807b23de03d2015c0050542073c01581ff0ce500ae002800d0406026200ec12b0ac9003603e808b002e00ac768800500fa019400e805d0542073c205809300fe022c01580d517360cc409583eb08d2022404e801109ca00347428e8f0b4e00f47418835019e06748e08e90801b001403e8065003a017427282a1039e102c049807f0116))) (q (q (ReplayFast.packedGroup 6 0x12005c09b000711942dd807f008a0184043800100e604f413b816f00ce00cc210812900f20054012804125c61f243a6802f00ba0ee4042803d008616a400180ab22f63b8a001c5bb00c204f4012807f0002021c13b807302de00cc210812900f20054017805d07720114033846525c61f243a68085007a010c2d481130096003c05987bf022a055400589e700063f4a021c0451d6e306c0aa814b1eb500be97187c50fd21efc3ef87cb0ed6025c2dd80c7208a3b9c81a904b204200b407584e50a9e397c214847123b614140aa87ab107d009601981290842021c13b85bb000e009200ac03302521084030807302de021c13b813d000200bc9478015004b376453380ba802b00cc094842100c204f40208015004a02ac75b8a171dc500560008061027a01cc0b78033084204a40178031251e04542dd8045193240d4075801502110096043800100c204f4039816f00661084094802f0226012c018849900f209dc08a85bb008a003c02e800b18363de4091801582760092005c4e5008211941f985a9002a010c8bd809100160352021cfdd191e059c02c402f88ca16ec02180ad01c6003c003805d06920104844802f1d4100ce030807302de04f400084650b7600d4027804301c600cc00784e5000e01744138348809f00d4030807300ce04f408a8087008a00f4027813b009a04bc0f98011023e04640ca83251a624c2c5c78a3917c5013e030807302de04f40008087009e3ce406384f31f0d013e13b84650b76003c003805d009e48dc3e392231d6e42246c6404f9d6242246bc403d80023a945e380b5021e39a409d84f31cb500d60258113002100ce030807300ce021c000804500862f1c056810f1cd204ec0198e5a804b026c24e84990b760104210812900de03a40a78025030e02b4017ca171cd1009608980f500620c840454003808a36b425080030211008e04d800580fe00340028dd9004a008c01d8433005e01746088dc901a2364a017c0230c2210cc2f3802517f600f46e280350d023732012c025005e376a024c0031fbd00be01180051bb204fc9f3402588d600146e68bfb00aa04f401185e7005e03642d28dd71bb235a46ef861109ca148407e4023800a377401180cd1bb2363405c8ddb08d62fec09c909113ee377c01582e7033a067c6e6861b0d020cf459189c10d62037426180d6804700146e280491bae02a43df87cb009d00160028dd71b9a008c272802500ae371421c80cf27b6377a02bcdc507fe3772012c4451b89008e6e28055027a35a2002c0051bae01146e68b8f0246016c21391db0f9a1f04011846b17f604e483d90911bbe138c0d5851f023a0dbc2c98d5f02de496c08880f30049008e0228ddb212a008c6bc40059bba015c239805b1bae2e3c6ed84650b4e00146e64057881211ac5fd8dcd02ae00ac6eb84571bbd013e29b8dcc8093057c83d4045808a013c024806100e603e40cc8083090d013e02282ff05fa45a40038199009e01dc09c80ae80a30664039404f8c76190403f80cb09e10116022928f1ac60124025404585e60c040228c9f00c203e403980812525011631682f3008a1a4434793db271e0124094404580fe32cc0e786410602011408b804f02de01448b48485138a118c2358dcd18fa2f0c63c899f17b9014603f863b0c82045c278862d05920b1c294819f27f60e8435f846b0ba60362027c10100e60184024c09b1719011603f82fd05e601142948049013a06a2024c63b0c5a0bf4294819f0dbe1b0c19e8c9a808b32cc3208301138a31d201bc03100e90016256808d02e235a40028348805b408481a84ad2089002e238800a8033026c5c3400b8b5248bc3d987cd2295001e016805d000e3d9c00c846d1006032c7348ef91ef23adc022849d26be151400587c70f923d6c3c08741074e012408d843100c50066236880300fe0064028938f1ece39a47c08f791f1204747b94007819601fc016846d00ba16a4003804f00ae30c4131814f00a200dc7f74057805a001c027846d1006032c03f8057009202841d3809880af3c747f78ffb1da23a1c7f38537018a0fd402d82e8809f11b406980c900be09dc00c8f1d1e321e2425884bd1ff90066236804e800f00b42d4846d00ba001c069848300be108406d80191e6a013e61880ff22d1001e016807f00ba001c80d846507e611b440180cb00fe3a7c072902f1dc2003c8228045093a03145b9800108e61f1c3df87c502361e2c91a86c926d649ba003c02d00ba013c04784710196001c06a8edb09ca01f2003c47108ca12b421180a3008a47348d887c7000e015c3c5922b04ee01b2051c423003211942d4846d1006032c7278e5b011a0142047c47108ca0fcc2d4808f08da200c06580ad01c613944f387d9100e1f3c851807d093a14dc2118187025e006472d407d87e6119404785a90f3e11b44018e99008a48547968c3104c6053c2268fd4809f11b4401804f04ea4042027c04f04c611b46188803094201fc891802b0d8a45a40d283a3204501462368c3100c20144039404f805a3ca42798090805b013c23688030196030c03f807d1fbe3ffc7518ee5208616f427280c527021dbc3b0802d0af240ca03ec06100e601249518051833245a2027c04f00920e9a027c04f00a2013c2508263006201f4196805301a6013c819807f1d46407c82181570236) (ReplayFast.packedGroup 5 0x1143728061006a01cc08a854700ce0df40018338801f1b94012839b070a0054006807f003200040798483001e1afc2e981510c7a008c030808700f601e408a8a410289003e012839b070a0054006800100fe0114312862b0d7a05440118093001e029a012c00100fe1b1459d8c0108d6054406580250279009e312862f0d7d0066994838f00ed00361348006800b0014838937d0032004c028802e800b0004058807f001a01143728027005e00b433c814d005603c4091846b08fa1b7c17c82a50c7226ec2ff84b7023e0cbc0008005013637346db842b14050016000807f00c200d40968073027a011c0b780051fe900b6000802d016100be00080b100fe0034372802f01e20534016402f800202c403f800d008a1b9401781210cf205349308123065e0efa017c02f0e0a1c04514402f800202c403f800d0dca00b49308a2d055e297a016ca2f055e2982013c327028600040228c53002f00c4084400d802e003424b402580c2008e04d8dba803341c49be8013032e01ca006c00d0dca00641c981a51915006600681430dca0064193809c8033005c00681430d960f9400c819f149d0066000804500e604d4080806900c200641874017801a050c02286e50cee0cac04e810900d604d4036813d032e0cac99d80fb0d1e0e943139332801b005c33b804500620cbc006806101de01ca006c017065e00342d18036802f20dc244400d8136003483f8483000211ac6df8dcd0c3228dc21a842b1bb2034c6db4009805600240818484802b027c1a6813c801f04ec091400b8016029438286f9168d002e0528ad30dd62b42002cdcd1d9e3fc457f8e84800704cc09b830e800301fc001846b17f600ac007806100f604f402f800b000a000482540058006003c03f8061027a01ec2358bfb0056017c0058157000a00040639053005a186c34090b71645003e007928f0045003e01180032172032c5fd800500fe003c7708e4f1dd2047476b938300a5003e00190b9024e34bc006803b08d601fc5fd802b000a003c74f8e5b1d4e39a412181b501820cd4752924304ee088c3c484b10f9e04945058537067e4e0c74a400f886200ec24e811b1476042c3b283350f023be412182d1258e037a001c0070006376c00180ed0082119c05f8c9300fe410c0228061010e000408a8073027a09dc827816f1dca02cc09184e500ba3e144138bbf00923a8a002c00300fe40cc2358bfb0056001400a807b001d00560028edb000640cc235807f205e0fcc00b8dcd1006049c85c8e991ef2123479640058196001409e400f80be002c0009034801711ac2d78027148100160118060800716ec001800b000e)) (q (ReplayFast.packedGroup 4 0x240058003045a177402e4009800601742a985510dca000c02e846b0012002c11684e7006244540828061006e0c9c19e400b80060004005800d001f02c40708ef3046635ca006c6e50006002c006807f045a003c09e809f0052015400f806b00ee017407b936f015e09242f4899c801f1b94001800b001a01fc116805d08d61ae40078073016e0044009801b090a13c40cf8495020e0e72009c003045a0174007806d022a26740a2401188d6427a007c6e50006002c006805d0d7211ac11680150022003c1cc92730aa201c2008c0610042004c00f8d91003a004200ac061071a0f9493980118aa200da007c00100c201ac0588003045a003c032834b073a04ac05f8b86801f0184034807703524ccc64f832307390036000822d0d8a043423580f321ca43b404a92730111002e000822d217a4df40b480e71e3900160008dba8007000c00286e5028600043418c5307ca050c0228016800700340028003001e11ac000807f00221b94243801500150046030807308da11ac23e819d00220134049401582520ce2005c061022a1b9405e8487001604a436f86272229003e236800e801b000c03f86e50056003419e400f8002008a006c6e5116d000e3729087000a1b9403f801900020d64012800d07360e1400a800f0bb211f401380230002) (q (ReplayFast.packedGroup 2 0x3c747fe803f00723d9a005c00118a60024007813b02620032003c00b00023ffa002c0050016001a001c0010005003e03980610013000400485bb000e008a004c00b0011003602280ee8007000c801400b8002000c5fd90028013026c00380011b7d000e0018009000202c402e800f1a5e049c07382ee8013) (ReplayFast.packedGroup 0 0x60024000812927b50006002800708d2002c00080050162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31150 : (runProg 6 (evenMask 217) (s31150,get4 s31150 0) p31150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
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
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h46 h80 h84 h85 h98 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R (R Z7757 u46 46) u98 98) u110 110),(R u1 Z3 1)⟩,⟨(R u84 Z1027 84),Z5211,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1734,Z6384,Z1734,Z1734⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7058 u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z182,Z4154,Z182,Z182⟩,⟨Z1169,Z5596,Z1169,Z1169⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),(R Z6646 u108 108),(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨Z3069,Z7246,Z3069,Z3069⟩⟩,⟨⟨(R u27 Z524 27),Z4468,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1385 91),Z5790,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R Z6819 u98 98),Z2406,Z2406⟩,⟨Z3278,(R Z7499 u85 85),Z3278,Z3278⟩⟩,⟨⟨(R u80 Z757 80),(R Z4720 u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1533,(R Z6050 u85 85),Z1533,Z1533⟩,⟨Z2655,Z6957,Z2655,Z2655⟩,⟨Z3495,(R (R (R Z7618 u46 46) u85 85) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7785 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z1047,Z5443,Z1047,Z1047⟩,⟨Z1818,(R Z6434 u85 85),Z1818,Z1818⟩,⟨(R u57 Z2925 57),(R (R Z7112 u46 46) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z296 u72 72),Z4204,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1201,Z5696,Z1201,Z1201⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z6676,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3137 121),(R (R Z7279 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4538 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5831,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2441,(R Z6849 u108 108),Z2441,Z2441⟩,⟨(R Z3311 u120 120),(R Z7528 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 Z815 80),Z5011,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1549,(R Z6118 u85 85),Z1549,Z1549⟩,⟨(R u84 Z2689 84),Z6977,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,(R Z7649 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R Z7833 u46 46) u110 110),(R u1 Z42 1)⟩,⟨Z1105,(R Z5477 u120 120),Z1105,Z1105⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6506 u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7160 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4336,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5734 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2226,(R Z6721 u98 98),Z2226,Z2226⟩,⟨Z3206,(R (R Z7337 u46 46) u110 110),Z3206,Z3206⟩⟩,⟨⟨Z644,Z4596,Z644,Z644⟩,⟨Z1483,(R Z5865 u120 120),Z1483,Z1483⟩,⟨Z2557,Z6878,Z2557,Z2557⟩,⟨Z3359,Z7563,Z3359,Z3359⟩⟩,⟨⟨Z883,(R Z5051 u120 120),Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z6194 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2768,(R Z7000 u98 98),Z2768,Z2768⟩,⟨Z3633,Z7682,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R Z5505 u120 120),Z1137,Z1137⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6562 u98 98),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2976 121),Z7212,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z481,Z4404,Z481,Z481⟩,⟨Z1356,Z5758,Z1356,Z1356⟩,⟨Z2245,(R Z6793 u85 85),Z2245,Z2245⟩,⟨Z3262,(R (R Z7383 u46 46) u110 110),Z3262,Z3262⟩⟩,⟨⟨Z703,Z4668,Z703,Z703⟩,⟨Z1510,(R Z5978 u85 85),Z1510,Z1510⟩,⟨Z2600,Z6913,Z2600,Z2600⟩,⟨Z3415,(R Z7586 u85 85),Z3415,Z3415⟩⟩,⟨⟨Z927,Z5145,Z927,Z927⟩,⟨Z1641,(R (R Z6270 u46 46) u110 110),Z1641,Z1641⟩,⟨(R Z2803 u120 120),Z7027,(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3668,(R (R Z7721 u46 46) u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R Z7763 u98 98),(R u1 Z11 1)⟩,⟨(R u84 Z1031 84),Z5217,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1765,(R Z6402 u85 85),Z1765,Z1765⟩,⟨Z2860,(R (R Z7089 u46 46) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4163,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1181,Z5615,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R Z6656 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3096,(R Z7252 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z546 91),Z4492,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R Z5803 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z6825,Z2412,Z2412⟩,⟨Z3282,(R (R Z7506 u46 46) u110 110),Z3282,Z3282⟩⟩,⟨⟨Z761,Z4732,Z761,Z761⟩,⟨Z1537,Z6066,Z1537,Z1537⟩,⟨Z2664,(R Z6962 u85 85),Z2664,Z2664⟩,⟨Z3521,(R (R (R Z7622 u46 46) u85 85) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,Z7792,(R u65 Z30 65)⟩,⟨Z1067,(R Z5460 u120 120),Z1067,Z1067⟩,⟨Z1826,(R Z6442 u85 85),Z1826,Z1826⟩,⟨(R u121 Z2932 121),Z7124,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z308 8),Z4224,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),(R Z5713 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2170,Z6694,Z2170,Z2170⟩,⟨(R u121 Z3144 121),Z7283,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4546,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1426 91),(R Z5847 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6853,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3316 u120 120),(R (R Z7533 u46 46) u110 110),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5019,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u27 Z1558 27),(R Z6142 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2710 37),(R Z6982 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3595,Z7655,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R (R Z7837 u46 46) u110 110),(R u65 Z62 65)⟩,⟨Z1109,(R Z5484 u120 120),Z1109,Z1109⟩,⟨(R u37 Z1882 37),(R Z6534 u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2948 57),Z7167,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5739 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z6726,Z2231,Z2231⟩,⟨(R Z3210 u110 110),(R (R Z7347 u46 46) u110 110),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z668,(R Z4608 u120 120),Z668,Z668⟩,⟨(R Z1498 u85 85),Z5872,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2563,Z6884,Z2563,Z2563⟩,⟨Z3376,(R Z7567 u85 85),Z3376,Z3376⟩⟩,⟨⟨(R Z906 u20 20),(R Z5098 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u91 Z1597 91),Z6214,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2776,Z7006,Z2776,Z2776⟩,⟨Z3641,Z7686,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4108 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,Z5512,Z1141,Z1141⟩,⟨(R u37 Z1915 37),(R (R Z6577 u46 46) u110 110),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2980 121),(R (R (R Z7221 u46 46) u85 85) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z499,Z4420,Z499,Z499⟩,⟨(R u27 Z1364 27),Z5774,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),(R (R Z6800 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3266,(R (R Z7387 u46 46) u110 110),Z3266,Z3266⟩⟩,⟨⟨(R u80 Z711 80),Z4684,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1514,(R Z6002 u108 108),Z1514,Z1514⟩,⟨Z2639,(R (R Z6926 u46 46) u110 110),Z2639,Z2639⟩,⟨Z3437,(R (R Z7592 u85 85) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u27 Z954 27),Z5151,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1648 80),(R Z6349 u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2811,Z7033,Z2811,Z2811⟩,⟨Z3729,(R Z7737 u98 98),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R (R (R Z7776 u46 46) u108 108) u110 110),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),Z5420,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1788,(R Z6416 u85 85),Z1788,Z1788⟩,⟨Z2866,(R Z7096 u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4178,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z5654,Z1193,Z1193⟩,⟨(R u121 Z2102 121),(R (R Z6662 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3102 u108 108),(R Z7256 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),Z4508,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,(R Z5812 u120 120),Z1394,Z1394⟩,⟨Z2421,(R (R Z6833 u46 46) u110 110),Z2421,Z2421⟩,⟨Z3293,(R Z7515 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z770,Z4957,Z770,Z770⟩,⟨Z1541,Z6082,Z1541,Z1541⟩,⟨(R Z2673 u20 20),(R Z6967 u85 85),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3538,(R Z7632 u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R (R Z7819 u46 46) u108 108) u110 110),(R u65 Z34 65)⟩,⟨Z1097,Z5464,Z1097,Z1097⟩,⟨Z1833,Z6458,Z1833,Z1833⟩,⟨(R u121 Z2936 121),(R Z7133 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4248,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1223 u20 20),Z5717,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2193,Z6710,Z2193,Z2193⟩,⟨Z3158,(R (R Z7314 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4556,Z618,Z618⟩,⟨(R u91 Z1430 91),Z5851,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R Z6865 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3325,(R Z7549 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5023,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u27 Z1565 27),(R (R Z6148 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),Z6988,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3602,(R (R (R Z7667 u46 46) u108 108) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R (R Z7841 u46 46) u110 110),(R u65 Z67 65)⟩,⟨Z1113,Z5491,Z1113,Z1113⟩,⟨(R u101 Z1891 101),(R (R (R Z6546 u46 46) u98 98) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2952 57),Z7186,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,(R Z5748 u120 120),Z1324,Z1324⟩,⟨Z2236,(R Z6735 u85 85),Z2236,Z2236⟩,⟨Z3234,(R (R (R Z7356 u46 46) u98 98) u110 110),Z3234,Z3234⟩⟩,⟨⟨Z676,Z4624,Z676,Z676⟩,⟨Z1502,(R (R Z5930 u46 46) u110 110),Z1502,Z1502⟩,⟨Z2580,Z6898,Z2580,Z2580⟩,⟨Z3384,(R (R (R Z7572 u46 46) u85 85) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R u84 Z911 84),Z5117,(R u84 Z911 84),(R u84 Z911 84)⟩,⟨(R Z1627 u16 16),Z6224,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2784,(R Z7019 u108 108),Z2784,Z2784⟩,⟨Z3647,(R Z7694 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),Z5542,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z6588,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7227,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z506,Z4436,Z506,Z506⟩,⟨(R u27 Z1377 27),Z5780,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2325 u110 110),(R Z6809 u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3270,(R Z7490 u85 85),Z3270,Z3270⟩⟩,⟨⟨Z739,(R Z4696 u120 120),Z739,Z739⟩,⟨Z1518,(R (R Z6008 u46 46) u110 110),Z1518,Z1518⟩,⟨Z2645,Z6948,Z2645,Z2645⟩,⟨Z3446,(R (R Z7598 u85 85) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z977 91),Z5159,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,(R Z6364 u98 98),Z1654,Z1654⟩,⟨Z2827,Z7037,Z2827,Z2827⟩,⟨Z3756,(R (R Z7749 u98 98) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7781 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z5432,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z6426 u46 46) u85 85) u110 110),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2874,(R Z7104 u85 85),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z261 8),Z4186,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1197 u85 85),Z5670,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z6668 u46 46) u110 110),Z2117,Z2117⟩,⟨(R u57 Z3117 57),(R (R (R Z7272 u46 46) u108 108) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z565,Z4524,Z565,Z565⟩,⟨(R u27 Z1400 27),(R Z5819 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2432 u103 103),(R (R Z6841 u98 98) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3302,Z7520,Z3302,Z3302⟩⟩,⟨⟨(R u80 Z807 80),Z4965,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1545,Z6102,Z1545,Z1545⟩,⟨(R u84 Z2682 84),Z6971,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3564,(R Z7643 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7827 u108 108),(R u1 Z38 1)⟩,⟨Z1101,Z5470,Z1101,Z1101⟩,⟨(R u104 Z1850 104),(R (R Z6472 u46 46) u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2940 121),Z7144,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z354 8),Z4324,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1238 84),Z5723,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2220 u108 108),Z6717,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3193,(R Z7328 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z639,Z4580,Z639,Z639⟩,⟨Z1467,(R Z5857 u120 120),Z1467,Z1467⟩,⟨Z2541,(R (R Z6870 u46 46) u110 110),Z2541,Z2541⟩,⟨Z3339,(R (R Z7555 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z849 1),(R Z5032 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1580 91),Z6162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2748 u85 85),(R (R Z6994 u98 98) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3618,(R (R Z7675 u46 46) u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,Z7850,(R u1 Z89 1)⟩,⟨Z1133,Z5496,Z1133,Z1133⟩,⟨(R u101 Z1899 101),(R Z6554 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R Z7208 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z472,Z4388,Z472,Z472⟩,⟨Z1347,Z5752,Z1347,Z1347⟩,⟨Z2240,Z6747,Z2240,Z2240⟩,⟨Z3257,Z7369,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z698 80),Z4644,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1506,Z5962,Z1506,Z1506⟩,⟨(R Z2591 u98 98),Z6905,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3408,(R (R Z7581 u85 85) u108 108),Z3408,Z3408⟩⟩,⟨⟨(R u84 Z921 84),Z5136,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1631 u16 16),(R Z6254 u98 98),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2799,(R (R Z7023 u46 46) u110 110),Z2799,Z2799⟩,⟨Z3661,(R Z7716 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4144,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1151,Z5592,Z1151,Z1151⟩,⟨(R u37 Z1973 37),(R Z6634 u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7238 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z510,Z4452,Z510,Z510⟩,⟨(R u91 Z1381 91),Z5786,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,(R Z6814 u85 85),Z2398,Z2398⟩,⟨Z3274,(R (R (R Z7495 u46 46) u85 85) u110 110),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z752 80),(R Z4710 u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1524,Z6018,Z1524,Z1524⟩,⟨Z2649,(R (R Z6953 u46 46) u110 110),Z2649,Z2649⟩,⟨Z3488,(R (R (R (R Z7612 u46 46) u85 85) u108 108) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1021 84),(R Z5179 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6377 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2832,(R (R Z7047 u46 46) u110 110),Z2832,Z2832⟩,⟨Z3784,(R (R Z7753 u98 98) u108 108),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R (R (R Z7758 u46 46) u98 98) u110 110),(R u1 Z6 1)⟩,⟨(R u84 Z1028 84),Z5212,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1735,Z6390,Z1735,Z1735⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7062 u46 46) u110 110),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z4156,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1170,Z5597,Z1170,Z1170⟩,⟨(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R Z6653 u46 46) u110 110),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120)⟩,⟨Z3074,(R Z7248 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z531 27),Z4472,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z5792 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z6820,Z2407,Z2407⟩,⟨Z3279,(R Z7500 u85 85),Z3279,Z3279⟩⟩,⟨⟨(R u80 Z758 80),Z4722,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1534,(R Z6052 u85 85),Z1534,Z1534⟩,⟨Z2658,(R Z6959 u85 85),Z2658,Z2658⟩,⟨Z3496,(R (R (R Z7619 u46 46) u85 85) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7786 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z1063,Z5452,Z1063,Z1063⟩,⟨Z1820,(R Z6436 u85 85),Z1820,Z1820⟩,⟨(R u57 Z2929 57),Z7116,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z297 u72 72),Z4208,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1204 8),(R Z5703 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6678,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3138 121),(R (R Z7280 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4540 u120 120),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1423 91),(R Z5832 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2469 104),(R (R Z6850 u46 46) u110 110),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3312 u120 120),(R Z7529 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 Z816 80),Z5012,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1550,(R Z6120 u85 85),Z1550,Z1550⟩,⟨(R u84 Z2693 84),Z6978,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3589,(R Z7650 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R Z7834 u46 46) u110 110),(R u1 Z43 1)⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨(R u37 Z1875 37),(R (R Z6509 u46 46) u110 110),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2945 121),(R (R Z7161 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4344,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5735,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2227,Z6722,Z2227,Z2227⟩,⟨(R Z3207 u110 110),Z7339,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z647,Z4600,Z647,Z647⟩,⟨(R Z1494 u85 85),(R Z5869 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2558,Z6880,Z2558,Z2558⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩,⟨⟨Z901,Z5089,Z901,Z901⟩,⟨(R u91 Z1591 91),(R Z6206 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2771,(R Z7002 u108 108),Z2771,Z2771⟩,⟨Z3635,Z7683,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5506,Z1138,Z1138⟩,⟨Z1905,(R Z6564 u98 98),Z1905,Z1905⟩,⟨(R u121 Z2977 121),Z7213,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z483,(R Z4408 u120 120),Z483,Z483⟩,⟨Z1357,Z5759,Z1357,Z1357⟩,⟨Z2276,Z6794,Z2276,Z2276⟩,⟨Z3263,(R (R Z7384 u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨Z705,Z4672,Z705,Z705⟩,⟨Z1511,Z5986,Z1511,Z1511⟩,⟨Z2616,Z6918,Z2616,Z2616⟩,⟨Z3417,(R (R Z7588 u85 85) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z929,Z5146,Z929,Z929⟩,⟨(R u80 Z1642 80),(R (R Z6272 u46 46) u110 110),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2804,Z7028,Z2804,Z2804⟩,⟨Z3670,(R (R Z7722 u46 46) u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R Z7764 u98 98),(R u1 Z15 1)⟩,⟨(R u84 Z1032 84),(R Z5218 u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1773,(R (R Z6410 u85 85) u98 98),Z1773,Z1773⟩,⟨Z2861,Z7091,Z2861,Z2861⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4164,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,(R Z5639 u120 120),Z1182,Z1182⟩,⟨(R u57 Z2070 57),(R (R Z6657 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z3099 u108 108),(R Z7253 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4496,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5804,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z6826,Z2414,Z2414⟩,⟨Z3283,Z7509,Z3283,Z3283⟩⟩,⟨⟨Z764,Z4910,Z764,Z764⟩,⟨Z1538,(R Z6076 u108 108),Z1538,Z1538⟩,⟨Z2668,(R (R Z6964 u85 85) u108 108),Z2668,Z2668⟩,⟨Z3524,(R Z7623 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,Z7795,(R u65 Z31 65)⟩,⟨Z1068,Z5461,Z1068,Z1068⟩,⟨Z1827,(R Z6444 u85 85),Z1827,Z1827⟩,⟨(R u121 Z2933 121),Z7125,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z326,Z4236,Z326,Z326⟩,⟨(R u8 Z1215 8),Z5714,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2172,Z6696,Z2172,Z2172⟩,⟨(R u121 Z3149 121),Z7287,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4548,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1427 91),(R Z5848 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z6855,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,Z7536,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5020,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u27 Z1559 27),(R (R Z6145 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2716 37),Z6983,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3596,Z7656,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R (R Z7838 u46 46) u110 110),(R u65 Z63 65)⟩,⟨Z1110,Z5485,Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z6536 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2949 57),Z7176,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5740,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,Z6727,Z2232,Z2232⟩,⟨Z3211,Z7349,Z3211,Z3211⟩⟩,⟨⟨Z669,Z4612,Z669,Z669⟩,⟨(R Z1499 u85 85),Z5898,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2568,Z6885,Z2568,Z2568⟩,⟨Z3378,(R (R Z7568 u85 85) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z908,Z5099,Z908,Z908⟩,⟨(R u91 Z1598 91),Z6218,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2777,Z7008,Z2777,Z2777⟩,⟨Z3642,(R (R (R Z7691 u46 46) u98 98) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u85 85),Z5515,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6578 u46 46) u110 110),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2981 121),(R Z7223 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z501,Z4424,Z501,Z501⟩,⟨(R u27 Z1367 27),(R Z5775 u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2317 101),Z6803,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3267,Z7388,Z3267,Z3267⟩⟩,⟨⟨Z714,Z4687,Z714,Z714⟩,⟨Z1515,(R (R Z6005 u46 46) u110 110),Z1515,Z1515⟩,⟨Z2641,Z6929,Z2641,Z2641⟩,⟨Z3441,(R (R Z7593 u85 85) u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z5154,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u80 Z1649 80),(R Z6350 u85 85),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2813,Z7034,Z2813,Z2813⟩,⟨Z3750,(R Z7739 u98 98),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7777 u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),Z5421,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1799,(R (R Z6422 u85 85) u108 108),Z1799,Z1799⟩,⟨Z2868,(R (R Z7097 u85 85) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4179,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z5657,Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R Z6664 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3103 u108 108),(R Z7258 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z5813 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,Z6835,Z2427,Z2427⟩,⟨Z3294,(R (R Z7516 u46 46) u110 110),Z3294,Z3294⟩⟩,⟨⟨Z776,Z4958,Z776,Z776⟩,⟨Z1542,Z6086,Z1542,Z1542⟩,⟨Z2676,(R Z6968 u85 85),Z2676,Z2676⟩,⟨Z3539,(R Z7633 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R (R (R Z7820 u46 46) u108 108) u110 110),Z35⟩,⟨Z1098,Z5465,Z1098,Z1098⟩,⟨Z1834,Z6460,Z1834,Z1834⟩,⟨(R u121 Z2937 121),(R Z7134 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4252,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1228 84),Z5719,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2211,Z6712,Z2211,Z2211⟩,⟨Z3173,Z7317,Z3173,Z3173⟩⟩,⟨⟨Z621,Z4568,Z621,Z621⟩,⟨Z1447,Z5852,Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R Z6866 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,(R (R Z7552 u46 46) u110 110),Z3326,Z3326⟩⟩,⟨⟨Z830,(R Z5025 u120 120),Z830,Z830⟩,⟨(R u27 Z1566 27),Z6153,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),Z6989,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3613,(R Z7670 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R (R Z7842 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z1114,Z5492,Z1114,Z1114⟩,⟨(R u101 Z1892 101),(R (R (R Z6548 u46 46) u98 98) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2953 57),Z7187,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z455,Z4372,Z455,Z455⟩,⟨Z1329,(R Z5749 u120 120),Z1329,Z1329⟩,⟨Z2237,Z6736,Z2237,Z2237⟩,⟨Z3245,(R Z7358 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z677,Z4632,Z677,Z677⟩,⟨Z1503,Z5938,Z1503,Z1503⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,⟨Z3390,(R Z7575 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z913 84),Z5125,(R u84 Z913 84),(R u84 Z913 84)⟩,⟨Z1628,Z6240,Z1628,Z1628⟩,⟨Z2788,(R Z7020 u108 108),Z2788,Z2788⟩,⟨Z3649,(R (R Z7699 u46 46) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,⟨(R Z1146 u85 85),(R Z5555 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),Z6594,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7228 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z507,Z4440,Z507,Z507⟩,⟨(R u91 Z1378 91),(R Z5783 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R (R Z6811 u85 85) u108 108),Z2382,Z2382⟩,⟨Z3271,(R (R Z7491 u85 85) u98 98),Z3271,Z3271⟩⟩,⟨⟨Z742,Z4700,Z742,Z742⟩,⟨Z1519,Z6010,Z1519,Z1519⟩,⟨Z2646,(R Z6949 u98 98),Z2646,Z2646⟩,⟨Z3447,(R (R (R Z7599 u46 46) u85 85) u110 110),Z3447,Z3447⟩⟩,⟨⟨(R u91 Z980 91),Z5160,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6366,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2829,Z7042,Z2829,Z2829⟩,⟨Z3763,(R (R Z7750 u98 98) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R (R Z7782 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),Z5434,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1813 u103 103),(R (R (R Z6428 u46 46) u85 85) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2877,(R Z7105 u85 85),Z2877,Z2877⟩⟩,⟨⟨Z272,Z4188,Z272,Z272⟩,⟨(R Z1198 u85 85),(R Z5676 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2119,(R (R Z6670 u46 46) u110 110),Z2119,Z2119⟩,⟨(R u57 Z3118 57),(R Z7274 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z580,Z4528,Z580,Z580⟩,⟨(R u27 Z1401 27),Z5820,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2433 u103 103),(R (R (R Z6842 u46 46) u98 98) u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3303,(R (R Z7524 u98 98) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u80 Z809 80),Z4982,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1546,Z6113,Z1546,Z1546⟩,⟨(R u84 Z2683 84),(R Z6972 u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3569,(R (R (R Z7646 u46 46) u98 98) u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7829 u108 108),(R u1 Z39 1)⟩,⟨Z1102,Z5472,Z1102,Z1102⟩,⟨(R u104 Z1851 104),Z6474,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2941 121),(R (R (R Z7152 u46 46) u108 108) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z356 8),Z4326,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5724,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),(R Z6718 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3199,(R Z7329 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z640,Z4584,Z640,Z640⟩,⟨Z1469,(R Z5859 u120 120),Z1469,Z1469⟩,⟨Z2544,(R (R Z6871 u46 46) u110 110),Z2544,Z2544⟩,⟨Z3351,(R (R Z7556 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z859 65),Z5033,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z6180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,(R (R (R Z6995 u46 46) u98 98) u110 110),Z2753,Z2753⟩,⟨Z3619,(R (R Z7676 u46 46) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z5498,Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R Z6556 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),(R (R Z7209 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z475,Z4392,Z475,Z475⟩,⟨Z1350,Z5753,Z1350,Z1350⟩,⟨Z2242,Z6753,Z2242,Z2242⟩,⟨Z3258,(R (R (R Z7377 u46 46) u108 108) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z699 80),Z4648,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1507,Z5966,Z1507,Z1507⟩,⟨(R Z2592 u98 98),Z6906,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3410,(R (R (R Z7582 u46 46) u85 85) u110 110),Z3410,Z3410⟩⟩,⟨⟨(R u84 Z922 84),Z5140,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1632 u16 16),(R Z6256 u98 98),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2800 u120 120),(R (R Z7024 u46 46) u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3663,(R (R Z7718 u46 46) u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4146,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1152,Z5593,Z1152,Z1152⟩,⟨(R u37 Z1974 37),(R Z6638 u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7242 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z511,(R Z4456 u120 120),Z511,Z511⟩,⟨(R u91 Z1382 91),Z5787,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R Z6815 u85 85),Z2401,Z2401⟩,⟨Z3275,(R Z7496 u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u80 Z753 80),(R Z4712 u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1527,Z6022,Z1527,Z1527⟩,⟨Z2650,Z6954,Z2650,Z2650⟩,⟨Z3489,(R (R Z7614 u85 85) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1022 84),Z5180,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6378 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2845,Z7048,Z2845,Z2845⟩,⟨Z3786,(R (R (R Z7754 u46 46) u98 98) u110 110),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R Z7759 u98 98),(R u1 Z9 1)⟩,⟨(R u84 Z1029 84),Z5213,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1736,Z6393,Z1736,Z1736⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7082 u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z187 84),Z4158,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1173,(R Z5604 u120 120),Z1173,Z1173⟩,⟨(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R Z6654 u46 46) u110 110),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120)⟩,⟨Z3075,(R (R Z7250 u98 98) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u91 Z541 91),Z4480,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5793,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2408,(R Z6822 u108 108),Z2408,Z2408⟩,⟨Z3280,Z7501,Z3280,Z3280⟩⟩,⟨⟨(R u80 Z759 80),Z4724,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1535,(R Z6062 u98 98),Z1535,Z1535⟩,⟨Z2659,(R Z6960 u85 85),Z2659,Z2659⟩,⟨Z3517,(R (R (R Z7620 u46 46) u85 85) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z7790,(R u65 Z28 65)⟩,⟨Z1065,Z5457,Z1065,Z1065⟩,⟨Z1821,(R Z6438 u85 85),Z1821,Z1821⟩,⟨(R u121 Z2930 121),(R Z7118 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z298,Z4212,Z298,Z298⟩,⟨(R u8 Z1209 8),Z5705,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2168 u98 98) u110 110),Z6682,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z3142 121),(R (R Z7281 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z593,Z4542,Z593,Z593⟩,⟨(R u91 Z1424 91),(R Z5834 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6851,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3314 u120 120),(R Z7530 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 Z819 80),Z5015,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1551,(R Z6130 u98 98),Z1551,Z1551⟩,⟨Z2700,Z6979,Z2700,Z2700⟩,⟨Z3591,(R Z7651 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R Z7835 u46 46) u110 110),(R u1 Z44 1)⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨(R u37 Z1876 37),(R (R Z6510 u46 46) u110 110),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2946,(R (R Z7162 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z411 1),Z4348,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5736,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2229,(R Z6724 u108 108),Z2229,Z2229⟩,⟨(R Z3208 u110 110),(R Z7343 u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z665,Z4604,Z665,Z665⟩,⟨(R Z1495 u85 85),(R Z5870 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,⟨Z3373,Z7565,Z3373,Z3373⟩⟩,⟨⟨(R Z904 u20 20),Z5090,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u91 Z1592 91),(R (R Z6210 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2774,(R (R Z7003 u46 46) u110 110),Z2774,Z2774⟩,⟨Z3637,Z7684,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,Z5507,Z1139,Z1139⟩,⟨(R u37 Z1911 37),(R Z6568 u98 98),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2978 121),(R Z7215 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z484,Z4412,Z484,Z484⟩,⟨(R u27 Z1362 27),Z5760,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2291 37),Z6795,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3264,(R (R Z7385 u46 46) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u80 Z708 80),Z4676,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1512,(R Z5992 u98 98),Z1512,Z1512⟩,⟨Z2626,(R Z6919 u85 85),Z2626,Z2626⟩,⟨Z3418,(R (R (R Z7590 u85 85) u98 98) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z934,Z5147,Z934,Z934⟩,⟨(R u80 Z1644 80),Z6278,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2805 u120 120),Z7030,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R Z7765 u98 98),(R u1 Z16 1)⟩,⟨(R u84 Z1033 84),Z5219,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1786,(R (R Z6412 u85 85) u98 98),Z1786,Z1786⟩,⟨Z2863,Z7092,Z2863,Z2863⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4174 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,Z5641,Z1183,Z1183⟩,⟨(R u121 Z2093 121),(R (R Z6658 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3100,(R Z7254 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),(R Z4500 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5805,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z6827,Z2415,Z2415⟩,⟨Z3284,Z7510,Z3284,Z3284⟩⟩,⟨⟨Z765,Z4915,Z765,Z765⟩,⟨Z1539,(R (R Z6078 u46 46) u110 110),Z1539,Z1539⟩,⟨(R Z2670 u20 20),(R (R (R Z6965 u46 46) u85 85) u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3525,(R Z7627 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7796,(R u65 Z32 65)⟩,⟨Z1095,Z5462,Z1095,Z1095⟩,⟨Z1828,(R Z6454 u98 98),Z1828,Z1828⟩,⟨(R u121 Z2934 121),Z7126,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z343,(R Z4240 u120 120),Z343,Z343⟩,⟨(R u8 Z1217 8),Z5715,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2175,Z6698,Z2175,Z2175⟩,⟨(R u121 Z3150 121),(R Z7307 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4552,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5849 u120 120),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u57 Z2493 57),(R (R (R Z6863 u46 46) u108 108) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3319,(R (R (R Z7546 u46 46) u108 108) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5021,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u27 Z1560 27),(R (R Z6146 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2720 37),(R Z6985 u108 108),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3598,Z7658,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R (R Z7839 u46 46) u110 110),(R u65 Z64 65)⟩,⟨Z1111,Z5487,Z1111,Z1111⟩,⟨(R u37 Z1888 37),(R (R Z6542 u98 98) u108 108),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u57 Z2950 57),(R Z7181 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5742,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z6728,Z2233,Z2233⟩,⟨Z3219,Z7351,Z3219,Z3219⟩⟩,⟨⟨Z670,Z4616,Z670,Z670⟩,⟨Z1500,(R Z5902 u85 85),Z1500,Z1500⟩,⟨Z2574,Z6889,Z2574,Z2574⟩,⟨Z3380,(R Z7569 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R Z909 u20 20),Z5115,(R Z909 u20 20),(R Z909 u20 20)⟩,⟨Z1606,Z6220,Z1606,Z1606⟩,⟨Z2778,(R (R (R Z7016 u46 46) u108 108) u110 110),Z2778,Z2778⟩,⟨Z3644,(R Z7692 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u85 85),Z5523,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6580 u46 46) u110 110),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2982 121),(R Z7224 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z502,Z4428,Z502,Z502⟩,⟨(R u27 Z1372 27),Z5776,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2320 101),(R Z6806 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3268,Z7392,Z3268,Z3268⟩⟩,⟨⟨(R Z722 u110 110),Z4688,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1516,(R (R Z6006 u46 46) u110 110),Z1516,Z1516⟩,⟨Z2642,(R Z6946 u85 85),Z2642,Z2642⟩,⟨Z3443,(R (R Z7594 u85 85) u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z5155,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u80 Z1651 80),(R Z6352 u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2815,Z7035,Z2815,Z2815⟩,⟨Z3752,(R Z7740 u98 98),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R Z7778 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),(R Z5427 u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1801,(R (R Z6424 u85 85) u108 108),Z1801,Z1801⟩,⟨Z2870,(R (R (R Z7101 u46 46) u85 85) u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4180,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R Z5659 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6665 u46 46) u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z3106 57),(R (R Z7259 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4516,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z5815,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),Z6836,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3297,Z7518,Z3297,Z3297⟩⟩,⟨⟨(R u80 Z804 80),(R Z4962 u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1543,Z6090,Z1543,Z1543⟩,⟨(R u84 Z2677 84),(R Z6969 u85 85),(R u84 Z2677 84),(R u84 Z2677 84)⟩,⟨Z3550,(R (R Z7637 u46 46) u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R (R Z7821 u46 46) u108 108) u110 110),(R u1 Z36 1)⟩,⟨Z1099,Z5467,Z1099,Z1099⟩,⟨Z1838,(R (R Z6469 u46 46) u110 110),Z1838,Z1838⟩,⟨(R u121 Z2938 121),(R Z7135 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4316,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1229,(R Z5721 u120 120),Z1229,Z1229⟩,⟨(R Z2217 u108 108),Z6713,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3180,(R Z7323 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z628,Z4572,Z628,Z628⟩,⟨Z1455,(R Z5853 u120 120),Z1455,Z1455⟩,⟨(R u121 Z2532 121),(R Z6868 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3327,(R (R Z7553 u46 46) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z836 1),Z5026,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1571 27),Z6154,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2738 101),Z6990,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,(R (R Z7673 u46 46) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4068,Z7848,(R Z87 u98 98)⟩,⟨Z1115,Z5493,Z1115,Z1115⟩,⟨(R u101 Z1893 101),(R Z6550 u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2954 57),(R Z7202 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,Z4376,Z459,Z459⟩,⟨Z1330,Z5750,Z1330,Z1330⟩,⟨Z2238,(R (R Z6742 u46 46) u110 110),Z2238,Z2238⟩,⟨Z3246,(R Z7361 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z679,(R Z4636 u120 120),Z679,Z679⟩,⟨Z1504,Z5946,Z1504,Z1504⟩,⟨(R Z2588 u98 98),Z6903,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3392,(R Z7576 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z918,Z5127,Z918,Z918⟩,⟨(R Z1629 u16 16),(R Z6244 u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2796,(R Z7021 u108 108),Z2796,Z2796⟩,⟨Z3651,(R (R (R Z7712 u46 46) u108 108) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨Z1147,Z5587,Z1147,Z1147⟩,⟨(R u37 Z1971 37),(R (R (R Z6630 u46 46) u108 108) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7232 u46 46) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z508,Z4444,Z508,Z508⟩,⟨(R u91 Z1379 91),(R Z5784 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R (R (R Z6812 u46 46) u85 85) u110 110),Z2392,Z2392⟩,⟨Z3272,(R Z7492 u85 85),Z3272,Z3272⟩⟩,⟨⟨(R Z745 u16 16),Z4704,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1520,Z6014,Z1520,Z1520⟩,⟨Z2647,Z6950,Z2647,Z2647⟩,⟨Z3449,(R Z7600 u85 85),Z3449,Z3449⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5161 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6374 u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2830,Z7044,Z2830,Z2830⟩,⟨Z3775,(R (R Z7751 u98 98) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R (R Z7783 u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),Z5441,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1814 u103 103),(R Z6430 u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2884 u40 40),(R Z7106 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z294 u72 72),Z4196,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1199,Z5678,Z1199,Z1199⟩,⟨Z2132,(R (R Z6672 u46 46) u110 110),Z2132,Z2132⟩,⟨(R u121 Z3132 121),(R Z7275 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4532,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1404 27),(R Z5824 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),(R Z6844 u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3306,(R (R (R Z7525 u46 46) u98 98) u110 110),Z3306,Z3306⟩⟩,⟨⟨(R u80 Z810 80),Z5003,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1547,Z6114,Z1547,Z1547⟩,⟨Z2687,Z6973,Z2687,Z2687⟩,⟨Z3572,(R Z7647 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7831 u108 108),(R u1 Z40 1)⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨Z1854,(R Z6494 u98 98),Z1854,Z1854⟩,⟨(R u121 Z2942 121),(R (R Z7158 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z359 8),Z4328,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1254,Z5726,Z1254,Z1254⟩,⟨Z2222,Z6719,Z2222,Z2222⟩,⟨Z3202,(R Z7333 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z642,Z4588,Z642,Z642⟩,⟨Z1470,Z5861,Z1470,Z1470⟩,⟨Z2553,(R (R Z6872 u46 46) u110 110),Z2553,Z2553⟩,⟨Z3352,Z7561,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z866 65),Z5039,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R Z6184 u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2764,(R Z6997 u98 98),Z2764,Z2764⟩,⟨Z3620,(R (R Z7677 u46 46) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4086,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,(R Z5503 u120 120),Z1135,Z1135⟩,⟨(R u101 Z1902 101),(R Z6558 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2974 121),Z7210,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z478,Z4400,Z478,Z478⟩,⟨Z1354,Z5755,Z1354,Z1354⟩,⟨Z2243,(R (R Z6758 u46 46) u110 110),Z2243,Z2243⟩,⟨Z3259,(R Z7379 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z700 80),(R Z4660 u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1508,Z5974,Z1508,Z1508⟩,⟨(R Z2593 u98 98),(R Z6907 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3412,(R Z7584 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u84 Z924 84),Z5142,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1635 80),(R Z6266 u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2801 u120 120),(R (R Z7025 u46 46) u110 110),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3665,(R (R Z7719 u46 46) u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4148,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1158,(R Z5594 u120 120),Z1158,Z1158⟩,⟨(R u104 Z2048 104),(R Z6642 u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7243,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4460,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5788,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,(R Z6816 u85 85),Z2403,Z2403⟩,⟨Z3276,(R Z7497 u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z754 80),(R Z4714 u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1528,Z6024,Z1528,Z1528⟩,⟨Z2652,Z6955,Z2652,Z2652⟩,⟨Z3491,(R (R Z7615 u85 85) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z1025 84),(R Z5187 u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1726,(R (R Z6380 u46 46) u110 110),Z1726,Z1726⟩,⟨Z2847,Z7056,Z2847,Z2847⟩,⟨Z3787,(R (R (R Z7755 u46 46) u98 98) u110 110),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R Z7762 u98 98),(R u1 Z10 1)⟩,⟨(R u84 Z1030 84),Z5216,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1737,Z6394,Z1737,Z1737⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7085 u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z189 u72 72),Z4160,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,Z5606,Z1180,Z1180⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R Z6655 u46 46) u110 110),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨Z3076,(R (R (R Z7251 u46 46) u98 98) u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z544 91),Z4484,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5799,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,(R (R Z6823 u46 46) u110 110),Z2411,Z2411⟩,⟨Z3281,(R Z7502 u98 98),Z3281,Z3281⟩⟩,⟨⟨(R u80 Z760 80),Z4728,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1536,(R Z6064 u98 98),Z1536,Z1536⟩,⟨Z2661,(R (R Z6961 u85 85) u98 98),Z2661,Z2661⟩,⟨Z3519,(R (R (R Z7621 u46 46) u85 85) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,Z7791,(R u65 Z29 65)⟩,⟨Z1066,Z5458,Z1066,Z1066⟩,⟨Z1822,(R Z6441 u85 85),Z1822,Z1822⟩,⟨(R u121 Z2931 121),(R (R Z7122 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1210,Z5708,Z1210,Z1210⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z6690,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3143 121),(R (R Z7282 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4544,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5839 u120 120),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u80 Z2471 80),Z6852,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3315 u120 120),(R Z7532 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z822 80),(R Z5017 u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1552,(R Z6132 u98 98),Z1552,Z1552⟩,⟨(R u37 Z2703 37),Z6980,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3593,(R (R Z7654 u46 46) u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R (R Z7836 u46 46) u110 110),(R u1 Z45 1)⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨(R u37 Z1880 37),Z6517,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2947 57),Z7163,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z429,(R Z4356 u120 120),Z429,Z429⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5737,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,(R (R Z6725 u46 46) u110 110),Z2230,Z2230⟩,⟨(R Z3209 u110 110),(R Z7346 u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z666,(R Z4606 u120 120),Z666,Z666⟩,⟨Z1496,(R Z5871 u120 120),Z1496,Z1496⟩,⟨Z2562,Z6883,Z2562,Z2562⟩,⟨Z3375,Z7566,Z3375,Z3375⟩⟩,⟨⟨(R Z905 u20 20),Z5091,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u91 Z1596 91),(R (R Z6212 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2775,Z7005,Z2775,Z2775⟩,⟨Z3639,Z7685,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5508,Z1140,Z1140⟩,⟨(R u37 Z1912 37),(R Z6574 u108 108),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 Z2979 121),(R (R Z7217 u85 85) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z488,Z4416,Z488,Z488⟩,⟨(R u27 Z1363 27),(R Z5764 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z6797,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3265,(R (R Z7386 u46 46) u110 110),Z3265,Z3265⟩⟩,⟨⟨(R u80 Z709 80),(R Z4680 u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1513,Z5994,Z1513,Z1513⟩,⟨Z2632,Z6921,Z2632,Z2632⟩,⟨Z3433,(R (R (R (R Z7591 u46 46) u85 85) u98 98) u110 110),Z3433,Z3433⟩⟩,⟨⟨Z936,Z5148,Z936,Z936⟩,⟨(R u80 Z1646 80),Z6280,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2806,Z7031,Z2806,Z2806⟩,⟨Z3726,(R (R (R Z7735 u46 46) u98 98) u110 110),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R Z7767 u98 98),(R u1 Z17 1)⟩,⟨(R u84 Z1034 84),Z5221,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1787,(R Z6414 u85 85),Z1787,Z1787⟩,⟨Z2864,Z7094,Z2864,Z2864⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4176 u120 120),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1184,(R Z5648 u120 120),Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R (R Z6660 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3101 u108 108),(R Z7255 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4504,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z5811 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R Z6829 u98 98),Z2418,Z2418⟩,⟨Z3291,(R Z7512 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z768,Z4956,Z768,Z768⟩,⟨Z1540,(R (R Z6080 u46 46) u110 110),Z1540,Z1540⟩,⟨(R Z2672 u20 20),(R Z6966 u85 85),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3536,(R Z7628 u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R (R (R Z7818 u46 46) u108 108) u110 110),(R u65 Z33 65)⟩,⟨Z1096,Z5463,Z1096,Z1096⟩,⟨Z1832,(R Z6456 u98 98),Z1832,Z1832⟩,⟨(R u121 Z2935 121),(R (R (R Z7131 u46 46) u98 98) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4244,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1221 8),Z5716,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2179,Z6700,Z2179,Z2179⟩,⟨Z3155,(R Z7313 u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z615 u108 108),Z4554,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5850,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u121 Z2516 121),(R Z6864 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,(R Z7547 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5022,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u27 Z1564 27),(R (R Z6147 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),(R (R Z6986 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3601,Z7659,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R (R Z7840 u46 46) u110 110),(R u65 Z66 65)⟩,⟨Z1112,(R Z5490 u120 120),Z1112,Z1112⟩,⟨(R u101 Z1890 101),(R (R Z6544 u98 98) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2951 57),(R (R Z7182 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4366,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5747 u120 120),Z1307,Z1307⟩,⟨Z2235,Z6734,Z2235,Z2235⟩,⟨Z3233,(R (R Z7355 u98 98) u108 108),Z3233,Z3233⟩⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨Z1501,Z5910,Z1501,Z1501⟩,⟨Z2578,(R (R Z6895 u46 46) u110 110),Z2578,Z2578⟩,⟨Z3382,(R (R Z7571 u85 85) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z910 84),Z5116,(R u84 Z910 84),(R u84 Z910 84)⟩,⟨Z1621,Z6222,Z1621,Z1621⟩,⟨Z2779,(R Z7018 u108 108),Z2779,Z2779⟩,⟨Z3645,(R Z7693 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u85 85),(R Z5538 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),Z6586,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7225 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z504,Z4432,Z504,Z504⟩,⟨(R u27 Z1374 27),(R Z5779 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2322 101),(R Z6807 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3269,(R Z7489 u85 85),Z3269,Z3269⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1517,(R (R Z6007 u46 46) u110 110),Z1517,Z1517⟩,⟨Z2644,Z6947,Z2644,Z2644⟩,⟨Z3445,(R (R Z7595 u85 85) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u91 Z973 91),Z5156,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u80 Z1652 80),(R Z6362 u98 98),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2824,Z7036,Z2824,Z2824⟩,⟨Z3754,(R (R (R (R Z7748 u46 46) u98 98) u108 108) u110 110),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R Z7779 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),Z5431,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1811,(R (R (R Z6425 u46 46) u85 85) u110 110),Z1811,Z1811⟩,⟨Z2872,(R Z7103 u85 85),Z2872,Z2872⟩⟩,⟨⟨Z247,Z4184,Z247,Z247⟩,⟨(R Z1196 u85 85),Z5661,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R (R Z6666 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u57 Z3112 57),Z7264,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z560,Z4520,Z560,Z560⟩,⟨(R u27 Z1398 27),Z5816,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u103 103),Z6837,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3300,Z7519,Z3300,Z3300⟩⟩,⟨⟨(R u80 Z806 80),Z4963,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1544,Z6092,Z1544,Z1544⟩,⟨Z2681,(R Z6970 u85 85),Z2681,Z2681⟩,⟨Z3563,Z7640,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R (R (R Z7822 u46 46) u108 108) u110 110),(R u1 Z37 1)⟩,⟨Z1100,(R Z5469 u120 120),Z1100,Z1100⟩,⟨(R Z1843 u40 40),(R (R Z6470 u46 46) u110 110),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2939 121),(R (R Z7139 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4320,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1232 84),Z5722,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2219 u108 108),Z6715,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3188,(R (R (R Z7326 u46 46) u85 85) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z637,(R Z4576 u120 120),Z637,Z637⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨Z2537,(R (R Z6869 u46 46) u110 110),Z2537,Z2537⟩,⟨Z3337,(R (R Z7554 u46 46) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z842 1),Z5029,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1572 27),Z6156,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2740 101),(R Z6992 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3616,(R (R Z7674 u46 46) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z4072,Z7849,Z88⟩,⟨Z1132,(R Z5495 u120 120),Z1132,Z1132⟩,⟨(R u101 Z1898 101),(R Z6552 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),Z7206,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z471,Z4380,Z471,Z471⟩,⟨Z1345,Z5751,Z1345,Z1345⟩,⟨Z2239,Z6745,Z2239,Z2239⟩,⟨Z3247,(R (R Z7364 u46 46) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨Z1505,Z5954,Z1505,Z1505⟩,⟨(R Z2590 u98 98),(R Z6904 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3397,(R (R Z7578 u85 85) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u84 Z920 84),Z5128,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1630 u16 16),Z6246,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2797,(R (R Z7022 u46 46) u110 110),Z2797,Z2797⟩,⟨Z3658,(R Z7713 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4140,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1148,Z5588,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R (R (R Z6632 u46 46) u108 108) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7234,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨(R u91 Z1380 91),(R Z5785 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2395,(R Z6813 u85 85),Z2395,Z2395⟩,⟨Z3273,(R (R Z7494 u85 85) u108 108),Z3273,Z3273⟩⟩,⟨⟨(R u80 Z751 80),Z4708,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1521,Z6016,Z1521,Z1521⟩,⟨Z2648,(R Z6952 u108 108),Z2648,Z2648⟩,⟨Z3465,(R Z7602 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1018 84),Z5162,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6376 u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2831,(R Z7046 u108 108),Z2831,Z2831⟩,⟨Z3776,(R (R Z7752 u98 98) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z7784 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z1044,Z5442,Z1044,Z1044⟩,⟨(R Z1817 u103 103),(R Z6432 u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7108 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z295 u72 72),Z4200,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1200 u85 85),Z5691,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6674,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3136 121),(R (R Z7278 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z588 u16 16),Z4536,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1421 91),(R Z5828 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,(R Z6846 u98 98),Z2435,Z2435⟩,⟨Z3309,(R Z7526 u98 98),Z3309,Z3309⟩⟩,⟨⟨(R u80 Z813 80),Z5009,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1548,(R Z6117 u85 85),Z1548,Z1548⟩,⟨(R u84 Z2688 84),(R (R Z6976 u46 46) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3574,(R Z7648 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7832 u108 108),(R u1 Z41 1)⟩,⟨Z1104,Z5475,Z1104,Z1104⟩,⟨(R u104 Z1863 104),(R Z6496 u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2943 121),(R (R Z7159 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z365 8),Z4332,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5731,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,Z6720,Z2224,Z2224⟩,⟨(R Z3205 u110 110),Z7334,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z643,Z4592,Z643,Z643⟩,⟨Z1476,(R Z5863 u120 120),Z1476,Z1476⟩,⟨Z2554,(R (R Z6873 u46 46) u110 110),Z2554,Z2554⟩,⟨Z3357,Z7562,Z3357,Z3357⟩⟩,⟨⟨(R Z878 u85 85),Z5044,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z6186,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2766,(R Z6998 u98 98),Z2766,Z2766⟩,⟨Z3632,Z7678,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,(R Z5504 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R Z6560 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2975 121),Z7211,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z480,Z4402,Z480,Z480⟩,⟨Z1355,(R Z5757 u120 120),Z1355,Z1355⟩,⟨Z2244,(R (R Z6773 u46 46) u110 110),Z2244,Z2244⟩,⟨Z3260,(R Z7381 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z702,Z4664,Z702,Z702⟩,⟨Z1509,(R Z5977 u85 85),Z1509,Z1509⟩,⟨Z2594,(R (R Z6911 u46 46) u110 110),Z2594,Z2594⟩,⟨Z3413,(R Z7585 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z925 84),(R Z5144 u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1640 80),(R (R Z6269 u46 46) u110 110),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2802 u120 120),(R (R Z7026 u46 46) u110 110),(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3666,(R (R Z7720 u46 46) u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4150,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1164,Z5595,Z1164,Z1164⟩,⟨(R (R u104 (R Z2058 u103 103) 104) u120 120),(R Z6644 u108 108),(R (R u104 (R Z2058 u103 103) 104) u120 120),(R (R u104 (R Z2058 u103 103) 104) u120 120)⟩,⟨Z3052,Z7244,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4464,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5789,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z6817 u85 85),Z2404,Z2404⟩,⟨Z3277,(R Z7498 u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z755 80),(R Z4716 u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1530,Z6030,Z1530,Z1530⟩,⟨Z2653,Z6956,Z2653,Z2653⟩,⟨Z3493,(R (R Z7616 u85 85) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1026 84),(R Z5189 u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1733,Z6382,Z1733,Z1733⟩,⟨Z2850,Z7057,Z2850,Z2850⟩,⟨Z3793,(R (R (R Z7756 u46 46) u98 98) u110 110),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31150 ok31150)
