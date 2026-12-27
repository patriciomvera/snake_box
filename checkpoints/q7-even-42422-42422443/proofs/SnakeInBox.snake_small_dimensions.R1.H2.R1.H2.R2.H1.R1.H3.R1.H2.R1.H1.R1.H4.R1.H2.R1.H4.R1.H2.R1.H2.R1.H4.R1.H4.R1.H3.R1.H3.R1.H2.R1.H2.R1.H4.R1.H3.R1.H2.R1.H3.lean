import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s38873 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3227907) (lf 1153030366995988512) (lf 548869)) (node (lf 34636696838159) (lf 1144026463994478599) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 9298122885732774887482) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321753) (lf 1022424879901212728) (lf 6510321753) (lf 6510321753))) (node (node (lf 1384593) (lf 3277113) (lf 1153025970560024632) (lf 1384593)) (node (lf 15503515811) (lf 1144040757645852677) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 1117015860944044110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 7305586270103599759372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 8486484145493424947230) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 1022408384273760268) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 140753462165712) (lf 6789140487533087719438) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10805780629) (lf 1008901983103090734) (lf 10805780629) (lf 10805780629)) (node (lf 12819308695) (lf 7527109350565335220276) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438467608) (lf 1022407285701640218) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023639) (lf 1153012774138593302) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204359) (lf 3244301) (lf 7674701308757696561188) (lf 1204359)) (node (lf 855771900802187414) (lf 139647037456462) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228325425) (lf 9372062984415078187066) (lf 4228325425) (lf 4228325425)) (node (lf 123709555343520) (lf 1130531062436134972) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 11476787339) (lf 3342661) (lf 891816086486958140) (lf 11476787339)) (node (lf 12416524455) (lf 8043564129339985739806) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 9298140915524447191126) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 1153018271025725452) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 9298275992726942973982) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229187940496) (lf 1022401787338113038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 1153024868229808142) (lf 2056437) (lf 2056437))) (node (node (lf 10671579275) (lf 963869285364187188) (lf 10671579275) (lf 10671579275)) (node (lf 1107989973884518550) (lf 1008905279020580916) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885001) (lf 1022418281220735008) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 1153049058022850582) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3211543) (lf 855775194840023078) (lf 1220741)) (node (lf 1008894837821472912) (lf 1026940570734198874) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 9371909871923351961676) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 1022431477910601798) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13758505101) (lf 3227993) (lf 891820484533469252) (lf 13758505101)) (node (lf 11745452195) (lf 7896044219945569435678) (lf 11745452195) (lf 11745452195)) (node (lf 981896882577490058) (lf 9150612001129799385178) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859787) (lf 140746884349964) (lf 1859787) (lf 1859787))) (node (node (lf 1253525) (lf 810734803271188510) (lf 1253525) (lf 1253525)) (node (lf 12148170899) (lf 9371783754641110941742) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 140754333843470) (lf 14161584277) (lf 14161584277)) (node (lf 8389599349) (lf 6789122476433113088020) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 102263507501114) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 9371927873127721943092) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057755) (lf 1022421580024102948) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 1153025968546758682) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335889) (lf 3227941) (lf 7305793455477668479024) (lf 335889)) (node (lf 125906229436579) (lf 1135030260326170720) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 9372062994310682837068) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 140754334449752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783705509597364358) (lf 3342687) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103365502861452) (lf 9371864810638310735902) (lf 103365502861452) (lf 103365502861452)) (node (lf 112713566560397) (lf 9298276029010826690656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1153003977508569102) (lf 1958119) (lf 1958119))) (node (node (lf 7895918115861830975622) (lf 1035914784640122910) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593222676) (lf 8265105211006091182126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839052823) (lf 140754333892628) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 1153029266679037972) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 963882479369502796) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 8412634134196832010298) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620383) (lf 1022431475763118118) (lf 8523620383) (lf 8523620383)) (node (lf 2089087) (lf 8560118000500578123808) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 972865486616985632) (lf 155659)) (node (lf 88521357615255) (lf 119855693643854) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 8486484160886587736122) (lf 12819325087) (lf 12819325087)) (node (lf 6510288929) (lf 124806918537272) (lf 6510288929) (lf 6510288929))) (node (node (lf 1646761) (lf 3440955) (lf 891813887463702584) (lf 1646761)) (node (lf 2751782949) (lf 1135043454465704056) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1135032458745249870) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 6789122472035066576908) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3424627) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 8412724190796216795166) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 1022421578413490188) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753059315888) (lf 7305658328797149446158) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14563942553) (lf 1116988374025961518) (lf 14563942553) (lf 14563942553)) (node (lf 12819259559) (lf 8264979113515059462196) (lf 12819259559) (lf 12819259559)) (node (lf 15101272279) (lf 1130506870898262042) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164280) (lf 7010609507207108591638) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3211535) (lf 1044925280483508260) (lf 1335435)) (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 4094107681) (lf 1008918473160114252) (lf 4094107681) (lf 4094107681)) (node (lf 1153045214162190496) (lf 1022431477373730878) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 1153035866433257532) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 9371729702649489375262) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 9150611998930776129622) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 7674674273965792755724) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 1450159) (lf 810743595673223214) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 1022408384407977998) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 891790797719519246) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1008905281637974068) (lf 14698111123) (lf 14698111123)) (node (lf 8120639541) (lf 1135006070466002996) (lf 8120639541) (lf 8120639541)) (node (lf 9150593986187843141784) (lf 1022425977802244128) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 1153009475872096282) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3326231) (lf 140748629180454) (lf 122887)) (node (lf 12013838499) (lf 1135026961791287386) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 140752723689542) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 43433863667727) (lf 3359067) (lf 936857580318883910) (lf 43433863667727)) (node (lf 12550758539) (lf 8486340030305348829214) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688581) (lf 9298194960918998990938) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 7231790287708884205582) (lf 1663147) (lf 1663147))) (node (node (lf 10256524826167014998022) (lf 86870344712222) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 8265060175009817395246) (lf 12550824099) (lf 12550824099)) (node (lf 16443285653) (lf 1022407285298987028) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 7010501419716539875348) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845205) (lf 1008908580038639674) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 9298167918430513791028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489067610) (lf 1022435873675477028) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 6789149504627947126816) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3162407) (lf 8560181059691454447664) (lf 598057)) (node (lf 8412526037914533249156) (lf 1144037459110920199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151012419) (lf 1026938369496236110) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 140753059471464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140973581) (lf 3391845) (lf 1140973581) (lf 1140973581)) (node (lf 26941189349391) (lf 1026907583170592798) (lf 26941189349391) (lf 26941189349391)) (node (lf 114362968260748) (lf 9371981942711529554020) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040911023) (lf 1153006176531857422) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 1144001175226662917) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 9150566940944269787182) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 7010456384819777716246) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214846491) (lf 1008918475643289676) (lf 2214846491) (lf 2214846491)) (node (lf 1548475) (lf 963872580610670650) (lf 1548475) (lf 1548475)) (node (lf 8523571279) (lf 140752723427366) (lf 8523571279) (lf 8523571279)) (node (lf 1153061709118619838) (lf 7969840204539308245024) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 7010510435711887654948) (lf 548883)) (node (lf 105014166282391) (lf 125353251864654) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819226783) (lf 8412724206189379584058) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 1022421581634715708) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1812045835) (lf 3350935) (lf 1153049060304551992) (lf 1812045835)) (node (lf 3288670245) (lf 1144050653854679160) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1144040757645852750) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 7305631306099873546252) (lf 15638257833) (lf 15638257833))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458745999) (lf 9371954882630858309662) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632368042000) (lf 1022435872064864268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 1153018271159943182) (lf 958515) (lf 958515))) (node (node (lf 32437673615371) (lf 1144009971790233646) (lf 32437673615371) (lf 32437673615371)) (node (lf 16577454247) (lf 7896125296833490157620) (lf 16577454247) (lf 16577454247)) (node (lf 123709622509769) (lf 1022431474957811738) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956299993) (lf 7969849206241004863510) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1597603) (lf 3326223) (lf 1153018272770555942) (lf 1597603)) (node (lf 6509830169) (lf 1135024762768031830) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969646010416) (lf 1135019264605536332) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876195) (lf 140754334236734) (lf 1876195) (lf 1876195))) (node (node (lf 1207006482449645572) (lf 3490127) (lf 140750105575484) (lf 1207006482449645572)) (node (lf 1400875) (lf 8043591150937750011934) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9298276023513268551766) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 7674692288364302270476) (lf 909355) (lf 909355))) (node (node (lf 1243006692703223812) (lf 3441023) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1450129) (lf 7527109347266800336942) (lf 1450129) (lf 1450129)) (node (lf 1728659) (lf 1022421578547707918) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 1153040261392826382) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776339) (lf 1035926879402246196) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 9150548929844295155764) (lf 12416622761) (lf 12416622761)) (node (lf 104576584816600607743361050) (lf 137999447457824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9187586568371679461560) (lf 7010591495007622332442) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3277083) (lf 1153022671488221232) (lf 1171591)) (node (lf 55528894308389) (lf 1144034161046044762) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 8486511192379956658252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1044961022799544484) (lf 1044959922079203408) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81605370723245044590043142) (lf 3195229) (lf 1153049061244076102) (lf 81605370723245044590043142)) (node (lf 12684976269) (lf 918821190637289502) (lf 12684976269) (lf 12684976269)) (node (lf 59929625501773) (lf 9372081016405773746266) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389501005) (lf 6051207674188580175886) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777031044682629126) (lf 963857190736281630) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 963865983540903982) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070428668052) (lf 1022420479438716948) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2040053) (lf 7231952420594004721684) (lf 2040053) (lf 2040053))) (node (node (lf 12684894349) (lf 1035930177802911802) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029098) (lf 9371972909123995729972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305359) (lf 140754334023716) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347516) (lf 792721501521838112) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253511) (lf 3326247) (lf 140749300269104) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 1117018060839911524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1144031961552699470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 6051171644292049518604) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 25841409253391) (lf 1144001175227056158) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465223) (lf 9372081023002843512934) (lf 5436465223) (lf 5436465223)) (node (lf 16040927409) (lf 6936696425724523053070) (lf 16040927409) (lf 16040927409))) (node (node (lf 5972893717) (lf 810743599364210734) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 8486511175887282241582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 1022425977131155478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130791) (lf 6936696430122569564182) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636831121423) (lf 1035940073407561804) (lf 34636831121423) (lf 34636831121423)) (node (lf 2072765) (lf 1116994970222968890) (lf 2072765) (lf 2072765)) (node (lf 5839118367) (lf 1022425978875985968) (lf 5839118367) (lf 5839118367)) (node (lf 141304359002337) (lf 7969849211738563002400) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1153022670682914852) (lf 1204357)) (node (lf 105014032031887) (lf 136348368306254) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 9371954898024021098554) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709622460577) (lf 1022431477239513148) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403029131) (lf 3547567) (lf 855787289467928636) (lf 10403029131)) (node (lf 7046832169) (lf 6862972508620426952734) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 8265123247394833252438) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 1153011673955860492) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 9371972897029367824414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 140752723214348) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 1153022669206519822) (lf 811059) (lf 811059))) (node (node (lf 10404368998033136959498) (lf 918833288956182580) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 9298077846437966217268) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136903762043033) (lf 1044959918455324698) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 936831192039817238) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 172037) (lf 3277077) (lf 846767995585265702) (lf 172037)) (node (lf 15100813471) (lf 1008926169741606917) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 8412679180088710447180) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 124807723843652) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3260753) (lf 936853182272372798) (lf 1155211)) (node (lf 1433771) (lf 9297969747952281223198) (lf 1433771) (lf 1433771)) (node (lf 14698520779) (lf 9150593986731289870426) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 7969876222341210996748) (lf 1958115) (lf 1958115))) (node (node (lf 12147925139) (lf 123154228576263) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 8264979110216524578862) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 1022435872199081998) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 5903633724897170210836) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 1135006071204577332) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 8412697181293080428596) (lf 16711622809) (lf 16711622809)) (node (lf 137453651968154) (lf 1022408385884373028) (lf 137453651968154) (lf 137453651968154)) (node (lf 1024123) (lf 7674701303260138422298) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139271) (lf 3277089) (lf 1153024870511509552) (lf 139271)) (node (lf 11342749859) (lf 1026943869403299936) (lf 11342749859) (lf 11342749859)) (node (lf 15369543875) (lf 8486529206778466173004) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 138003205554264) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96217938927759) (lf 3162463) (lf 1153049062452035672) (lf 96217938927759)) (node (lf 12684927117) (lf 8412634118803669221406) (lf 12684927117) (lf 12684927117)) (node (lf 100344827939109294114947084) (lf 9371972933313251541088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546515) (lf 981871589245796382) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 1116988373153202222) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401671) (lf 1022431474555158548) (lf 5973401671) (lf 5973401671)) (node (lf 16980549813) (lf 1153024868632461332) (lf 16980549813) (lf 16980549813))) (node (node (lf 103364831690900) (lf 1135009369739460666) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 918836583800078394) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620439) (lf 1130506871703568422) (lf 8523620439) (lf 8523620439)) (node (lf 140754468946164) (lf 7231952427191074488352) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1253509) (lf 3375413) (lf 846777891189915704) (lf 1253509)) (node (lf 11342766243) (lf 1144039658604183652) (lf 11342766243) (lf 11342766243)) (node (lf 963880284776317062) (lf 1135026961187029070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3309929) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 9298122870339612098590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 1022399588180606988) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248886993) (lf 7969714093854136991758) (lf 17248886993) (lf 17248886993))) (node (node (lf 10268893333) (lf 963865986695086126) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 8486529190285791756334) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 137998776369174) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 720658409925640214) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080595991) (lf 1135019265209892940) (lf 2080595991) (lf 2080595991)) (node (lf 8523341883) (lf 8265105217603160948794) (lf 8523341883) (lf 8523341883)) (node (lf 12913288357932333449246) (lf 140752723509296) (lf 12913288357932333449246) (lf 12913288357932333449246)) (node (lf 17249050849) (lf 7305793446681575456800) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 7969930276531855818784) (lf 90119)) (node (lf 2080563215) (lf 1144026464598868044) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705583) (lf 9371909862027747311674) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 1022425979412856888) (lf 6510321745) (lf 6510321745))) (node (node (lf 1646737) (lf 3309881) (lf 882806688208945208) (lf 1646737)) (node (lf 15503581351) (lf 1144040758115811430) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1135030259721961550) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 6051252709085342334988) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221927) (lf 9150566932148176764958) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1022413881831981068) (lf 1712209) (lf 1712209)) (node (lf 140753462165680) (lf 7231862345302922264590) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 12416393365) (lf 1026916381478387758) (lf 12416393365) (lf 12416393365)) (node (lf 16577454265) (lf 837768491972378676) (lf 16577454265) (lf 16577454265)) (node (lf 12691900403601495359512) (lf 1022408385213284378) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 6936768487716607623190) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3260685) (lf 7969849213937586257956) (lf 1335431)) (node (lf 855771900802187406) (lf 981902375437156438) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228325409) (lf 9372080998813587701818) (lf 4228325409) (lf 4228325409)) (node (lf 140752589619360) (lf 140752723607612) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 13624270987) (lf 3162439) (lf 1153030368875036732) (lf 13624270987)) (node (lf 15637749927) (lf 8264925058224903012382) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 6936804511016068513804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 3288719377) (lf 9372062969021915398174) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 855762000700489742) (lf 2007267) (lf 2007267))) (node (node (lf 12550660251) (lf 981883683739484212) (lf 12550660251) (lf 12550660251)) (node (lf 1515577) (lf 1026919677798498356) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 1022420480244023328) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185305) (lf 6789122479731647971354) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1351813) (lf 3227927) (lf 891803991859052582) (lf 1351813)) (node (lf 1335331) (lf 1026940570868416602) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8265123241897275113548) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022435875957178438) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3277145) (lf 1153030369411907652) (lf 13758505101)) (node (lf 12550791339) (lf 8043618172535514284062) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 9298185953719744233562) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 5534689832924518449166) (lf 1859755) (lf 1859755))) (node (node (lf 12147957909) (lf 810734803405406238) (lf 12147957909) (lf 12147957909)) (node (lf 1532083) (lf 918829986730311726) (lf 1532083) (lf 1532083)) (node (lf 16443449541) (lf 1022399588717477908) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 720657310414012436) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 102263641718842) (lf 10805797005) (lf 10805797005)) (node (lf 33539064422427) (lf 8412724202890844700724) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605901) (lf 1022424878559035428) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 6789140497428692369440) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3260709) (lf 8560172052492199690288) (lf 598033)) (node (lf 12148088997) (lf 1135030260460388448) (lf 12148088997) (lf 12148088997)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 127558583386204) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 783713206245908614) (lf 3490145) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103365905514636) (lf 963857187447881758) (lf 103365905514636) (lf 103365905514636)) (node (lf 114912724033677) (lf 9372063005305799114848) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089199) (lf 5903651735997144842254) (lf 2089199) (lf 2089199))) (node (node (lf 1253401) (lf 1035914784774340638) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 9150548926545760272430) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1022401787874983958) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 140747421220884) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022454295) (lf 963882479503720524) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107765) (lf 9150503897146556252218) (lf 8389107765) (lf 8389107765)) (node (lf 6107619407) (lf 1022435873809694758) (lf 6107619407) (lf 6107619407)) (node (lf 14093884496544902529086) (lf 1153022670414479392) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 1153040262600785952) (lf 286731)) (node (lf 88521357615247) (lf 119855827861582) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 1044959920468590648) (lf 6510223393) (lf 6510223393))) (node (node (lf 7379454317793767374980) (lf 3473723) (lf 8560181064089500958776) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 1144050653250650117) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1144039658134208590) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 6936696424625011425292) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879587985) (lf 3539315) (lf 11879587985) (lf 11879587985)) (node (lf 105015105904783) (lf 8486511167091189219358) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 1022424876948422668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 747675609643401230) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 1116988373152940039) (lf 14564139161) (lf 14564139161)) (node (lf 12819259543) (lf 8412553066105004310580) (lf 12819259543) (lf 12819259543)) (node (lf 14564384969) (lf 1130507970409906202) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 846759199492243478) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3244303) (lf 6789194543922755797030) (lf 1597579)) (node (lf 53328528793625) (lf 1035945570965700694) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094042145) (lf 1026932871938031692) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 138001460723774) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3342663) (lf 972880879779774524) (lf 1155085)) (node (lf 12416589993) (lf 6862999530218191224862) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9371972927815693402198) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 8560117989505461846028) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 8043591159733843034158) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 1022413881966198798) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 1153030365788028942) (lf 2023651) (lf 2023651))) (node (node (lf 12550627467) (lf 1026919680013271092) (lf 12550627467) (lf 12550627467)) (node (lf 8120639529) (lf 1144013269854961716) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 1022431475360464928) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 6789194537325686030362) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 188423) (lf 3162395) (lf 7674674293757002055728) (lf 188423)) (node (lf 11476983971) (lf 1135026961187028999) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 140754334302278) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81604190059559036492267526) (lf 3490139) (lf 1153035867104346182) (lf 81604190059559036492267526)) (node (lf 11879669925) (lf 9150422816960100646942) (lf 11879669925) (lf 11879669925)) (node (lf 42336231399437) (lf 9371981937213971415130) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030763894587562) (lf 1153002877996924942) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 84023517438318590189256710) (lf 86866653331463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 8486421103894734667822) (lf 12550824083) (lf 12550824083)) (node (lf 134154915823812) (lf 1022408384810631188) (lf 134154915823812) (lf 134154915823812)) (node (lf 7852564533) (lf 1153011674492731412) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684845197) (lf 1008908580172857402) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550600218) (lf 9371954894725486215220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861196) (lf 124805576359972) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329235005) (lf 6789194540624220913696) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 1153030368069730352) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 1144037459715145824) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1035945568885194830) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 140754334580840) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731791) (lf 3424613) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 1035914782559551518) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713499443340) (lf 9372063007504822370404) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718383) (lf 6051252710184853962766) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 1144001175697211422) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 9298140893534214635566) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1022418280549646358) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 693636812161368086) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 1008918475777507404) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548469) (lf 981886979388588090) (lf 1548469) (lf 1548469)) (node (lf 6107553823) (lf 140754334040102) (lf 6107553823) (lf 6107553823)) (node (lf 1148555360443678910) (lf 846764697050382368) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 1153018272636338212) (lf 548899)) (node (lf 105014166282383) (lf 125353386082382) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 8486511182484352008250) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 1022424880169648188) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812062219) (lf 3375425) (lf 7231979464182001549372) (lf 1812062219)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1135043453861691470) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 7674566187574735667212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 8486529181489698734110) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 124803965747212) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 6936804512115580141582) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1144009971924451374) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454231) (lf 8043699249423435006004) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930391) (lf 1022435873004388378) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956299961) (lf 855766398747000854) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 828753597075750950) (lf 7158066364012550996100)) (node (lf 10625756950164884619280) (lf 1135024762902249558) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1441185969646010400) (lf 1144026463994495052) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1892579) (lf 1022425980218163268) (lf 1892579) (lf 1892579))) (node (node (lf 1207006482650996740) (lf 3178833) (lf 1153049060572987452) (lf 1207006482650996740)) (node (lf 3959808043) (lf 8264952079822667284510) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 9372062999808240975958) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 1153024868095590412) (lf 811051) (lf 811051))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 837765193437495342) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1022424877082640398) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1044913185855602702) (lf 2056403) (lf 2056403))) (node (node (lf 120407194820755) (lf 1116991672560844852) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 9298122882434240004148) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1044959918857977888) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302006923448) (lf 7010609509406131847194) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1237127) (lf 3178785) (lf 7010609521500759752752) (lf 1237127)) (node (lf 10773132748219717271556) (lf 1144034160575987719) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953940561512800755716) (lf 9150593979034708475980) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003056068993060733092) (lf 140752723771472) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044522893318) (lf 3244381) (lf 972891874896052304) (lf 81605370723245044522893318)) (node (lf 12685025445) (lf 7896125284738862252062) (lf 12685025445) (lf 12685025445)) (node (lf 51132727140365) (lf 8486529217773582450784) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 6789077437138304417806) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 981871586225405957) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286629) (lf 981880382318821422) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 1022421578950361108) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712114357) (lf 828743701471100948) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684796045) (lf 1035930177937129530) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 9371981916323250487348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620443) (lf 1022413883576811558) (lf 8523620443) (lf 8523620443)) (node (lf 14020088513050675216444) (lf 1153018272367902752) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1384583) (lf 3440943) (lf 1153049059767681072) (lf 1384583)) (node (lf 10847144904496058220550) (lf 1117018059967332359) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768226848774) (lf 1008926169741606990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 34637770743823) (lf 8043744273325080887326) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 9372081032898448162936) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936145) (lf 7010483402019495477262) (lf 17248936145) (lf 17248936145))) (node (node (lf 3825475609) (lf 837765197128482862) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 9150593962542034059310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068054) (lf 1022431474689376278) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130775) (lf 7010483406417541988374) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846479) (lf 1035940073541779532) (lf 2214846479) (lf 2214846479)) (node (lf 1564735) (lf 1135009369000886330) (lf 1564735) (lf 1564735)) (node (lf 8523538463) (lf 1022431476434206768) (lf 8523538463) (lf 8523538463)) (node (lf 17249067257) (lf 855771896305139744) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 846766896073637924) (lf 1335429)) (node (lf 105014031999119) (lf 138547391594574) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228358201) (lf 9298185936127558189114) (lf 4228358201) (lf 4228358201)) (node (lf 141302345441441) (lf 1022435875286089788) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476770955) (lf 3195205) (lf 8560145037491505184828) (lf 11476770955)) (node (lf 7046897705) (lf 7527055295275178770462) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 8412697199984778100822) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 6789149493632830849036) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 9150620975343705309214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 140754333827084) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 7010609502809062080526) (lf 679987) (lf 679987))) (node (node (lf 10404369013426501148690) (lf 918833289090400308) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1107989974287270038) (lf 9371864822732938641460) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272265) (lf 1022407286104293408) (lf 15101272265) (lf 15101272265)) (node (lf 141303956283609) (lf 1153035863883120662) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 303109) (lf 3293461) (lf 8560136018197622521894) (lf 303109)) (node (lf 123705863954585) (lf 1008926172224684122) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 8486466156383682871372) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 1044959921273897028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758472331) (lf 3342673) (lf 1044939574134669374) (lf 13758472331)) (node (lf 1400995) (lf 9371756724247253647390) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 9298167939321234718810) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 1220755) (lf 138547391594503) (lf 1220755) (lf 1220755)) (node (lf 1482931) (lf 8412553062806469427246) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 124804099964942) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 6789077440436839301140) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1144013270325116980) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280857) (lf 8486484157588052852788) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020317460381850) (lf 1022413883442593828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1040507) (lf 7969849208440028119066) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3326241) (lf 7231979457584931782704) (lf 204807)) (node (lf 99517145063587) (lf 1035951068658057312) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758963909) (lf 9150611993433217990732) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96217938911371) (lf 3244383) (lf 140753058463836) (lf 96217938911371)) (node (lf 103365905563812) (lf 8486421095098641645598) (lf 103365905563812) (lf 103365905563812)) (node (lf 100344827939107644646129676) (lf 9150621011627589025888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 7969669057857863204878) (lf 8523735119) (lf 8523735119))) (node (node (lf 118208171532435) (lf 1008893186875850782) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 1135002771931119662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401623) (lf 124804502618132) (lf 5973401623) (lf 5973401623)) (node (lf 2007269) (lf 7231979442191768993812) (lf 2007269) (lf 2007269))) (node (node (lf 103364831690892) (lf 1144016568860000314) (lf 103364831690892) (lf 103364831690892)) (node (lf 1548349) (lf 7896125300132025040954) (lf 1548349) (lf 1548349)) (node (lf 6510272543) (lf 1022421580158320678) (lf 6510272543) (lf 6510272543)) (node (lf 1153060609606975676) (lf 7305739403486046912544) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1384581) (lf 3424565) (lf 1153024871048380472) (lf 1384581)) (node (lf 11745435815) (lf 1144039658738401380) (lf 11745435815) (lf 11745435815)) (node (lf 1035937878814244998) (lf 1144034160575987790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 7231790286609372577804) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 9371909846634584522782) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302214671) (lf 1022401787203895308) (lf 5302214671) (lf 5302214671)) (node (lf 17248886961) (lf 720654011879129102) (lf 17248886961) (lf 17248886961))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 10805780631) (lf 10805780631)) (node (lf 12819308723) (lf 9371972905825460846638) (lf 12819308723) (lf 12819308723)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 8560009908611962896406) (lf 2089207) (lf 2089207))) (node (node (lf 34636696870927) (lf 1135019265344110668) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 8412679170193105797178) (lf 4228243487) (lf 4228243487)) (node (lf 12913288357932333383710) (lf 140754334122032) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 17249018081) (lf 8560172043696106668064) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 936836689597956128) (lf 155655)) (node (lf 4228112407) (lf 117656670355534) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705567) (lf 8265123232001670463546) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321697) (lf 1022431476971077688) (lf 6510321697) (lf 6510321697))) (node (node (lf 1384601) (lf 3359035) (lf 8560172056890246201400) (lf 1384601)) (node (lf 8486285992611741450374) (lf 1144040757645852679) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1144037459110920270) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757233557544) (lf 6125039685380314759180) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 9298140884738121613342) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 1022418279878557708) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857454665904) (lf 1153011674090078222) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14563877013) (lf 1035923580733145134) (lf 14563877013) (lf 14563877013)) (node (lf 12416508055) (lf 7896044232040197341236) (lf 12416508055) (lf 12416508055)) (node (lf 103972048137830297584074776) (lf 1022413882771505178) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 1153018271696814102) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597575) (lf 3326221) (lf 855774095328395300) (lf 1597575)) (node (lf 855771900802154638) (lf 981902375571374166) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228259873) (lf 963882476215320652) (lf 4228259873) (lf 4228259873)) (node (lf 140752589553824) (lf 140754334220348) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 11476885643) (lf 3211591) (lf 7969930291925018607676) (lf 11476885643)) (node (lf 11879653541) (lf 9150368773764572102686) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 8486511197877514797142) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 7231952416195958210572) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842846736) (lf 9372080983420424912926) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107619411) (lf 720654013959503886) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1153025967741452302) (lf 2007251) (lf 2007251))) (node (node (lf 14698143899) (lf 981883683873701940) (lf 14698143899) (lf 14698143899)) (node (lf 3825639465) (lf 1035926877187457076) (lf 3825639465) (lf 3825639465)) (node (lf 136904298930377) (lf 1022421579755667488) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185273) (lf 7010483408616565243930) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1613957) (lf 3277079) (lf 1153030367398641702) (lf 1613957)) (node (lf 2617548835) (lf 1035947770123173978) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 124807858061382) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1679501) (lf 3293529) (lf 1153035866970128452) (lf 1679501)) (node (lf 11745452171) (lf 8264979101420431556638) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 9371972930014716657754) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056395) (lf 5903624714399380570126) (lf 2056395) (lf 2056395))) (node (node (lf 1482901) (lf 837756401169678366) (lf 1482901) (lf 1482901)) (node (lf 1466531) (lf 7896125293534955274286) (lf 1466531) (lf 1466531)) (node (lf 14564237461) (lf 1022401787740766228) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 6493992585651732906004) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894363) (lf 963872583899070522) (lf 12684894363) (lf 12684894363)) (node (lf 34638576050203) (lf 8486511179185817124916) (lf 34638576050203) (lf 34638576050203)) (node (lf 68725987057741) (lf 1022425978070679588) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056411) (lf 7010501426313609642016) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3309861) (lf 1153029268558086192) (lf 335897)) (node (lf 15369314469) (lf 1144037459110920197) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 981902372551442510) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 17181728860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 981871586225799198) (lf 1433647) (lf 1433647)) (node (lf 114362968260804) (lf 9372081019704308629600) (lf 114362968260804) (lf 114362968260804)) (node (lf 1958063) (lf 7010456380421731205134) (lf 1958063) (lf 1958063))) (node (node (lf 1677910037) (lf 1134993976442454046) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 9371909855430677545006) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1022405086409916438) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1153049057888632852) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454287) (lf 981896877879017548) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 9298077849736501100602) (lf 12685107381) (lf 12685107381)) (node (lf 8523571287) (lf 124805710577702) (lf 8523571287) (lf 8523571287)) (node (lf 1153061709118619886) (lf 7010609512704666730528) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 1044923081460252704) (lf 548875)) (node (lf 105014166282395) (lf 123154228576334) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 9298140900131284402234) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332555800657) (lf 140752723574840) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1138699) (lf 3506491) (lf 1044936275599786040) (lf 1138699)) (node (lf 3825541159) (lf 1144050653720461432) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1117019159478976590) (lf 5436416069) (lf 5436416069)) (node (lf 16712016103) (lf 7010483400919983849484) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027071633) (lf 3252619) (lf 14027071633) (lf 14027071633)) (node (lf 105015105872015) (lf 9150593953745941037086) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 1022425976460066828) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 1153012773601722382) (lf 958563) (lf 958563))) (node (node (lf 7969822190145161576596) (lf 1135002772535476270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12013854871) (lf 9371783757939645825076) (lf 12013854871) (lf 12013854871)) (node (lf 16711885015) (lf 1022424877887946778) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543862660726840) (lf 1153024868766679062) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335443) (lf 3260687) (lf 792724800056721446) (lf 1335443)) (node (lf 2214846481) (lf 1035945571099918422) (lf 2214846481) (lf 2214846481)) (node (lf 3825606689) (lf 1035940071326990412) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875))) (node (node (lf 1206973497100812292) (lf 3457357) (lf 1153040264479834172) (lf 1206973497100812292)) (node (lf 15637815465) (lf 7527082316872943042590) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 9150621006130030886998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 1153022669072302092) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 8264952088618760306734) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 1022418280012775438) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 936826793993306126) (lf 2023635) (lf 2023635))) (node (node (lf 14698111115) (lf 1026919677798285319) (lf 14698111115) (lf 14698111115)) (node (lf 8120639513) (lf 8043744285419708792884) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 1022435873407041568) (lf 6241869907) (lf 6241869907)) (node (lf 9445854497302812360888) (lf 7010555466210603302938) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 319495) (lf 3195163) (lf 828759094633889840) (lf 319495)) (node (lf 8338730055520019054755) (lf 1135026961925505114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 9371927886321861476428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099005867797004484) (lf 1022435876628267088) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81605370651179753903570950) (lf 3539291) (lf 1153040265150922822) (lf 81605370651179753903570950)) (node (lf 12685025451) (lf 9297996769550045495326) (lf 12685025451) (lf 12685025451)) (node (lf 51132727140421) (lf 9298276025712291807322) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 86870478929950) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 1022413882368851988) (lf 118761350267028) (lf 118761350267028)) (node (lf 16980582645) (lf 7231916391796985692180) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805747853) (lf 1026922978548154426) (lf 10805747853) (lf 10805747853)) (node (lf 94905178115550791936065562) (lf 8486529193584326639668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1567320846489067596) (lf 1044959919126413348) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 68726792364093) (lf 6936768493214165762080) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1106053) (lf 3227943) (lf 1153035865627951152) (lf 1106053)) (node (lf 56628003282983) (lf 1035953267547095140) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 1117010363385823310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 5534662810227242549260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473615) (lf 3457381) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 1116979577060179998) (lf 26941189316623) (lf 26941189316623)) (node (lf 114362968211596) (lf 9372081021903331885156) (lf 114362968211596) (lf 114362968211596)) (node (lf 17248936169) (lf 6125039686479826386958) (lf 17248936169) (lf 17248936169))) (node (node (lf 2214797333) (lf 1144001175226662919) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 9371927869829187059758) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 1153006177068728342) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121431) (lf 1026932874152804428) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091061) (lf 1008908577555464250) (lf 16980091061) (lf 16980091061)) (node (lf 8523571231) (lf 1022418282294476848) (lf 8523571231) (lf 8523571231)) (node (lf 141304359002361) (lf 8560136014899087638560) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 828752497564123172) (lf 77978150488493595035746308)) (node (lf 87421577519247) (lf 126452763508814) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 9150593969139103825978) (lf 17114325151) (lf 17114325151)) (node (lf 12986944727638820388896) (lf 1022425979681292348) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 2885902347) (lf 3408193) (lf 7674701321951836094524) (lf 2885902347)) (node (lf 7046766629) (lf 1144052852877934716) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1144050653250650190) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 8560009903114404757516) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 9150611968144450551838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 137998105280524) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 7231952417295469838350) (lf 974931) (lf 974931))) (node (node (lf 50031738707979) (lf 837768495663366196) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577257623) (lf 8265060178308352278580) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509721) (lf 124804905271322) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 1153025968278323222) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1089541) (lf 3195157) (lf 8560118003799113007142) (lf 1089541)) (node (lf 10805829785) (lf 1144031962022789206) (lf 10805829785) (lf 10805829785)) (node (lf 1441185969645944864) (lf 8043744298613848326220) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1859779) (lf 1022431477776384068) (lf 1859779) (lf 1859779))) (node (node (lf 9731940491) (lf 3211601) (lf 1153029269497610302) (lf 9731940491)) (node (lf 3959775267) (lf 8412526032412612132894) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 9372081014206750490710) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 855760901188861964) (lf 614443) (lf 614443))) (node (node (lf 1243022086067363844) (lf 3539327) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3959857203) (lf 7896044228741662457902) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1022425976594284558) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 140747018567694) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776331) (lf 1116991671687872519) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622837) (lf 9371909858729212428340) (lf 16711622837) (lf 16711622837)) (node (lf 137453652033738) (lf 140752723378208) (lf 137453652033738) (lf 137453652033738)) (node (lf 9445854496202495295672) (lf 1153024869035114522) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1368199) (lf 3211553) (lf 7674692308155511570480) (lf 1368199)) (node (lf 10773348921001831055364) (lf 1144034161180262490) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758931139) (lf 9298167931624653324364) (lf 13758931139) (lf 13758931139)) (node (lf 1099004218327990436) (lf 140754334384208) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 87420906365067) (lf 3277149) (lf 140751447752784) (lf 87420906365067)) (node (lf 11879620749) (lf 8043699237328807100446) (lf 11879620749) (lf 11879620749)) (node (lf 51132458639373) (lf 9150612004428334268512) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 6936651389728249266190) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671562903) (lf 981871589111578654) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 1008901980485697582) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154915709076) (lf 1022424877485293588) (lf 134154915709076) (lf 134154915709076)) (node (lf 16980549861) (lf 8560117993903508357140) (lf 16980549861) (lf 16980549861))) (node (node (lf 846764701211852940) (lf 1116994971095728186) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 9372062981116543303732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510305311) (lf 1022418281623388198) (lf 6510305311) (lf 6510305311)) (node (lf 14020088513050138345532) (lf 6936804522011184791584) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1646727) (lf 3457327) (lf 7010609525898806263864) (lf 1646727)) (node (lf 10847144907794660253702) (lf 1135032459349426276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023060679) (lf 1035947767908483150) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3211625) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 8265105202209998159902) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747535) (lf 1022395190134030348) (lf 7449747535) (lf 7449747535)) (node (lf 17248936113) (lf 7305631307199385174030) (lf 17248936113) (lf 17248936113))) (node (node (lf 5972959257) (lf 918829990421299246) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 9298167915131978907694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040055) (lf 7674566193072293806102) (lf 2040055) (lf 2040055))) (node (node (lf 4228128799) (lf 1117004866700378188) (lf 4228128799) (lf 4228128799)) (node (lf 4228341807) (lf 1144016568389845050) (lf 4228341807) (lf 4228341807)) (node (lf 8523472927) (lf 124806381666352) (lf 8523472927) (lf 8523472927)) (node (lf 17249067233) (lf 8560145022098342395936) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1153024869706203172) (lf 1597573)) (node (lf 7010483411371519295630) (lf 138547525812302) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228358193) (lf 9371972912422530613306) (lf 4228358193) (lf 4228358193)) (node (lf 141302345375905) (lf 138001326506044) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624254603) (lf 3227973) (lf 1153025970828460092) (lf 13624254603)) (node (lf 11342766245) (lf 783713201815928862) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 8486484176279750525014) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 6789194529629104635916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570256915) (lf 3375485) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 9298194927933650157598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 1022398488803180558) (lf 15101206729) (lf 15101206729)) (node (lf 111830139851395718072385586) (lf 7969840194643703595022) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501148682) (lf 98964972617780) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1107986675349635222) (lf 963869282075787316) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711950553) (lf 1022408385615937568) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283577) (lf 1153040261929697302) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 565253) (lf 3326229) (lf 1153024869840420902) (lf 565253)) (node (lf 15100813465) (lf 1008926169741606919) (lf 15100813465) (lf 15100813465)) (node (lf 5570617411) (lf 9150548943038434689100) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3178841) (lf 140750239793214) (lf 13758472331)) (node (lf 1532075) (lf 7527109338470707314718) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 9371954915616207143002) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1153029266142167052) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 783713205506916382) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 9150422825756193669166) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 1044959917650018318) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056518695862450) (lf 7010438369321756573716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868939) (lf 1144013270459334708) (lf 120409073868939) (lf 120409073868939)) (node (lf 1116994424494424216) (lf 9150566944242804670516) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1126020317460381850) (lf 1022418281489170468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007707) (lf 855768597770256410) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335879) (lf 3178789) (lf 855780692398161968) (lf 335879)) (node (lf 12148056227) (lf 1117015861816655968) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 9371972922318135263308) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 140751984681048) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6420178585566483398790) (lf 3277151) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96768433094796) (lf 9150503881753393463326) (lf 96768433094796) (lf 96768433094796)) (node (lf 114912724082885) (lf 9298194964217533874272) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 675618015605342222) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 1008893187010068510) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 1144009971320078382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1044959918052671508) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 855765299235373076) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364428988556) (lf 1144016568994218042) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094124085) (lf 8043699252721969889338) (lf 4094124085) (lf 4094124085)) (node (lf 8523620431) (lf 1022424878693253158) (lf 8523620431) (lf 8523620431)) (node (lf 140754468946108) (lf 7674674284960909033504) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1646725) (lf 3473717) (lf 7231979461982978293816) (lf 1646725)) (node (lf 15503532199) (lf 1135033558861054054) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1026943867054456910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 5903633720499123699724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3391851) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 8265123216608507674654) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302181903) (lf 1022405085738827788) (lf 5302181903) (lf 5302181903)) (node (lf 15638077617) (lf 8560009904213916385294) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416393367) (lf 981880385204600878) (lf 12416393367) (lf 12416393367)) (node (lf 12416606359) (lf 9372062977818008420398) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769431) (lf 140754333909014) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1153009475603660822) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595983) (lf 1144026463994478597) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 8486466146488078221370) (lf 8523341871) (lf 8523341871)) (node (lf 12913288354633530064926) (lf 1022420481854636088) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 1157564759124410592) (lf 891800693324169248) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 548871) (lf 3326211) (lf 1153035864554209312) (lf 548871)) (node (lf 4228112399) (lf 117656804573262) (lf 4228112399) (lf 4228112399)) (node (lf 12819325103) (lf 8412697184591615311930) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 1022435875017654328) (lf 6510288977) (lf 6510288977))) (node (node (lf 1646745) (lf 3391803) (lf 1153029269094957112) (lf 1646745)) (node (lf 1384489) (lf 1144040758250029158) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1117018059967332430) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 6493974566855176880140) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 3391859) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 9371927861033094037534) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 1022420478901846028) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753461969072) (lf 6936723447322287325198) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12416458905) (lf 1035923580867362862) (lf 12416458905) (lf 12416458905)) (node (lf 16577405079) (lf 8043618184630142189620) (lf 16577405079) (lf 16577405079)) (node (lf 12691900407449987383320) (lf 1022418280818081818) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164312) (lf 7674674279463350894614) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3162383) (lf 1153029267752779812) (lf 1204363)) (node (lf 855771350710796430) (lf 1008923973335646294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094107697) (lf 981896874993238092) (lf 4094107697) (lf 4094107697)) (node (lf 1153045214162190496) (lf 1022424880303865918) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 13624369291) (lf 3227975) (lf 8560226102284798001212) (lf 13624369291)) (node (lf 12416524453) (lf 9297942726354516951070) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 7305739392490930634764) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 6862999539014284247086) (lf 11879702673) (lf 11879702673)) (node (lf 5839151171) (lf 1022407284896333838) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 1153029266276384782) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 12550627475) (lf 12550627475)) (node (lf 3825639449) (lf 1116991671688085556) (lf 3825639449) (lf 3825639449)) (node (lf 136904298930329) (lf 1022424878290599968) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956054201) (lf 720660608948895770) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1105927) (lf 3293463) (lf 1153040263003439142) (lf 1105927)) (node (lf 11208532131) (lf 1117012563281772634) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3342681) (lf 140750642446404) (lf 1171471)) (node (lf 12550758563) (lf 8412553054010376405022) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140427) (lf 9150621008329054142554) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056363) (lf 6789068429939049660430) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 86866653331461) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 8043699246124900122670) (lf 1466515) (lf 1466515)) (node (lf 16443449493) (lf 1022405086275698708) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 6789140490831622602772) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094669) (lf 981886982408585274) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 9150593965840568942644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305453124927564) (lf 1022431475628900388) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2056379) (lf 1153011675298037792) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3326245) (lf 891809489417191472) (lf 598041)) (node (lf 15369412773) (lf 1144037459580928096) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 1008923970718318670) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 17181925468) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (node (lf 26941189349415) (lf 1008893184392675358) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 9298194966416557129828) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 693632414114856974) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 1134993976576671774) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 8265123225404600696878) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 5903651740395191353366) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121435) (lf 981896878013235276) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 6107619359) (lf 1044959919260631078) (lf 6107619359) (lf 6107619359)) (node (lf 9445881521099734106302) (lf 7674692299359418548256) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 140748226527264) (lf 286739)) (node (lf 88521357582479) (lf 123154362794062) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 9371927876426256826426) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555800609) (lf 140754334187576) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1006739467) (lf 3522875) (lf 140749837140024) (lf 1006739467)) (node (lf 7046766631) (lf 1144050653250650119) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1135033558256894030) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 7231844329804901122060) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027202705) (lf 3375481) (lf 14027202705) (lf 14027202705)) (node (lf 131403384938639) (lf 9298167906335885885470) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632502259728) (lf 1022431474018287628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958547) (lf 792711605917188110) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1135002772669693998) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 918833285265195060) (lf 12819161239) (lf 12819161239)) (node (lf 14564384921) (lf 1022425977399590938) (lf 14564384921) (lf 14564384921)) (node (lf 13872496542763149099064) (lf 7674701301061115166742) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3293455) (lf 8560081975002093977638) (lf 1597587)) (node (lf 6509830175) (lf 1117010364392734806) (lf 6509830175) (lf 6509830175)) (node (lf 11806195463340117327904) (lf 1117004865827618892) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 811075) (lf 140752723623998) (lf 811075) (lf 811075))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 1044938474623041596) (lf 9887797105876965343236)) (node (lf 15637881001) (lf 810734799580200990) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9371981935014948159574) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 7010609501709550452748) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 1450153) (lf 9371756733043346669614) (lf 1450153) (lf 1450153)) (node (lf 1728707) (lf 1022420479036063758) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 1153035863346249742) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 1035926879268028468) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 8265105214304626065460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241869851) (lf 124805307924512) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812229816) (lf 1153018271965249562) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 581639) (lf 3244315) (lf 8560118009296671146032) (lf 581639)) (node (lf 1351717) (lf 1144034160575987717) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8412724216084984234060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004452) (lf 124808529150032) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81605370723237347941498886) (lf 3178845) (lf 140750776664134) (lf 81605370723237347941498886)) (node (lf 11476967565) (lf 9371783745845017919518) (lf 11476967565) (lf 11476967565)) (node (lf 44535388872717) (lf 9372063002007264231514) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 5903633721598635327502) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777031044749778950) (lf 963857190602063902) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 31339638579237) (lf 9371864819434403758126) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154915823764) (lf 1022418280415428628) (lf 134154915823764) (lf 134154915823764)) (node (lf 16712114405) (lf 1153018271562596372) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894357) (lf 1026922978682372154) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9298185932829023305780) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305367) (lf 140752723410980) (lf 6510305367) (lf 6510305367)) (node (lf 14020088513050675347548) (lf 7674638256163890004000) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1187975) (lf 3309863) (lf 1153040263674527792) (lf 1187975)) (node (lf 10846892702916925472774) (lf 1035953267681312868) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217785703672605851654) (lf 1135024762163740750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 5903597691702104670220) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957263) (lf 3359079) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 1134993975838097438) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465227) (lf 9372063008604333998182) (lf 5436465227) (lf 5436465227)) (node (lf 16040927441) (lf 6789122473134578204686) (lf 16040927441) (lf 16040927441))) (node (node (lf 3825410069) (lf 1144001175831429150) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8412724199592309817390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068102) (lf 1022424877619511318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114800375) (lf 6789122477532624715798) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846487) (lf 1026932874287022156) (lf 2214846487) (lf 2214846487)) (node (lf 16980091061) (lf 1035930175722340410) (lf 16980091061) (lf 16980091061)) (node (lf 8523538511) (lf 1022420481317765168) (lf 8523538511) (lf 8523538511)) (node (lf 17249067261) (lf 1153024869437767712) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 8560118002699601379364) (lf 1138821)) (node (lf 105014032031895) (lf 126452897726542) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 9298167921729048674362) (lf 140200551768223) (lf 140200551768223)) (node (lf 141302345441489) (lf 1130512370738184252) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9597722763) (lf 3522881) (lf 7969849227131725791292) (lf 9597722763)) (node (lf 3825606697) (lf 6641611579735509680158) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1144052852273938510) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 7010501415318493364236) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 9298185920734395400222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206733) (lf 1044959917515800588) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 8560117990604973473806) (lf 974899) (lf 974899))) (node (node (lf 10404224882845061103626) (lf 837768495797583924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855785096216887446) (lf 8412634130898297126964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136903762043081) (lf 137999044804634) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 1153030366324899862) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 106501) (lf 3227925) (lf 1153022670817132582) (lf 106501)) (node (lf 10805829777) (lf 1144031962157006934) (lf 10805829777) (lf 10805829777)) (node (lf 1441184869865881632) (lf 8265105227498765598796) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859747) (lf 1022435875822960708) (lf 1859747) (lf 1859747))) (node (node (lf 9731940491) (lf 3244369) (lf 891817185998585918) (lf 9731940491)) (node (lf 3959775243) (lf 9150395795362336374814) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 8412724223781565628506) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1153025967607234572) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10268876947) (lf 98964972404743) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 8043618181331607306286) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1022431474152505358) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1153049057485979662) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820747) (lf 1135006071070359604) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622825) (lf 8265123228703135580212) (lf 16711622825) (lf 16711622825)) (node (lf 137453652033690) (lf 140754333990944) (lf 137453652033690) (lf 137453652033690)) (node (lf 2056315) (lf 7305766421785276301338) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3244321) (lf 846773493143404592) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 1026943869269082208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 9371954907919625748556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 124809066020952) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3342685) (lf 140751984623704) (lf 96216999387275)) (node (lf 12685025421) (lf 8265060166213724373022) (lf 12685025421) (lf 12685025421)) (node (lf 100344827939109294114947140) (lf 9298185957018279116896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 7010438366023221690382) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429659287) (lf 981871586225405959) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 1035923578652573742) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1022425976996937748) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 1153022669609173012) (lf 2072821) (lf 2072821))) (node (node (lf 87971266199692) (lf 1135009369605242938) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 9372080995515052818484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510272591) (lf 1022420480646676518) (lf 6510272591) (lf 6510272591)) (node (lf 114852565098911132447113276) (lf 7010591498306157215776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187973) (lf 3244337) (lf 7674692312553558081592) (lf 1187973)) (node (lf 96218610196643) (lf 1135032459483644004) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 1117012562409111630) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1152999579327774732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3228009) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 9150548917749667250206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465167) (lf 1022398488668962828) (lf 5436465167) (lf 5436465167)) (node (lf 16040730801) (lf 7674566188674247294990) (lf 16040730801) (lf 16040730801))) (node (node (lf 5973155865) (lf 95666437734446) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270018969750) (lf 124804636835862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975))) (node (node (lf 17044242358287) (lf 1117004866834595916) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8043744288718243676218) (lf 4228341791) (lf 4228341791)) (node (lf 12913153246644708950046) (lf 1044959919931719728) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 17249050873) (lf 1153025968949411872) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 7231979450987862016036) (lf 1138823)) (node (lf 720663361889681550) (lf 139646903238734) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228358177) (lf 9371981919621785370682) (lf 4228358177) (lf 4228358177)) (node (lf 140752589619408) (lf 1044959920737026108) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10403045515) (lf 3260741) (lf 1153029269363392572) (lf 10403045515)) (node (lf 11879653543) (lf 7895990176750040891422) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 9150566962934502342742) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 6936768482219049484300) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9371981904228622581790) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1022399588314824718) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 846754801445732366) (lf 2023669) (lf 2023669))) (node (node (lf 10671579283) (lf 98965106835508) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974287171734) (lf 981883680853704756) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272217) (lf 1022413883174158368) (lf 15101272217) (lf 15101272217)) (node (lf 136905641238713) (lf 140747555438614) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1155205) (lf 3162391) (lf 7231979452087373643814) (lf 1155205)) (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9298122895628379537484) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 140754334285892) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187981) (lf 3211609) (lf 1153049060707205182) (lf 1187981)) (node (lf 1400971) (lf 837756397344473118) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 8486529214475047567450) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1153035863212032012) (lf 1958059) (lf 1958059))) (node (node (lf 12147957909) (lf 783713205641134110) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 9297996778346138517550) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 140752723230734) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 7010456383720266088468) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 918836587491065914) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 9298140896832749518900) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1022420480512458788) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007675) (lf 8560145018799807512602) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204817) (lf 3195173) (lf 1153025970023153712) (lf 204817)) (node (lf 15369281699) (lf 1117015861950873696) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 9371981929517390020684) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 140752723837016) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103365905563788) (lf 9298077834343338311710) (lf 103365905563788) (lf 103365905563788)) (node (lf 114912724082829) (lf 9371981940512506298464) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 8559964868217642598414) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429708439) (lf 1026907585385365534) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025196665124454420) (lf 8043744282121173909550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 140752723279892) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007221) (lf 1153025968144105492) (lf 2007221) (lf 2007221))) (node (node (lf 103364831641740) (lf 112159246368844) (lf 103364831641740) (lf 103364831641740)) (node (lf 8389107771) (lf 8265060181606887161914) (lf 8389107771) (lf 8389107771)) (node (lf 6510207007) (lf 1022425978204897318) (lf 6510207007) (lf 6510207007)) (node (lf 139105000128700) (lf 828750298540867616) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1253521) (lf 3522869) (lf 855785090444673080) (lf 1253521)) (node (lf 11745419427) (lf 1135033558995271782) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789254) (lf 1035951066443415630) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738601) (lf 7010438364923710062604) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715087) (lf 3457387) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 8412697169198452523038) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028197523471) (lf 1022407284762116108) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248690353) (lf 1153009475066789902) (lf 17248690353) (lf 17248690353))) (node (node (lf 14563877015) (lf 1008901982968873006) (lf 14563877015) (lf 14563877015)) (node (lf 12819308711) (lf 9372080992216517935150) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882073) (lf 1022405086678351898) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 7674584207470803320854) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 1144026464464650316) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 9150548933142830039098) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1022421581366280248) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8560181050895361425440) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p38873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc90d8c89031236da644d21b0e421ca442f87ad0d3e1a843d791ff191236dc90192051ccd480e35d87071caa480c085808b226a01447258d4109e6284a90dc7210e52217c3d691ff0d76383c90d921d0e0e480c90f9220a44711ac50952218e521c843d787ad0d421a7c2ce8a5923f5487e3058e54a43b1bf42168dfaa40b1f142ce921d0b82481490a521d948232dc28d85c51889486e390872910be48662d187ae9483290c520808aa42f17942f48c68a42b295c52c808aa41f44cc40952058f8a1f0c28f8c7d19b217a465b485f90be1ea434f82af23fe481490752138e661c842a74817902e04c44808838a423161c8aac06b22aa230a907c6bb0e0e1ccc36387210a96153c1b48183008a074c16e82690062008c231851b0115481642f87a90e661c848b191ff10be1bf472a831f0d1a0e8c1ed86c51a3613a4902520d80d61444903d2071029482e24981750c26161c28892099182481e48688b6a40b48142698e66a40b1f0c3e38c5917c231741fc91f9233d480e72a86c5008a00fc2738e3f1a36133c4f6485fa3fe1f0c39486bb0e421e0c38187010f560aac08784a703164804735832905ae0b4c68d8dd1006e0a54901868511ea246c42f8255048a37ac1bf913b1c620ff44c15203891612447258e3f00ae01140454861921a2182900ca7914f6022a8ffc7310d761c8434b870305a6193a8fec103011547ee198808a99131f0c67687c5198617a464451f9a1de10c28fbc18b011547d62f48c6ea3e70ca48f8c6e5063143a63e090e8a3df14cc22284788aab0e841cc812302fa05822a6c54d0e4a15528ecc7c50b7216dc35e91d8a3db474c2dd86cb0a7614e415f91eb857600ca8f4c445087e152a1eac3e907a9479e0e28ff2a3cb0d2c1a4918ca3c71f0c3bb86e70fcd45963e0916491cb042c12048b191ca22c28f0c18b0556477e087808aa3bb226444748f3920623ca8b6c6b722da222a495c92b110a1f8e3dd87e30e2e0f1a8edd1251239476639687eaa25f1efc1fb819321e20f2435a912ea1e30fdc878465f8c5a197a8ebc283062d475608080dea3a71b0439b85baa3a311ac32d51cf85560ef28e4c4a50115439625c90e4a1cf1f1c8e483d721ce0d241a5918ea39b214c425c9191095472e8aa806aa3931f1c36482c70592438a441c8df110546b62c491aca38f23fc35b51c58dc61f928e1c6e50629470629685b4a22f06bc88b51bf8ef21f928ddc7c7237616da8dec7c7035e16e42db86c923771cec1ec48099012247a88bc7c7222d45f61a1917ca1f31f1c87c51b98a2e13a2407c80f123a1f428dbc46109c946d60d191a8a3671c9c39d854ea3630af41f491af818a0b7a464c92d1191238e48f89211129202e40588e2a35b14ac2b951ab8346462e20487c7231545ae3e3834322d546a63e3834308120f4a8d3c7c707a946962978531006515de3c0815f074115c62bb872d0ae1468e3dd87cf234345e48cfc7bb0ed21b543f1519d8bea2e9a8cdc5890c4146663f787e6a32f104c3f351958c6618dc14248fb901e23ec35b51938d6e247449688fa9197202c46551918b3e022a8c7c4bf231d06ee05381bb231f12f4019518d897612dc0195175a2ea24c28c5c34307b1462631a8637006516f629985bca30f2494456c903115946162958574a3071eec3f1515f86861f1c20482c322bd45fe204917ea3030fa416d517f857a0d0c3e3915ea2fb1e040af839aa2f7031416e5179a2b624aa8bbc73b0af145d648a88f0a2e70acc17b517187d20f4232fc46b0cbd45be2f48ba6a2db240c47f516b88120f428b4c0c505c1459e299878102be15e28b2c7570fb1458e0e9854ea2c3062c1de515f83460f628aec8c922b724b448e5159920621d28abc0e501c6009c03f8160910301ac44091559202205a331c43f08f50c0e02a866306060a121bcc043053a091c134436f86de1c9c1bc5153906a454648d8854833b14cc2db419b833a00240cd514f867a0f428a6c78102c1452e19d839aa1c31dfc87051498e5e1cec2b751478082060c04551458c66199c36551438ebe0dca8a0c05722813fee14f829d05b53fe67fc8fff090a3fea7fcc48b09223fe28a0c44308f1437e86f847f227f126424d84e4a27b1f1c15e86caa2770154150808aa2730ae489bc4b90d9544d602b849f011544ce48d885ea263061c12048a39232228a289c513011544be38d85b08eab1f043aa87daa25b12a4045512b923a203c4428905078e1acc38e51298d4e1ab40dbc71d078e242448a8888836706cc0db8032a24f14cc3e285bd097a11ea892c92d1109448e10a83a089b3141c25884d8a243057c2b9511f8eae1f7e3e083f10fbd4476318864ca237210c486882aa2331e0439e51178a5a16da88ac7c5097216ea889c14503b120364068896a223128c3d5510f8f821f7a886c7d50d5a0f1a885c2630115442613391078c62118432a51058f8e0af41eb51038f8e0d0c1e850fb87921c4487d5101925e43fe4908886a1fb0cd41e350fb87961ab43e843d5857a0f5287cc2bd07d20d0c1eb48fd8d6e24bc49088fca1ef1d0436887d0a1eb15f43b390f38e8a0ea43c550f18f7a064c1e550ef912643b6496892aa1d705141b950e98eae1f7a873c5bb0e760f5a872c52d0b75438e2dd85390a7600ca870c6330dd20a0c33950df8886120286ec77b0fd5) (ReplayFast.packedGroup 6 0x18f47ec49f1877627c4549876f2389468e1f983a30816104c1da89d7131a26dc3df82b3066a0f7421783c71cc3449444949f193e2286a72ac041008a154a68dc52d0aa527c62ee85ef14c228c43b985930f55217e318885e93d30d0c1cc49e594c2177450d485f8e9e1a5c32645a387d20b821ddc6c710be168c021803f0776395401f80450d8a139c68d89f88777168c020803f008a217c34683bb0e661b1439086cd0e8e39842738e0f007e01143e189e51a3627fa4f2c03f008a1f143e38d1b13e226fc4f289e907f217048d14e618b4600fc021885f0d8e395637e82dc9c9716342b74e3f920623b2707c59d0aa1346e72a8e3f099e346a413c0491232209c0664dd18daa196a40ac90d102a01aa42dc8bb0466224442d4db78a1e2306903806a8b474924390872923fe217c35086bb0b461c1c91b92470d1a39546db88c10f523984045859902fe06146b092511c96121c01c8d7d0096383c0b98e5501f21aec3838329243e090c9278dd105260d5c907c06b241e094a927ce0f05a6493a92bc7470d9a18ac1ba8373049e0f6c32287d124ab23ac48a8922a4a311f40188329243f1cd439482850739398670781731caa03e40838101065a346c6a0808f0092398406688271232214c90f8232a49f10a47124e618f861f1c0f081f1083238c2460ce550e421ca49238db701f21e0c730849302ea184c28788b7121a23042c352498e421ca48ff885f0d421aec2d18707246e491c34687831caa36dc07c924f0f5e39840ba861324a211fc92481012495494672a8e6109261ccc39485570b0a230448688b70a22494492485750202494e0be808aa4a3198c71f84cd1ccd493e72a924f0b32022c08084f71a81493e72a847f09e2392a926c2ff0509492e1dc808aa48f306c4e787aea47322f441fc919107d169e2d3808a939f061c4e7523780a2015c91b87a92472492492349079242241c38e52499caa392c2798d40a48f1ccc02980570e5215d45038e610aba392a91cc0531af937ae279855d140d168e42f86a123fe1bf491c85a31bd6491a4e9c9d307c226c2923c7290e421ebc39991470a9d205e40b806aa40b08cc90288429bd739846fd87330e521b1c35d805300a2015402b8d7d1a8237ac18b8e4b0aea0bb42ae897a906b22fc3dbc91b1069168e8ff83bb10be168c91c86fd0cea04343db52458b86315a921c33506b91ede6fd87b71b6d490603580ad2477322440947b78e8e1b3431587b70e661c842a5844b0c8623ac48a892308561f4291cc6fd0f5248ec0868e0f247237ea91dc7a90dfa1a8491d523f8ac213f4503523d8b8617044f5523b9c1e37ec91b808b031248e62168db6a46f015402987290e6a0e7291ac115029548be3e1922f246748cc2e785d10ba631c2919d233190a178c65352338bca17a4633522f8f8a1f0c9178cbd246331cc2f78c98a45f1f143e18e6b22a3328c2eb8c7a9cd717642ee8c648b47168c39487210f5e1634735481fa2a2207a916c5a7244f147c04545a38d76168c383885f0d4247fc363922707e648b41dc808b02060c643e187c71c42308c1fe8b3e9c430fe4710522d87e61cd4394922b80a601541d0522790be1ea435d85a30e0e1a3435083bb0c7247fc36383b92456042416f922705b948ae3d487c50f861ccc394808b226a014c5268a950aea179451952298e96242648a89090e39489e399872906ce09a401880231c6211ec1c085751cd5489648688c0a443214c90ec919104d486e4609205921a215a735c7c50f86265c6688c970bc632d22d1c85f077647fc39487210b461ebc1dc8e6aa3eb17642f78627190539ae35087290e421ebc73587c50e6647d4196808b226a014c2ba8996a3eb1a8434687290e421ebc73583b50cea18ac3db87330e521f1c198808b226a014c4ec8a7f131e26e42ba86d50ed20ff415983dd066a28cc50e83c723a223cc4454e6b8f862a541dc91fa9c430fd45bf45a38b3a168a70bc8b51913246c40f4997932e17948fa4997994217bc63c45a390be1a848ff89970b46298c8fd499790be1ea437e86a123fe1cd439489971836487c6db4c1b8312273e085808a932f014c02a839c90bf0eec8ff87310e521aec39087030e021eb464482ab021e265c4e7808b2276015c336885f14fd265e4cb89cf808601147358dd10c7a38fa4cbc10f0e421ca43d682ab063e3224045913b0d761cc4394866d00ae1d1c36687210f5a0e8c3e187b70f8e217c4e98a8707be0fe421888e30fa1217e7358deb0cb2392a1ddd1ff0e621ca435d872110be0eec4e786970e061c0432687ad0c9e0aac0878045011644ec60d87c71c4a0f8c1ef8267132d306e35d87310e5219b402b87c714fe276460d8dd987ba099c4dc4c1b9c42376432c8e16939f47fc35d8c1b139e0aac3508702a3ff1ca435d87210d3e1c0453bc4a70f55273e1dd885f0d8e1aec8ff8707139e29d453b808b02120b7a4e7c7c71c4a37ec1ef842b139e27346db9203821a022a8ffc3bb10be1f1c8ff8e2507be273c4e691faa3ff0eec53a8a7723f5306e1dd885f0e521c843d686a10d3e38947078429084e36dc6fd86fd24052f3e05f82de8777217c39487c70e42322471283bb0f5e383c0c484291b6d0eee34b83bb23fe306c1ee8bcea3ff0eec34b8b8b87c60f7c5c54c898e521c843d5818b0f59217e394872110be)) (q (ReplayFast.packedGroup 6 0x1b3402083e30e921ee435b8f64912f0acc19a880f878e1bc640788848ddf48dc18f83f30d9a010402283e30e921ee47b086b78fa20d5c320c929101a10c231fc9db150626441598335078e47fc445826b1206287c43a86df05ed168e3dc91a10fa1132e01f8045098a12bc36586f7143e139c25889fe898b276c4c882b3066a0f1c36c916c80330d4400c872b13e21a3453e804510be29d41dd898d249e06dc4db898d0db21b043618675007e010c02282dd05c21bf41ed84e713f23a0c367874b0c561efc1598335078e2214445892d1206239c47f86430d6e132c2628d0e80330d4400c442f866a0d6a00cc019008a217c53a89f10cea263431583bb24d606dc4db874b007e010c29189d70f7e0acc19a83dd078e221449688e70c8a1b3c4fc842f05ba1b24275442f808a27c401f86fd09d900660db804510be29d44db83bb131a49ac4f8868d14fa1b643158041007e010c29189d70f7e0acc19a83dd078e222c48188ff00320b7436484eb13f21b3c35b84b314921d4468d40198776263493589d70f7e0acc4db83dd066a0f1c445890311fe22144968893008a217c53a874b13e21a3453e86d900f601b400d8285003208a433a862b007e0c7c37886fd085e0e8c3a88f5b0c7e1bba291c03f0086168a27dc33d07ce0dda00cc01906a300fc02182f986520ae416e4019803209b64db81b78ea6499a00cc04510be29d44c683510e960eec935804300321d440db9013085a3f1a0dbc03f00860b741719269057a0f6c44289d7125a0cd443c835a8033011442f8a750e960eec4c6926b06a201ec03689f10d1a006c1428a7d007e0c7c37e875100324964938852280331dd43a5898d0db218ac49d8041007e00d402182f900321ea427d8641036e40447a48fc51d2e408c810826d02da03c424784cf24bd190603b801700da010c4b280dd1d1a3baa27dc98d00ee005c0368043008a407c78181b701b90d461a8804510be29d481f86410c7e00fc021875109f6148c90348738d7e1c1a291c75109f6499c4db83bb131a49ac4f8868d14fa1b6403d806d00360a14022885f14ea18ac01f86f10a460064199834313ae1efc15983dd078e222c48188ff0ddf1adc25784e70d9627e416684cb098a3ac2291c77514fa010402287a90dde148c39d85508a471f9c549898d0a4601ec036801b050a15dc8fa8a308ddf499c4db8775131a18ac37744fb8776263493589f10d1a29f436c804510be29d4315803f00861bf493482dd11160ac415e890313ae23fc3df86b709f6286a377c1b70a4725940648a1a86a300fc02186ef240e1bbc022885f14ea40fc3a89267136e19041dd898d24d627c43468a7d0db201ec036801b050a18ac18f86f105f200644398ff70eea263436c9267136e0be439e852300ee010400b806d036e468c06e8a931d8a34943b4925b06a2225c38e88991215006693389b70eea1ebc00c839885f30ccc1a189d70f7e0acc1ee83c705f245644454873a4ce26dc3ba898d14fa19d431587a91d1a25940db87e7152623c439d837d068615cc4eb8a31056621ca478c7e7152601ec036801b050a263453e857714624974439c7690db20be4439891511e2474450d41b786f606dc291873c9d1b08bc3148a608ddf011442f8a75207e1d4493389b704a21dd4320863f0776263493589f10d1a29f436c862b00ee010401f801700da010c37786fd24d20b74171888b111e0ac415e89031132275c43a88ff126a1efc17c86b7064641f474680e11dde0d5c7624e8da4ce26dc4eb83350eea2634935868d14fa24ec01f803507461ea492392511d1a3fc42658171091e497a928c98d06f61cf429181b7238a106283ec077007e005c036919f15261f9c20a896501ba08bc73b8a610996494281fc3bb131a49ac03d806d13e21a3400d828514fa011442f8a7524ca49bc81f898d24ce41f43a589b6a0fb19d49368f5ba4ce26dc3ba8041008a1ebc9398f5b06ae41f2939c9b70c5600fc022801906660d0c4eb87bf05660f741e38885125a239c32192718d9e13b44fc401980f20064036873d073a148c2b281b702c149b602080450f52153282dc493247506de20481b70566275a0dbc409082a275c54987bf07ba0cd43b481b6a07f49bc022885f14ea499c4db874b008a263403d806d13e21a3400d8285077649ac37e926d20b60bb481f526f80f601b44f8868d00360a144c6871f0e4e1e7c1cc839d143603244b2815f082a28c42f78a92a4db0eec93589f10cea011442f8a750c5600fc02186fd05ba0b8c15882bd07b6275c3df8335078e221449688e70c861b3c4fc8517143627940648a93082a2592933c0410086499a903d2070e0d499e19d9266a4d70ff4927876f152549a6020803f00860b7417182b1057a0f6c4eb87bf078e0ccc19a89b724cf0ed41ba5265808a01dc00b806d01c23c9a931c2891bcd48ee91d806a93e31d444f8526185fa0c141ec525f80d648ec059525d807e010c15882b31d060b8292dc35706b210ba92cc043008a409a928c51713f13a0e1f489d68b470af42d14e719d0600fc0218e7101e23baa741c03f00863a0a927c3f307fa2a4c924c6e30fcd491e1ed83e906ba275c43c87bf056624b444283c6a46f00fc021921f8e06481e35f82dc9d0703ac0748e82a3ff1b843365091a122406431e90869f87010c0228fc31fc2) (q (ReplayFast.packedGroup 6 0x22a648088b8914f24044544801921a200244ec90d113921b6486886c908724344214837921a20da44cc90d114d21fe44c887e91d7240c8e348e1922a244a43dc91510f5237e48a88ea9123224447048d79122235a450c8911141231e44888c69177224445d48ab912222aa46cc8df11f121be46f886e90cb237c43247ff92361ffa468c91b11a1226e48d889a909b246c42648699232236240dc91910d11c76485871c9033241438e406b903601aa409c81900d52046409806a900f20440354015900e0052401c8030029201640280149003200400a47ff8ffe005285ac24f0c8d0f1e3df83c687931efc1e443cd8f7e0f323e7c7b90f9d1f5e3dc87d68fab1ee43ea50a18f7243da2d8c7bd0b61191631586448c8f18ac3234e2f80ae38ba713c0511c4d22163e18884a0fb01448ea47c18c6647fa1ddc7c1077540fe02b91ee87ab1f1c1ea5027857247ca811c7c3238940863e191bea03f014c8a64303853e0c0a331c0570cc516f63e285bc833b1f140ce50118f8e453a142c055050911f602b847c8903015c240447b80ae11ea23cc05708f111fe02b847e8fd31f0c3f447e78f861f9a3f2c7c30fc91fae3e187ea9fe31f0c86e45b98f8a16e22dbc7c50b6d0f663e383d88b6b1f142da45bb8f8a16ea7e3c7c52381093631b824c889318d422440e180a20382072c05101c919ce319867282c3014c0b040e380a2038a06ec05101b9037e02880de8c9f18c432746538c62194a338c6330ce119be319866e8cdb18cc336466b8c6619aa134c04304d1118e022846287a31f1c1e843d38f8e0f4a1ebc7c707ad194631886508cab18c432a47dd8f821f723edc7c10fb51f663e087d89d0701447414a758f7229d27e2c7c521c9247e021891e9ecb1f148e94f6180aa46527adc4871b6d3d2e06e80a11e93028c3654f0388fa18d4222873c9dd71cf40968eb08a6f14d429b80329d631b0c36080a923113a667f7907b085a416274bd0a10cb240e2746c6d50cb93a0e0818e269c5f110c23d4e278146037a707c2c3080e0c62692c05100aa0c5a35bc63305061ada68dc74f0d2e1eaa5c5c343081215da53ac7bd0f763342524c0570ae1286e31b86c304d20b724ffc751243124ee1dc893a8c9b1d3c888864c8f6b26143da49f98ee615cc39287ae93e31dcc3a8858d0f5d274615e83e903860b7a4c2c5dd0ba631e23dacc830bd232ea3d9c7b30e3e1ed22d3c5a50b4d25fe0bf817d0f5d24f63a8852d0e7924ee1db808a92571dd435083b70f59247e039802304d123fe7d38f7903ee3bea47bc7510b421eaa378c7b90de122be3dc88ae91e31c942b287ae91db1d1c36687d18f721f42473c6330d6d221e15e82dc910b1dbc924401986a20062377d01d1eb20d5c83d44c5807e0114166c51709d9006600c804510be0eec16688ed098a1cac0db88e71109131600c874911da0b3439587370c661c8c022885f00f201dc1dd83e3098a260c4c286cd0dde26449248415127a221c120897f045e36d2443c041008a383a262c01907c623b4166872b0c66011442f80430776221c92488f11506276c1fa8dc11c4e29e431e84c491e30ff47174887859a1b0c021803f11da00641f182dd063e1d243dc804510be01041f98d5f1b9e0d5c21888951242247c44387d1101e1b344e648ed859a0fa4361888f807e010c17042cd8032011442f83bb059a223c29181b711cf132c3dc89ab12e2265436687470dba0f7c478488f8eea06dc442d1c5137521d687784328fa71ee43e9480f856643f235bc68d0ee247fa166c34d00321ee4022885f0eea0b3440785230d6e260c4e68b8b099621d235bc22900321b343a487b9007e010c1f184cb0dde1f4448e891f125a24844428895086a0c7c16e86b7056243f44e8480f87761dd48e2804510be29e41dd8775238a00641f185230d9a1d243dc899113b60acc19a83f5101d0b363ba80190f72011442f83bb059a260c1f191c514f20ff443a8523139921d636e804510be0acc19a83c71116223c481889910ea24d48cf8a6d0d1a47fc35b82f784d60c7c17b46b78d1a18fe3708702874b102c92442cd80321e0c16685230c7e132c366862b0e921ee4020803f006a010c02283e30dde3f1c8138f4b1d321f440b680f1124a247c481892111da22543228675092248dc18f8431074a1a0c47b88f9121a237c4108819015a000c035463f8776006416685230eea1adc924899113b60f8c1fa863e8d6f0fcc1dd8019059a148c3ba83e3238a18fe366862b0e921ee44c889db05660cd41e38885125a239c43c864506b619d41d184c98ea21eb2166c019077613243ba92490d9a1d243dc83e3059a1adc31f868d150626144e883fd0dba23c615988af8fa2456c495463f87c61ee4022863f099622ba31fd237063e49244c889db07ea18fa457d0bf0c7a42d244bc903115d0b361f1877524921b343a486b70dde26444ed82cd07ea48dc33a84c48ddf168c265c3fd07f225ca166c3e30d9a18ac3dc80451322276c1fa84cb098a0b3431e90928d6f0d0c15e91708993006436687490f720fcc35b868d099226141f18523112e2742264c6b70cea0fcc00c86cd0eea1d241dd83e30b46148c8e284c58d9a18ac3a487b9007e01144ed84c513220acc19a83c7095e221449688e7123a190c3eb84c909d627fa35bc0190dde18f491b831f07e6) (ReplayFast.packedGroup 6 0x4d441c882323964e1600180aea70720fc40d814904de078417280dc8cc3198423d538181e200dc0258115102d4dfe36484e8a6fb22ac424537b887611329bcc6e70fd54dde1f583bca6eb11349b9c8a110494dc604285a8a6db4db42eb8a9ea6df1dec20a87e8a1b301fc2d45047a08e43629b6cb510bb62a729b5c82926d3322405653678a5a4d960d285b6a6c7127c23f53618e3e1cb42a7535f8d7a13a29aec8a110794d6e0c485a8a6b305c499553578ef61fa29aad12526a7224c219535183a20b729a7c38120a14d36305906ca2ef122c40a45778f02057c8bb8576a6971dfc37482830cd91d663ac910e873f137c3654397873e1cbc1cb53498f0a0eba9a3c24500be0184437888310ca09cc1d7867704ad4d1629e85430e7904a6094873ca68700bc23c5341822a04c299fc2bf00651e563ca86a30efa16a428b851f08c600948e4533d906e21da99dc24904d119263248268a67300240565337a646094a99ac38706fa1cf2999c38d0e794cc641080aca65f4af4098532d848a0952995c1170261237641688dca653242c42093278f6e04c2992c009015d217640d885ca647219441d5317811e4c5a990cc8910514c7e09992c302954c761a08032a637023c06752eba5d620aa98bc0cd262e20a298cc11b0332052c421884ea62f32240575315812202b4989c19910962072988c09701fa037a3f1d0ed224a1f8a987c7390e560e72986c7bf0e2623ac44589330fc51c4e38987192617460c984d101078d4c1e15e910507d20cf41a4930585be0b84981c2a504d14c060859130a5ff07ac0b392ed02364bf641588430295472602291c8a5f714cc2b952f991c21e2297bc6a523054bd692a8642a5e70e0c1bf87c0a5e3046c0a452ef83060da41de52ed81260332975c84302914ba615c8316a5cf1dfc33952e58dba0acc45752e389263942460c28911814b867218de30cb2396a96fc86510254b7640988d90d094b6e29b8572920b1da48cf917512094b66397873b0ae54b5e0968032a1ef126487b52d58ed2467c8e392d391c224c2968c24504a54b3e6ae83591b994b363a48bb8a597011401f84e6a5931f1c1a19118a5730d0c95c52c781fe038a962c13325871edc42052c1852a472a95fc7410fa54af64118838a5770cd41ee83c8a573101c16183d8a56f48e42c152a18eea4a8295ac28307414ace70b80aea5631b443ea52af82460582956c343255546561da9194a5570af41f483d0a5530f7c6ec52a786861cf2950c75325414a963af873ca5470f84407519586764652489c77b0dd6244a950c3b50f5d4a7e15c82dea53b0ae418c529b81e202ca94cc26706ed40461f39010a51f0f9c9475297828a450a8ccc75d23314a563be873ca527025c019529184ce193a947c33d07a54a363af81450aa144263ad9108a5171d243e9481990322472944c74122514a1e36482dea50b020c12052838ebe05142a752818a9e15343ad8462a4ff1514310527d8a56153a93dc4550a9549e619e8372a20b0fa4882527784ce195293ac1af21cd49ce25c9256a4e32384444526f8aa6062425185a8a4db0cf439e48c19182143226dc0ab09b549ae36687470f9d49a605080e4a4cf0af48085265858e498616491a4a4bf05142a6525d84ba0b6a92dc4b91f8d49663bb86e70fc9495e06284e8a4a307042a7524f913222da926c57b0f0d4926296854aa2f345e43e8524782060c6291ac33507c24862916c43f08f148663e8920ba3b60f22903c23f0c5147fe295854aa3eb0b1406b8318a3e7118c2a551ef8246407a8f6c44d114201aa45cc8b9121d400680590010aba3df2326c69d0c99117622e911ca3ab027c06e51d38ea216843d751d1901224428e3c7430cee1e228e2c7510f554706409886f04dd46fe16183d0a3470cd41e451a1813e03928ccc26706e1465e29684610a9546563a98372a2e31d6c88e516d88c214ac2c4875b0a95456e04f907ca2af027c06f514f8ede1f928a6c4b90b6944a62e291278da21f3a890c10301c5444677f81ed1dc144363ad8461223943f629985b4a1f704040715047a08e196486650f7887e11f2877c6770f0d3d6e0278f5aa1cb00dc92f50e38f72495a86fc7c523d943763dc910c9e9701447a54a1b8c62286a85fc51d2459155691585549d1b1f1487146a98d5244a26ecc7b921f51936318864c9ba303e490549cf8eda474249ec3df1bb124b602b90de9243015c893491b8c5a3a3248cc781224123c639688f0922b1f1449e43a58f860e92489c7c3232d24363e39260901f1efc407490b809648d2482c62d1ba1240e02a924c92030aac4e748f980a6455a477c7c323310f2e3df83ca8c8718ac321465b8c5a196a12ac03b04a9095e01d825684a700ec129444f807a113a226c03d0899114601e8450816300dc05840ad806e02b2057c037015d02ce01b80b2829b012c0a6414b8096052a0a8c04b02a1053e025814e8293012c0a44133807204ca065c0490195033e02480ce819b012406640d38092034a068c04901a109c6026827084e70134139426f809a09ba09ac0390269114e01e845284eb013413a4131807204c2237c04f08dd11c6027847088db013c2364473809e11ca32ec62d0cb923a649088e8903324b440c48b9925a23ba401c9011005227e480889e90c7240443148239202208a416c9011059)))) (q (q (ReplayFast.packedGroup 6 0x52aa43c11706ae04ca90dc23324361602a42c24510ca094aa41c04d09161964a40c81310de09caa3fc03b02d6012c24b92c0a8fb059c08d81e3240a0522a3dc117106b05c409888350b014a160c4928526b551e6144824504ad51de15782a70c9d51d6295858d0ea21542a39c165022a07e49944001914e472c000846ca8e3040c253856701c24d2c23f546f89d61482a36c0a105fa0382a35c23322a604c2916c499245944b6087912ca8d3024c06554679bfe108c70854659ff6240c1cd4defa8ca37bc2168dfca8cb10a42158dec9bff10a420f8dfea8c7027c8c454598d865162a30c3b52521517e0298055261d512ea258e1ea8bb51046de8dfd06b2353aa2dc0eb1a6d5166170930305bd1f7e39187dea8af133c07a80b2a8ab19645d2545386aa05bc099545182ca513e08a8148a89b0564758544b8852382aa1ec4291a9d50eea1d8e3b091a3942931d43d24c63732a24c35925a1511e07e809701b951160789443812202b2981c6310c6e4c0aa20d4411aa20d4c6a4544186aa0d5c6df543f9c32184c70d543d852a0a3c6dc4dc3807a00ec6e1543b892a124471a520f848a483aa1cc0f101f2343aa1bc36b252150d60248d28a867025c0705431a86237dc1458de6a8630a641478dd2a85f21140a5542381e20244a115369a6d22152a16c08100fe0ef2a15c2ed1a7950a604380890779509e0a592390b01509607491caa84702b440fc81f046550863188633055e1a8c04383bca52318c431b9290a83f449443c541d9b0e36041ab8d44a83718f46d3541982ce052aa0bc04f009635c2a0ac17d28271cac39b86330c6a11ec2ba4e5f9cbe1e147064b9787522e5aa08d4110c26184472b54119c9e183c726540f8c6218dc1548268a81b0cc4383540b80ee0204084810f14355026a048d9c91b3236440954098cb236a2a03c1090e0d501619782af0e0526b602089ac914337346ae83571c15114e03588a108a5500e107839aa803382c2168df6a7fb36f431e8e00a7f736bc704842d1be94d260c5808b05564d229cfc37906294d2615382dca66704242904a778e561c8c2548a76a56f17bc5734c678bea319a948c2a704d148c60b6828f2701478e3a5863d06b5474e3f09233246145566d08d9b06ae351a539cdb51c1a10b46fc49b586521c0a4d6c121013246224c5c7ef2045220e0d681a9006519a63ae92908ccf17942e98bf8872b2fdc2ec8c04871b0ef43c192b70299016e025805b1dc101768aa858080b7013c0268f2b1e1a017433286670cd2220c02d87ab273e1eb202dcd3f1a820134786804f1e56017433488830cca016c1ca8f31071a4d1488e4395809a3c341c28f1900ba0e3c79291e31315016e02d804d1e1a0e1478c8d3f1a82013c795805d0cd2220c3328f3706f23c141ca8f3114e61e144da83571d9615049994395809a3c3402d83791e0a34fc6a0804f1e56017433488830cca3cdc1c6873d268a14fc1ca4883809e3cac0268f0d00ba199479b866900b6350469f87270eb60e141bc8f191e0a220c79893450a8e0e5679393fd1d95017602d804d1e1a013c79580531a8234fc1ca838d070a3c6402e856727f627c4798875b06f24d2478288831e6d017678c804d1e1a013c79590f71e4e474c3a8875b06f23c149a48f37110618f479889ad0a8e01729a4c2a32691474e0278f2b21ee3c640268f0d1a823c0c24e849f23a63cc4539911d06f129ce79b8f271e0a194c5395349893e1a8a441c75b0ea229cc3c28f27136a152402ec3571d95016e0268f0d009e3cac6a08d3f0ebe016c1c693fa80b7016c3af804d1e1a013c7958d411a7e0e541c6873d0a5e11e202dc145009e3cac24f8f37093a3cc41a6804d1e1a001402d805d1d9604cc41d8883070a4d2478c4a738f0a18f453953ff913e230a9fec3570c7a26b24c5c04d1e1a013c795866505063cdc3c28a8f07fa262a9fdc56b0ada1cf29fccf11085a3c621a4c8550f6e04ca163c349058e0f429fbc655055244729fac4570ca91e4e3c9879d0e794fce08284e8a7e34fc42fa85dd15454fc654e85e116a9089e0298051044d4fbe2058ff0a7db1b843468700a7d720b442852a58a564a929f4c77507354f9e28b8700939f18b44e753e582f605829f1d15d0b614f863e793dfa3a21e1a9eec65b0f0e11942bd856ea7b714cc2b753d98eea4a9a9ebc44b0c854a9e3e392a6a63b0aec15f931ca20f1d6c88353d58fde1f6a45cc8b90cb54f4e8c186b1078d10be1d4842ea7a31a1c3708700a79f1b8c81052d3a5a6460a9e6c3a9066a241c4888788a7971cb429787ab094a118a9e4c6890f614f1e0c992ba9cc3398421853c58f861dec9e1c33b0e794f06230885ea4c31cec9c8926107ad4efe13382daa77b14ac2d448e991d224429ddc1892773043412053b7828a154a9dac34102720dca99fc2e305be097499f53b38a5a4a0a9d8c14506dd4ebe3a483e10fa142d622590b4a75b06bc7e253ab8cb2436a9d4c4610aa54e9e350801901154e960fb9316a7470bd413753a186ae094a9cfc7a90f2e0e14336539d824e049439e539b915620c29ccc6e906294e0e9c18806a72f05fc2b38160a72b045409953938d7a139a42dc0f910b6142a9c8c349058e0f5a9c7c485087604c49ae844c84e31964138538d84be193a9c5c0f910ae08cc9c4c1e126214e1e078803702da) (q (ReplayFast.packedGroup 6 0x1ac6476891d224a43b43a386cd24320f2c38b86b12305463e36687470c890d0639d8341231e16eaac4d5831106561e2db85b90a7612fc019558585020932ac1c539097a16d2ac0c4b9018a13aaabfc25d049955f60d1957b867a441285ac517018a4dfc27690b522d1144e28c8512aaf30af416d48ef91de1c7c3ed55778dca0ae4194831506f20b6aabad1792ac324743589560aae714cc48c557185721b2aab7d0e1269655b624f8478aaab14cc8a6554f86860f5a8bcd1792305489e28e9226aa034ebc8ed92a2a74f1a7c9d348fd8f7623f29ffc48f27fd52161499484a9ab059ca6a48b581ea22d2a55c1712a01520e24294aaa8d70a3ca414001809e00029e5c16d28d514f629e93ca8f2b128c3ca4f0380ae3c0a730c3dd1cc14fd61f593f4aa57125caaa551181d2553aa77c1f72a554bfe08d92fea40b046c9024275851e09d2a5ec0ef2a2117ee04985faa92b03c4a5e53a58c0a53ba333c16729290e563338394a70303a49d2471382ce4e02357c6af0e25161e24b8586aaa305bcaa8554b8942552a901c05324054aae1f892aaa90f05bca43551381de544aa4ec0ef2939528607794a0a9331244a4c548982d65222a24c2892891519e1d19466aad705b4098531781d24c5a9bdc48926f555a60b5939484e30a3c13853a185264e828e3c765238d53fe15494feaaaf0aa4aab4661893e1982324c2a90c9153060c494c0a99b05e4a6654a3894a528aa58c61929614b4614492d0939f1b5c4e7531b81d24c6a8cbc75b232d246e3b4891a921705944854903853e240a477c6e311dd0e963bd83a480b7012402d543381fa50ca9bcc77726f149de3ae92769c5f126c71746638932198a47ec62d11fa467aaa1c40b220547ae1a09542a3cb46348f281a707ad10be3a2842e88af031431884b921be13ac36581a9035a115c8f54e6187ea39843ac529f86524a7aab3c3f10fde1f72ab2d1dd12521f4aa9dc76f2a75558e11b82350115558689283c6a7eb1d74133916927ea0afc15d8033068204e41bb555f8d4a1ab498551f7855647daaaec89b11e953fe25294fe8a8315042a4873caab7012c0b58814aab30a3c31e932ca8db1d3c327537382020384a368f4880d301a403080b326e6113a187c2c5061e3d22aabc64b04d1555614d955382ee20522c3c1770f0a161a003c03d113a2054003844caaa30d5c09a48278c0a08cca3588530012209aaa7c4d5262d51a60f29468aa9b1afc16d554b808a0424271808b2a930094231554782060382896c2ad2259029605380a50d9555163ad864eaa870cfc019554190aa08caa9fc1030a4154f636884b30b86135a901c17b24054ffe9ff844caa771fcc811526d8f8e49b2a9cc3e3075223b48e891c6aa6f441489e95358356069c8c4553385fa3d2e0808f4aaa6312c426b552f893611eaa96d52d15f62bc42f18b06aa5b54b463885eb194554b62f885e718f554aea4d811b25d5436690e883f019a00240a4431b81064362189c31b0d7e0c4a955d2ab0e4e443a8dfc343237d54a607f9156aa4f1c9c1cd5525857e02a2a91c6e10cd5513e08a944ea99f123421d84f1299d4d060b29340916b52dc27888b48b0b472c4618584a66f3224a78412b825611b2993c6190481229699b813282574c9c4524129825604a2a90c4d32a3f023ca8f427585ea09d2a8fc0e9015d0b3e16786caa9db13c4a76551d8c0616bc2fb551b848a09baa8cc03d091a472a97fc09301d6059c0f192ff263217449025517894e022a40fc81f015d545624e808aaa27024ca4e551183f65272a87d1cb2a1b2164119550b8206037a13ac65904e952560f18232a6eb133c9ba9494aa13146c23155078092205aa82c63908a1540e9be8470a567062495955018b064c9c45f54ff8c961a8a9ffd3ff0b010d261a48232a9fb126c23c54fb8316530aa7cc0ff01bd53de88e8268a9eb1c7c1c38372a9e704540b285572651237627185208bf703bc27b86030b5e033446e85faa92b03d4a4a54f1812202baa77c16d03de5352a5dc4cd291922d645b88b511323224a5d94ed890e11b2a75c5af15f948160b381e3240a052aa74c2af0115539e0c480ff0481513e0b2944ea9cb03a426784f7262d538e10492aea9c3023ca6fc0e90199537634b8702a73b4e740b054db831644eaa6cc38b07261cf2a27c131106620fca2748858fe62212a6bc49d08f1535608a946aa9a7133422654d1842a524aa67c56108d9533608f821b02c1532e1c1837b0e7953261549134a97b322444d94bca98f14b42db54c592de25ac04554c3855e0ef2a60c4a70c3216a2a5fc53f0a8e4cd2a5ec4d5089a52ee00680aea973013c8bb54b7890e13c428554b58022002426a9375015d52ce26a80aea77b01fc04193bca963129c0868520a95f110423154ad8ee61dc423e54ab809e10ec8f654a9855e1a8aa53c1ef28313d6e149803b02e603e47ad54a582da4caa04dc09b013a1b2aa51c64b08c5528627b81f30199527e17a80caa93b13cc066549b83ee4bb240bc039102d526621d865908dd525e10c91d4a92b133c057549382fe4abaa48c52b0af14ace01f81050115143624680ef099e023c959850ca91f4c640cc805f10a2208c057548d890a10ec236844d113622923acc3dd07ea203a1f6c7410fa10c261f6875885fb0bf418486caa917045c9c754898aba) (ReplayFast.packedGroup 6 0x59263709648a7af1c14272867527ad4bde488890f101243b497b56e188c25602926c75b221a118433a924d0a95509e0b59426abab00ecaea9478a3231d6c2a9854f08be46420a1c75f0a96153c22d8142adbf153c2a9859b08c55b761239556ac3f1b44b0f56db88c6154ab6cc6bd09d55b5e3df86dd056623aab51d6a311115b5647086b2ada7128c2a941438286022ab68c7430d9e1912b67c5f319415b3615c86e506520c52b65c52b0b124a0ab64c5732d8f1df433156c58dca0c5ab61c52b0b1215c42b9871f0efa198c2a856c18b12188ab57c52b0b125abab5ec6dd2d795afe35e870285970b2c36556bd8db62d6ab5dc36b03bd5ae6347877d0dc211d623a866aad6f145c31256b58342036c11156b3817612ec27456b1857a0b7ab57c77d0ae55ab6aaf9178ad570accb5452958c664a52b50d6a10fb15aa61e391db0fad5a463709690ad4f1af418b56a5aa022acab51c87b06b54a562999294ad431c942da569f854e5534a02569d89521482b4dc2b311f55a660d285bcad2f0cd43b1930b88061b74159930aad2b0b1418e56939fca07cc78d56918d0e1c0a47dc6df096223ea32ec6750cb9220625a8880ad1f1afc16f568d8e76579c25e85baa5ef4bdc3e7568ba1da44949e95689835a12fc2dd568784fe5672b42c5e515e955d619a955f2aea4ebab41c4032cc95a063718456901f0f844074819866a20649d7567f8ef659b2b3ec1d903be02640df567b88025402af3c3452bcd59e60d2819cacef43f435e9020aceb42b4859878520f559ce36484bd097e223c01956718ef21cf2b37c24f06b559b637187eaacd7010c0208376acd31de43f5558f82f2563ab33c3fd2cc932662f98c98acbf597c5c483e3182d1eee36895008d5f1eec35756658dba460aac8c4112b21598e3bf87c0a56f0a741424c6798ce17cc95b4c6798ce2bd2ab2c6dd2ac9598640487d2a2731f1437291388d67222435946af8d5e1c7448491dd0d6724c49e946af8d661abab29d65318320ff459c565bacb659842fa85ed18e5598665e85eb1909559636d8b54901f5594407565f87be0f745e4565d9e4207cc7f7565b9622596657e85e915cd595e2f48becaae31b94ab85655893e15c229ac5730ae214d423d565387f20fd45bb56518ef21fa2b27c7c30dd644e2b26cf3103d63e72b25cf2104063e329e3c3f7278d59263438704ac8f0facb2152cb80fa011401f807728de4b2ab22cf231f2607ac7f9564386520ae48d75641882a3fc2b03c11502ca581ab1fc189048104fe19d813f07660dca9aac6e70cd54a3e1fa83dd07524d543ac440f881e4a3ab1ec22903a958ee3bc856e882f1bac20b87eaac73145c9394fed8f0a3fb2b1bc3f707ea2aa2b1ac33b233158ce15c929d2b3a4c44b1841bbab3a09fc0dd5631848e0b728c5c4b909d10d26343934a836b03e41a441b18e560d0c204918b036a48ac0d89188ac5f20dc45b562d8cd21bec3ae528f83464a3ab15c2992a1d58a6892871886831b0439e433f867e0d02b13cb6d0506332a8ccc3eb233158960ba94228e331acc38c83c6ac47164c3b992fa8ea71dd43a983b50f614136afb904cac431dc4335472f8e4e1cbc3d8561f896223aab0ec86d04e5220636f88ea875f22041d7561b80aa015c33956198d920b72b0bc1af2af557deafb905c9c2f385c2855615848e0e72b09c247050958462059266ac1f06bc0ce560d819a582e9108232903f0244078881eac1310842168ff2ac0f4b140a44349822e05b41a45153a2a608cab02c8b7113a113ab01c7650f1156662059598ac030fcc9bc55ff818e1402aebc62d2bad57f60c7822903b120164378804ab1b0d14ac655fb897e12f48f5803304ba0dc2afcc411256957de2118fd0abeb0fd415983caabe723cc4e755f187d60314af7d37f235d57b61d9813f02ae0632af5d54d0e0951de299873c8ebb0fac3ae92770cd2099c94c919928ee129417180bf228d57a60af8220abcf0d1c01955e58efe19c2af1d34b199557862089310abbf16c435a83caabbb1d9c3c4442f87ba10baaedc77f05060e72aecc1a51f89575e3b68908abab2194402557f867e55faae9c6e70eee19b2ae8c8152715573e05c81daab9b0fac11e813f2b713dee77e82031ef555fe15d957eab971b2417055c9808600fc17155c78dd6104c7f855c5805e06faae1c129037d570606084eca5331d7494c55bf8efa1f027bbc1c705c13dc612e82e09df33ddc1018ef89de33bc41018f708883110426055bd9df6080c7bc55bb83de07cc76a4ed39da63dbc1018eee9da707bc0f98ed2ab7303140ef55b79e72080c7624e7d9cde080c73e526787ca499aadac7730ae556ce35e84e4ab631a243b8866c9f173c7c7f581eb1f1546fe20391beab5f2c8c1d48abaab5b015c23b8032ab570a8414255a98d7a16ea45cc8b90f11569e0bf8160ab4b0a0c9cc52b58efe4ad2ad1c05300a208928ddd1bb0d9216e2ad0cccf192a178c659559f999632bc2f18c90ab3b0c5483e831cab3709fc18b5599a2061afc7f8559789da13a4022918c916b134c45a5595a7de1afc8d5455586864ae429981bd0a72155413f8032881b0b0c20683d885ef1b8438282f70f81497615d925cab2705f40b0559185061dfc9a583990cea0e8c3c4558f823e0582ac6c2c104fe0932ac5d34b21c2127c81f91410b75))) (q (ReplayFast.packedGroup 6 0x54ec2d4961b8ef214acad450ef8eca43baac3c6e70eee586a7fec1eb1ffa13cc80241b3ab0606ccac3560d8d1a5882a64c043299156a602980570af154563c083450e794a5694a87e4a6131d4496452958d7a3f1a8bac77512294456047960c99c7134c27b931699c305ac98c4cd58856109484e4cb980ae5452629c2bd07d2550a60ac5252bad2f1e225812f0a9922be36e88ae96e7170c8934b0d8732085c1ce45bd92424a542de84bf2d19297e8cf91751235297643d86b28faf126c23e46b5866a1d24b54465f8eda197a19fd30919721f1452f8a5d223e338435a833f0fae1b34b408cd48faf297452f930919720cfc5b99115035a06a48c4911f19c21ad4aec8b0d2ef21f5c60a4b73a61214b465c47d799c6593c5e3967b16e50cfe9848cb90a5a447c6709779182a314c368833f178e1ad49848cb92b522c34b3d9770867f0cfc52e8a5f261232e40d481ad23121d7c88f8ce10fae1ad219fd11f19c21ad43bd8a5d14be4c2465c833f0ebe14b41a0c7c5068216eaaffc6e705024b9a984d3092ee5560629891a5231a4fd605d84eaa6135ddc58697270d69464e3df87d1124a2474b14973a8de318ac366919311d90f3637883cc99c7078467197771971338eac0927309420fac06281452766077c9ad858f2771336e32388df124623b2640c2b32e7d22c631986310d451f5e29693c48d6b297c52e86b50da21b346298cd50fae4fd45e347d7aef2305435a86ad0d4a338c1ef83f92ede1b3466a86d118a61f2419a87490d5e0f1c3b087691116336c8ac83490d0e5d245b946b5aef230541ef8ce32ef230541fc8ce30d6a1b6c64046b599c61f24bbc8c15115e0ac435a82b316e60ca4984891d19c643b48cf8cdb0dca1f5c45887fd0e0e140c870828308ca0c5caff8c80a6135de460a82b316e64ebcbbe48af915e5dfc3889308aeff460c38588ae8faf1f5cbb953d3866a4f4a3ebc88d124e5de460a83df0fae23b466a977f16e64efc5e38335078e0fe4ae38ce2aeff5de460a83df124e23b466a888d14be29743ac83f52dda2f1c38893f50fa21b4462947d7aef230541598b7307be249c3eb977d978e4efc4768cd48faf5de460a86ad124e4eba367c6cf0e8e170c3eb577b8ce619b4221956cad470cd495183e10e925a8a32fc6d70cbd136e36884b30b86136abbcc3e92b32338c8da8b0d0bea3202bbbc5eb190149e6abd81ab034e46241f29267067a1d7c3e39279028a0ddc12e91a529955dd604c8032aee7447c67054778f8a51dabb8d5c716e55dbe38d87150e1e0f7cbb6c3f92ac3557cb5695610fa15dae48e87d0aed31d7c021804106e945469199150a3b7476cb76520f809a483abb3c7f50fd15d963718700aec719dc4e7576187560172b4dc7bf2d354f763b293dcabb7576c20c575f89721392baec7010e065d6e0878520aeb3419431e9012aeaf082ca9457558bbe31eaba9d1d107d92486ab99167093a2482ba8c3db11d95d3e1ef83f90b455d3636d974b87be0fe48bc57498dc21f04b89917384d645caba3c5dd17d55d161ef8beaae870a0cb6657418db61b74599573f88020f2ab9ec5ed0bd22bb2b9dc2b311015ce628b8628ae6f1fd481157358106021c1205733aa9a1c1a962c11502ca4b12358c3f90d614b961ef92e4ab5359040d295a8ae630f7cafa91db07d945ce18f9172ad335b34194827b0e061c1c25486a2a9bb16748f0c7510f5d304e043816091b31d3c371876f0c991a0e46c868297fb127423e4bef8ee61ec2564d69915922ff460985df17dd346e22a95808c9b1a5ca6e8d1b0c9a1c048f087acab870294ae1572f839e153ab88c1410a99307e1d4843097fb2ff43fa972f183d53a628b80c52e212ff6b978bfd183d302625494e897fb5a645648bef0bd617c4604967717f95cbeb4c8ac90bea2fbab96c3a90e8a1e22b94c7750f615a66b948c1f2d322ff4b208bef0d7a178c7e38c08ae571674314572997de5a642f78bfcae4b1fec68d5699ae4a5a6460f57278dc65902b92cbef0bd259e46045723a23e1ff2b4cd6992e431624b8fc52b12315a6620a8c130ef22fbc3f586bd0ba25a64604571d8a5616342b9520f8512483ab8dc08f01951f663a687d8ae33128c0228051020247dab8bc44b0a995c562129080ae271c1438185170ff95c4623084eca3cb0af41f49169018a118412f91e509d55c3e3af8376a4f30f9c0a2875f24f15c3633a9255a31e4954935570b891e124ca9e5707825e154a98ec3eb028a49dcb83929908b24c72b50c115102d4efe15c832907d64efab4fc4b311d55616197969ea26f1f1489b54bd812652f22fdc1fd0bf54b2e26292caa52b1f1494a41b18d8606c2477c3452b091fbe3f788ee8fe31fc4b505383809a4e0a1c6c16b07195c2611c96c0ae0f0fac0a2927704ce0b8494c8459017247aab68c6772da2471ab82c68722195c0e37280c506520ae416e84ed29fe1c12474c8e9238d5c060b68816ad431f64b50871f0d7a1f92b7fc7e50e5a16d2b7ec3292c655bee2538520a6ab1ddc9aa56f98a2e1c1ab7bc2a906dd5bd635393aeade71a1c32855318a0e54c2b71c0932dc55bc63fa93ceaddf069410f531f822a4c7ab76c2b3078d482e1ef920b0fa55bae24b805cada323a4b6847cfa4aa1f3ab74c3290e095b9e1ee835aadcb10fc23149b58dca26d2b71c1f72631) (q (ReplayFast.packedGroup 6 0x37f2875c63319de349435c86c10e721c8c98182d3054a0dcc0bc8331011643ac1ef97aaa1d737f471187850ffa166c70d4f038d0a29ec39c87231e064c0c16990ea9e073c0c319892b0d0a1ce4318872322160dc46df83e32af9442e3428a7b0c66349480886850c663494a2f97869e071a14a2f8f030c663494bc34f03849e24ac3428a7b0cee18cca328d2528be30841ef8f032023517c395873906520cbc16b8f612f1e0e62781c24f0c66349436187390c621c8c1b88dfd2afa510408f977905c134965418677151902de8c48635267e02dc8854a7b8cea1ae480846858cea1ae439b86310c6a1c8c34287050e063c0c33a86b90d0a0ed4a30892b14f61c148c0891d224a3494899804523e5460636197509a4b1ae436189bd1a4a264c3ac918113b944ce33a86b90d0a44caa0ad7a3248944ce38187a72f5929ee33a86b90d0a1c0c382863114f229ec89987a72f5a47ce31886350942542449d51338cea1ae434290118e061c1439b86310c6a1c8c781d7130ffa1474674c61723e51a16342892b202233a4319979b0cea1ae4380810f055644cc7818e22a267043c15587370e460b4c9778dcf0c7a38f402284a123ee153a781c6750d721c0439b87390c6218cc39183db07c655f41d9966b0116129c250928c99d319d435c90110e020aac31886330c6e33a47818e490cb237a44da82849e0718c453d8a79021e0aac39587390e6218cc391849b240247dca0a8f02a0231a1415583a312561cdc31887fd2eee29e453d8ceb22665e8419890112f6242840a18c5caf6318c453d8a790d721b0439c97b0a02318c453d8a79063e1ae43608739125220341948b7b20225ec61ef953718394046318843107e60fd460e86c320215e8653d8a790b360cc48fb57778ffa18ccbbb979b950e19dc5485777a2661bfc36087370c6218d43918145265a166cb6f84c509d2041c8fb532d8e6e1c8c2a751338e6e1c8c8e7818b0306153a342c31f074624ac39b8723076a23d4342804500820064708c7a70aa123d639587390c6226f453d922b07c60fcc320c64111d91a161da94610cea1e0c155831f074618c453b87fb1c22020c24183291ec2498cbbb8bd116f61a1473088f5183a44cc0d897a12262366c9968d9caeef24ac33a83b514ee1fec3d386ff07461ae436087390d9a1d1ca9b924b86520c7c9258bcb183239845bb524b863e5ddc5c683e324955dde18f83df24971f44494880d282210da708c331127529de35c870114ee043c49d492b8cea1cac35c86310c661c8c6768a95152633c433b8cf31c221c04381892b0f5a29dc087924aa8cb1cac39c86330c6e0e6c481930e9c2319d43188ced0c6633c433b8cf30ff638445eb8a95152650fe1f59402a837506c6cd54038ea60ed4391872b0e7218cc31b837306e20614a0182a505aa0ca4a328331050a047c04583990b2e5334bcd958ea8071ce439183732f12500c9da9163839a07047584e118c6233b43198cf10cee33cc3fd86750d860d348b18e1107464a441dc87a705b63394549831f0dfe50fc47281b12f62308aa1fd7b518460f74a1f8da29c231fec391872b0f62384437f834d2606517467297772f6a308c1ee8e190c16368abbbc34d1ff70734a2c4e1195262a5439586b90d861ce438284a72f120624a01810d01160904bbb81b116fe308c1fa83dd1c223fecbded7a70739458e3188ced0c6633c433b8cf30ff61c8c33a872b22c61ec45498a952f4633442c69232af7716fc668578f8e561b0c39c82dd2f6e0ca4197839d08325e3cbdcc15904363ac2bdbc6c305ba0ca4bd9c32f1ec1458e3188ced0c6633c433b8cf30e461cdc3d397b522c65ecabdaca93152a5e1abd9c34d25220e8c3618c2305ba0c7cbd8c3291cc22dfa71dce630e6e18cc31a87230a9638ec2c4859b0c2e11f47288e47099a13c46195245af62170492257b1997a171462653f58d824fd2bd7ccdf0b82332abd1c6370c6a5e8a3e7c7cf0c855eb639b87230a955eaea9b8ac8af530cd41f0835aaf4f084412057a585463d82ba8d75105b55e8e4418f64af4333641178b18a807062407f872b0e7209041099402af3f5e34bcec1c90276074c758579b842e3ac2bccc2db2f2f074c16e57958e721c8c1ba86310c6639a46e78e0d1abe0d5cabe5793aa6e1062bc8c7390e560e641e7809f161a5ddc20c578f8e561ce43198637050a0e645868418a8cb1cac36187390c6618dca32578d8e561ce4182830107315e2e39c872307d60dcc36182df039a5e266f78da31b42109c6cf57878d721b0439c9536a8cb519498757859b9618f471c57838e6e1c8cbc0c4a30a9d5dfe0b680f1102a472c4108839015a5df6004956aaef302e48c454638246518abbbc6b90d8609ec18b542ba856379a964c631259111d63478474aee712a4458557d97aa2f4433b8bd2a2fb1afc3814e0f8dca383a164d17d081a0b22964c52b0eb64b228fec4a723f94be697c8922a613403c30590d4a2fb10340d88b8b8a564c22206c079008201145c5840922fa0a84abe947507790b265c5840922fa0a843c083432456057cabe81a3285250b420683d92ac60b24070821caee316343d5574987be1f5288cd5e722315cfe34f86a101155aa679784fd21955a363bd9736ac9f015c029852b2c9d5a06299964f8f0215e2b14c7790a6656a2b10c07100ea) (ReplayFast.packedGroup 6 0x18c431987230aa21a8a5bfc0b7150629dc8b582e106ce4a7c1b5834d06da18cc6118b7f07ea4a34a7f924aa51b35747168381083235ec0f09606a4972a0c05b8a7722d60b841b386c305be0ecc54a90eb06d61cdc3918550a41f129435151f38e6e4a32170ca8314ee45ac36183eb05c145ae05b836d0e561b0c39c929128420b8416e97b70556473c19492ef02fa35741d08d7b083236160f0944e94ef02dc5419461076a36141d186c305ba0c7c194916b14ee308c5bf8e6117ad45ae05b83b506da1cac39b86330f522c340298057137a2a1c4c989dd0aea1d645108a372be6222a53bca83016e0ed4361946106da0b8416e831f2f6e0e8c68b88f51b9a498c53b87a70dfe1fec72d916b02ea05c46d981cf1ab945ae1b68e5b1ca2124c07a8de7009a00dc05b83a3241e43943a486d1249529de00c8a769ba749146724d8586624a8a541ca83045202dc3618d8507ca5aec17048e991d2463a6c2c3e928b115462558550961b0ee43d293a695070fa458680b7030e1ce436183d722d60db436081af05c20b7c4478a8311ca54d473191b9152a29542e18a02961b1ce436183d7016e0db46d982e1150718c4319804328c254d403a94a882a736146c3842d1afd02de5868a83016e517c39c872323e60dd49a8803f2f464fec0a98bd7178203142e18b9a82a718c41b680b7161a2a0cbc48a730e46517c8f99351007e1cdc31b8635114203146e980bf017200cc0a9973f2dbe1ff29fec7652a714d4605b8a8325471b0c16e51f3af121b0cbcb50119ac634840f58d7e9ba71cdc36187390c6e18d416e81d30172072c96b4a83961a0db45418dd29e0702e41704dd39b7636cc37d8db49b77374c2148e0b0df63832541c3e91505305625588b095071ce439580b705ae5edc1cc83f30652519436087370c66404420c9769152626ec541899113b6057c3dc874925460cd42da8a35111230545284b0d8c6618dc5868f031b7546060e292b89ba7387c37d8e229b772c34a3280b728be1cac35c86c10d861ce41cc82111b76374c20c888f2a6d374e1948b0c9b775194108945f03a2071487c841906a25e3a586c0b70d862c3416d4d25862e1062586c0b723e529ee040808504811a1614982971b7502de1b680b714f64c0ca0786b90d0929ee021945f0e561ae436087392f16519415283291ec20e64586815f2f2524ae6918d2d085234ba342c7030ffa50046d986b90e06187438240b78e561c8c34287b1281e02dc1f58723027d02de39587230d0a1ebc3d886fb0d3e503c021945f0e720fac1b98139016d1a16342804328be1cac35c872312561eb438287fb26060b4ca01492b8086517c39586b90e461a7c35087a3281a1c1c045897f28c91a1649586850c324d42495c72b0e461ec437c87ae8d0b0db4495872b0e461a143d686ff280124ae6d986858dfa1a0e37c8a7286db1cac36087370c661c8c33a892b0d0a29ec3d887ad0af61fec69286830a061bfc8c0836d1ba6337c9a88da11b3e109c4768927101618542da97aea6a3010c253945f0e561ce4086818901160a74bde83989ba71c8c33a872b0f621eb43fd836d0086517ca1f84a70e561ce4318863704d20de4a05808507320e7423e97a728110db639586750e461ec425387ad0dfe1fec39c86310c6e0db41348379073a11f43958739073a0e64114804328be18ccbc48dd305b24d4466f822f2f722c7a1b6c72b0cea1c8c3d686ff0e720db41f583729ba737542168df10cb2374a6eacdd50cb2380a9a8c72b0e720e74a2f86370c6a5e44091803286db08a41b69788a3031cac33a86850e4629ec34187ad0dfe1b0cbcc9180a3f7074c16d51f38d864d428c0c72b0cea1a143918a7b0f621a0c25387ad0dfe1b0c318863505ba370c899c4e308c5370e39b87230aa51a0e6928a7b0e561c8c33a86850f5a1fec3d8878328be1ae436086310c6a1c14a32817f1b8611f48758683008a118c2748107065e022a885ce450c223902875c043054a47ea341c6b90cea1c1431986370d063c0e14f832905091a0e9fe86752876519439587390732397c341447d8c6618d42b3847c9cbf042cbd34dc38e5619d4342872314f616843d84b0d8c6618dc481946528be1cac39c872326060b4c16a8373023e563ca668b0d1d611a0e14d8dc3283605cc6ee804d1cbe371c6e280f90cb21a0a72fc63d048a38d471980f928d537766dc863d1bb93496342863114f61cac39186750f5a1fec66c87b10b1a32ac2eb8c8a99d31b44540c5c50fa929ee33a86b914f61c0c3828a810a3a1ff2540c67514f62a02542cf6107312a0635c87030e0a1cdc31886350e465c4c67487fc94f729ec49597b1150218c453d868514f233aca2f86b90d821ce454287851bfa0b4ca9b9010950b18c43198e071c360ea4169901107ca55f2540c63114f619d4342946502fe0cbc540833124012a0635c84a70e02166c3fe4a7b94f60cbc3198f0319de19d43428d2514f624aca2f946521d61ae454087012f2a397c08781792a2d2a063198f030d821ff454085891f8e567a540c6330d0a349453d8f0319de1bfc495945f28ca43ac88583db150a2a0439587390c6e4cb489983992f3e0a12899c6cd07da24a4406867f0cfa0c7c319863707e6240c3208785075a37246f18e4d086a091407c9480a2171ce431886330e460dc4abe83a907c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf0e318863300ea01cc02a83c3142e38443d186a29bd7072c6d18a0b2a6a5d126d3c6030126031c24380ef1b4e37aca4e88311176143a6f5c7370c6a18c4261872308c6128c2a78075008a37acbce813b22c6368a6f5c7370d82063c2dd86c30e721c8c1ed83d7221e37ac5f9819318f137ae2e18beb028a0f845cf4da7890e03bc28588b3243a07f4a894d8d8d9a1d1c2d14d6f8c66198a6aac6310c6a12848994d339c8a15846bb4d0b880602da47ec0b70e561cdc31986630af248cc3e7ce6b23a517ee3a386cd0f9d13460bd94e2898f014c0919768878736ac6d6805300ae5e3c6b28deb1b51048627b84fd1c810356a8b8d5501aa5e1c6c640d5af5a035471e8e391e06369c0908d3303fa16bc68587370d82063c2dd80932a2e35543198e3509ca528427b85fb10522b946138c750daa213411181d309a2131c0cd83f31c260f0c47e4d0b9c6638e46858121031e5084699809303ca16bca1f836da7d60662090d7931c6a048407c8e3282430db46b78e3700a2545c6aa81211b1a03542ff92051c673c0c6d3436daf2638d402895171aaa5eb471c80d50bfe010408f9189011a025c685836d01ea02bc41288bb296e38ccbcac49d08f95e4ebd680d51c7b185c71e55f38aba4812781ce3901aa545c6aa86c10e6e1b0c39c81cd0382073c11c85bb09d636347098f0307ae57cc1b697930b5e0f7c5ee579398962f940c98adeabe757cc06a579181e24812bc7c72b0e6e5e2e02980570ae9508e5228a5b0b8229fa949c0512525380608f918881ab1c8c39b854b2a2e355409d81451c725e2c6c6978f1a161b0427585af0b6a01043619459039e369c0f480f10c0a508c98a8a3f15fa310c0b9942123120db470080d5094e4d22bc7ce392f1636342d786c10e6e16d4a8b8d550d861ce439181cd03a6369c70983d7221e181460283df19755e2ea8b8d552f0f5e1c0e38d0aaf0f545c6aa80ab03925de60a29458aeef18140b38232aeeb014409047d78c6618d43eb57739912510abb4c6370c6a00fcbba4301853e0c047b057518f6e4d02b86c299297157ce30e8e3ca92f0c14a4b557d81e6510aaa5c7b7294954e604780acaa2f04bc6e15509855e1ea4bb954df841e0902a40c0f9046538de2ab86330c6a156c2b08e3717fa38caa33c30521f55186026828f1021510600580ac86e71ce439182d306e64c0aa1fc08f0c6618d4a5094df1c6a13f4a978e32a843044c6c68117023635546b7804100a63ac2a0ac28d04dd50360d09188a817382c6e683531c3d3c0e391910e9a5703ac07b8d2a9bff1b0c7814dfd9bfe519c6fe51638082458aa04c0412f39501e0f58d20a6a34d44a01c1e303ca347a9a8cd6503ee348a090c0410c6e18d404f812100654b8e6b48d7b0cb235c2967d70d0e094a3671d8e409c2338446d4524ba496125c24a8e4ca4974b8c72d51f38916122472d516b81e6439271dce510cb23782708cd9d0cb236ca678ccf11cd137a6719863d1b8933c66f486591c9133b626a90e496ff39a471e863d1b9d29dea0d8db2922f084c89845518956154247ac6b90e061c1c53982af2ee5154615688b0816f1f7c05b436d9a16134c71a42e1875239820dacc89253502de1b682e10aa22a545bf80b7135a074c47a814517ad02de05b83a30c6615446788a7719e618c46768e11238e245c40687fd16fe2a54170836d0d7218d46ae916b036a50a416b971308c638ea0dac3db0bfe00fc1d186b9069a0ec41d992271ca21c1418f81cb086210dc6cc81e7036945ae53b8e110ffa2dfc2a88a9505c200fc05b836d0d721ce43918e1f22d60ec41d98377244e0b54382516ba5224b3c5eb4e1196fe0db47344b7f94ee02dc15786330c621a8c2558a8323e6508253bc551152a0b8405b86b914ee1e945868107280d29de2a880b7076a2f5c1dc83b728c20b841b686b90e6e18c43918a77259e387c16b87050e06552c7084a778aa202dc1da8bd7152a0b841b689ad03a623d636187391c3e0f5c474c3dd1845154617080b706da1b0c39c855114ee0ed40e38b7f11ea45ac47482d71c3e0f5c907c3e307be2e328b5c075007e147428a94151cc523d61db81830d721cdc318872311ea1c14381954b0f4e152a47ac3b5007e0e8c18f810711ea24ea5bfc0b706da0b842a88a77076a0edc0c1803f0e6e18c439187a90a96552c474810705ae5cfc89a8051137a0f8c5108e191c2a13cc6974a778c6218cc53b82af28421a8c03a8b7e94ef1ae439b872314ee45ac15587050e061ff430b854aa2d7060c361873925de0ef470f83df16fe27740e383d696ff00fc05c8139231129de0c18a77028a0ef253bc6b90c6218d404482ab2e26118a2a8c0b70d7218c431a8dc314ee2a0cbc184630aa20aacb894551816e370c53b8a830aa20f6c170803f07461cac35c87370e7218c431a872308c6153cb89818b063e041c8fb92010c820fcc9154a838c6218cc157920e94ef370c17080b70e6e18c439183b70772552c47482d70aa21ea42a748e98d721c143d287068aa30b8401f80b706da1ae439c87231c3e0f8c1ef8551076a0ddc16a87030e0a37dc3fe861d085636ca2a8c6b90d821ce45c689bd2a6d0b8605b8633150629dc8b583b105c20dac47494ff0aa123a65bf80b7150629dc8b582e106ce093c1d1836d0c66387c1ef97b1159223a461045518e6e) (ReplayFast.packedGroup 6 0x4c9e6aa84a10dfa33f46cf80f30c6218d423184c30a8a54246a38da102de02cc4108837026a0d34a079154a62f118c96bc6c1021a4fca8b1c6370c6a014404b80330e6e1ce4107820b02593c0e25282749bd71ae438042758d821cdc31886350e4609d2090c0d502423c0c69f84a1021a18c431a84630a2e1cdc391854f03021cac35c97751f8a09041078dea9e07048408686190312090409080450c66198c25091650a8a04348b1818903c23c0cb9f805300a2347ca278d1c9e07048431986630e561cdca608f031a7d458e0c48619021a1cac35c86c10e6e1c8c38185b524a247dc3d694c122c634fa928c63300a2015469a8d3d1a7634a432c9422a2c71cac39b82411e07083c2bc4121808a1b0439b87390c6e18d409085451c2613a469f80512622025c107820b25ad04860908d3f01fe014439b87231e0606042a74f038d7201143958241033e083c7b28deb8fca23f2090c6c10e6e18c431a8723024209d6231854f039a13a2090cd3f04724c446d39782819f0354067827501aa37ac3198663024138f672884f31c8d38d62518e3c9bd7035436087371bd616d439b87230a9e38d42508619031218cc331872b11fa15e4a9d85a89cb7059498f4e3b833e090271ac4a1021a18640c48d551c6a08241204e3580a6062406380450d821cdc2dd8eb11c6a056c1204e398bba596a71ac1890b5254ec05b85dd23a537ae06a8d551b4f073cbbc4a17828a09a213ac6330cc613f46d440cf81aa18cc06782750cc636a213ac0d50c6218d413a84a11aaa118c2618d6f1a1a4c5c0f0810d018e1cdc3918a171ae2014c0bd88832841285ea8f8821106e4e049a08d8f0382355a1e1c0570e561cdc39c87310e463ac409d854f08fa3baa0cfc19f281909d606a80c716ae38d40628e12819f031c06a83c304ea38e40678a1716af07346f54a179c72033c23286b9018e1b0c3198d59142e38a46d38e3b251a378418e82f516ad38ee1c28d730402513a6d3ce291c0a369c2108df29b4f38146ac8e51008a1cac39c86310c661c8c1b98dc706ea0d5c5d28ba3133e38ec33b829f174e1ec42518c1a942f356439c86330c6e1c8c6d28903251a285c70283731b8e0dd41ab8ba4942f18cc50b80452f0624026d2c6b90e09033e39b86310c6a1c8c250810d08c6130c067931703c236946d3854e9bab062408681e1264d36960c085451cb6033c31886350942118c261951f103a487498d82e5262e07846aa8465018e01146d28dd5038204ec0a28eb100e60434395872304820ef430e87aa9bab18cc6f68e0b2f66375409d8a1722c536962a291f3019e18c431a84a108c6130ca8f881d243a4c6c1728c89104203a401b8049008a18dc78192031ec205141349263102236940b48d749e0701240638073050e20446d281691aea047c8b14e5b819e18c431a84a108c6130ca8f881d243a4c6c1728821106e4c5c0f08c8901d200dc02480c70c6618dc17782ed1e0650ac14282a1053a0a1c7058dcd1b4a554472d85451ab93c0e08687370e46122c14c881102c650fc6aa804524a2526c0298eb1023e3c0aa4dcd55008a526c2a2813b1d6201546f1816b1ad1494692881c1293718cc31b8d4b1a860a1415081691a9d49460e08f039a960e3c6a940cf9aaa012468b848b1e06340c0768299019e4944a4d81c119ed526e0bd8209021a1cdc391943f825e5086993854ea4a3355467c81c119ee39ae0b296a0819f03b42508d55008a33ec0678cf903ee526c4158837108639aa067ccfb01260a64076848b021a01240638053240605ec7588113023e33dc40b816f1a0a44ec1538d0119fe0bb412280cf04e220be437882e9e07355468b84a1018e01147818cfb012607f4928805f019a20ac41b88431cd633e40298eb11202047c682816f19ed49466aa8cfb03fa344c319925105ca5ecc680865905ea3424a10821115d5508667d81fd012633e49f5c5af0ac24c62781c72b0d721b0439b8f030b6a082410687eb047223f2928cd55018e011467d81fd0126034c4158837108639ac67c80531d62044c08f813119ed44ce0bd97a69e071cdc3918f030c324942781c10d0e6e1c8c12081c11caf06242a74e398c6218d425284630986395c0f093171c72355437c8d189cd74d0408d8cf7291239aa72bc6310c6a1294231872b0c66395c08685170df244c4120808513fe1a8a735c5451a21395e3188635094a38f62318e398d82495a6d3c6192c7d3696244955284eb18c431a8dab094235542318cfd098600dc04780e9015e208440e921d019e0b9413a97a51b3a0bb437e8d9e84eb20dc0248db3091609d46d685451a8e4d046b28da51b4205bc14d88149b4b0e146ce82f50702369213ac48b10da012439b87230af654ac2a78da1286e366c14a955b1aca0e041c28da504ea36721e1c3c31b5e369c06a4e379cae15746bb4da7818e140c6d38dea9c6b031c6f54da78d8238d21e1c6c108ca031c281848701aa369c1e18deb1c6b0734719d2571c271cdc31886350e465e042314deb8d8218c431a84e908c601d4bc188838276458a1e1cd7f078603bc28186c10c6218d42748cfd08c6023c26980af094620946d688bb0c1a142a1e1c0450e46131c0e58d65221e0f0c50e9769033e080c57743c3898e35940e38d470a0603bc31b86351b6a0f0c4418deb0b8617049a0962f0a15)) (q (ReplayFast.packedGroup 6 0x5d4307829501e204de2ae805c819f03546988585019e011436086310c6a495c2318e1300ea04ecbce8dff2311033e06783a301aa34c42c280bb282208a402286b90d821ce431980511ade048450d8d872312025c04f978303b60da4951831f060254dc1948d93026e36b6027804d1bbd364e5e28ac91cc22dc26c3c0d500a2048409d97829b0338dc7224a1b817608a43104137826e03546b780511a62161492580bb28220114360873724ae384c941813b2312025c6a38a1b0602498c94692e101f205d49084137819e035402881210f061cdc9419428819f03546988585026e033a698c08900e604822c2c7370c6218dc9418268819f4cb405d8a851b4a492ca08822901aa033c69e8d391a5a349c14d8785007634c42c2892b03923482698c04f008e34d424c81208b0b472c2c288590aae08cc0f0958f2805033e99680bb150a36949259411009234c46c380cf1b2636646c0829b0076472c4618586819f492c05d8da5150a4cb4a088d311b0e033c02481c9038e502c6a3829b2396230c21485871c35361e0248e051c12382c6c38dbd052a071c01d88111a0a3224a904da582ea05cc70340cfa65a02ec542924b28221b0c69880cf03923dda6a3c03b006e33fa698c0490176035431981e516ae08cc172885310b2487433183af239600ec6e395131b890ebe1438f6124c5033e0248d991b0e033c6c0829b00760eba5abc1e52c1651a2542c0f928b523f631986371022498c6fe89031bdd220e68e8d571ab2216e279885a8aeb00e401d8d48826f035402881212f060354028812101121cac39c86330c6e04dc9878285061a0e6a09bc0bb0452014431a863701aa011409d8033024202246b7813684eb37cc2168e04826f1cac39b87390ade563ca6696b51509048602287370c6218d439184630a9e5acc09d9188817703540908137017609d42ba81cf039a1cdc94194588e63134c8724575a65a09d607f81890c3609d412043c39af6122c6b8427580a2011430d97a30e561ae4109820f0fd623f2067cd931b321e146c340bb84ea04dc09080cf01aa0f0c39b87230176186c2a740bb878615d44418d6f017515d639b87231cad02ee2ba8d1d0482078405d8053289e347a05dc5750482011439587370e721cc43918e3b01760744a268eea8177348469a8d3b1c26011439b86c30e7234bc1eb81dd1aaa02ec69b9189025a084469883c10b5e13c45f548838d821cdc2da45758c6218d40419316878701143918b57039e07047b281cd0942187488788830786494213ac1370242035413a85750df22d5a452c11b284d15d606a80cf024204dc13a932d094a311c31a863108c618cc2a281890c361e8c9ad8d1d25ae1a8c2ab82a3048215d4108820d1a3e51cc69045758e561ce41cc42758242035425286310c6a118c09b80450d8203fc2ba8275114a062430d84e922c60902452c0d5026e15d47814275894a151413a45758df2048209bc121019e035439b87231a4615d409b8c47114a4c9c2a74c478f4a2a0a452c0d50242033c69181370aea129445288b10f464cb2452cda11a8e05bc31a8631094a118c02880450d8218dc15182a91b3a366c8aa84e9012e00cc0898133290a20ea09bc6310c6a15d4252846300a2011436086370a8a36b44528dab09d2124c07e80970066044c08f8137027a35948e4940f02d60a1c15182ad1b3636746cf803b048a03ec9c148a58df215d62ba86ff1aaa38ca2bacdb31b4a366c14a803b00a201143618dab092a22942a28dad0aea367c07d8c472ab6359408f9189012e0b72623c0fb0a8a36b40288045116e36bc306813b0a224624269809719f915d64528dab00a2011431b8635188e03d467e80970066047ca3288a500a218d431b80451b56311c07a8cfd012e00cc08f8d650a8a36b46d7860d0602040439587370c660aac8a384991b5238442ba855d0c42329271ac3f91591311e6d28d9b060236741228101114a15146d697751b6636ac24a82950076014402286370c6a311c67e80970066044c08f8d6502d64e0a623cd9d009a15146d68db31b5612546cd82950076311c8e588c31c6a36842c3860d1b5d38d66d98d9b1b3a00ec62382450556451c24c946b1b51311e2a28dad02ee368415591470932384422d8d7f0d821cdc3198daf0b76134c2d78c46914b36cc6d584951a8e229467e80f51c6a45ac0b781711b425c646d6516b9b4a366c1808d9d048a01346d982950076011440887b722d64cac6bf516b8602367408080510c6e18d404f94630066359408993829c6b2294719cda5254522966a386310c6a22940b88e351b59229602886350c6e011404b80330226351c6d58db31b4a366c14a8e3301f6367c1808d9d048a22946a38d9b06b20b5c6d14e339b6636946cd82951b56125471980510c6a18dc02280970066044c40b8d469c671cdc391804f009636a46b2849908fa153a6d2cdb30d7245ac7198da506e61c126d2cdb322d65dd46d282d505a6076a719cdb322d650dc3608e32a2d7014402287370c6218d4250810308c645ac15392910116062c0a1516b9b420a6c31986631b52122c02786310c6a128423184c31aaa33f49f985451a8e0dcc0b7916b1b3d4fce31886350942118c2618d5519fa36bc39b87231b5a153cbba8d7f012202c441092250c02161a090c0cf024236d29c0c8231185) (q (ReplayFast.packedGroup 6 0x52e4a309341053635dc6ba8e0886ef048406a80cf0a8a384c26180bb06ee20ec68980f11106391442d85751b29220e6b780d490b702ec06a80cf024220ec68980f10a8a384c36084e90dfa398c1bb816d0072130c245885b1a76547c4108c89106e52e4a309341053637946bb83851c11216e06a80cf0a8a384c360812109d21bf441d8e631a260ddc05d804500a20c04a318de5246235da41dc605017520c60788575a94a4af4a78437781aa033c2a28e130d82048427486ff1abd048609080bb0c1602ec06a8d5502421814727412186ee072c08382d501aa35540678545094602ec02287370e72048407c8a851ab2371c6c88051012e0c04b8c94a523123784702883b025a0d5c0bf808b055a4d1c728412186ee072c06a8d55019e151470984c30176216c6ac8d450aea34740f281211062487445d88530466019c2858d6f09e6355a090c0bb01aa033c2a286330242198c6ab457585aa0354067854510b635246aa8d5906ee072c2ba84a30176011439b873900a2025c18097192312352c6a7812d009a0a240b9847d1aae121cae8485b820e035406780bb008a216c02880972e32462408993cb03c25e3406e485b86ee072c08382d501aa355406784a30176011442d91f7110623f450d8d6305aa03540678545020e011425191f706ee072ca0e8d551b221ce439183750c6605fc23e808b055a0a7c6c18d8f1b3213cca2a4a1b822e07949e548fd817605b406a80cf094634b46908d371a4e347c149847d1a6a013c2438a1a910702ec0a3888290b702ec0b6805300ae372442d8883822a4f2ca01940690b7035406785451c26130c05d8d711a3e358c243885a86ef041c16a80d51aaa033c25185450176011439c872306ee220c47e971923ee2a14029805500ae36946e48d291ae2347c6b38d6d09e60d644cf4d29817604549a093cb107207ac4318d271a5251246974dc981762a1469b8d731b7707aca6a4da580ae0154023805301762a140b680d5019e1514391873906ee18cc8858da51b8e386469b8d7306b207ac98f89b108d6267a6d2c0bb0c22121c6e58d771bca0a2473548fd817623f430580bb01aa35546a84d938916472a47ec0d50176355447e80f91aa123f606a80cf110602ec0b6863705aa1514a2e81350f6e20dc6aa86331bfa240c6a888fd0cea36ea6a8ce050852386247ec0bb2896035406785450aea1254a3088fd271650d2441c0d5019e151408384a3017601146a8888300a647dca1e48838176035406785451aa2350ca1e80bb02ce035406785451aaa35646ad8611020e384c26184a3008a5c648fb8d1d00ae07ac6ab84871105361ea1882d524c535d61c2926305a6375c20f83811bb5351e08094969a734cdc4084d31aefa02ba688cdad070a505a50dc117102d24ae005826e85431ae436186330c6e0a84142913b06fe043c92348c185360a5470294371b8d216e0f2885a8d0b15742c0458580a638021d7c4930a1648242c0412183ca544a067c0bb01aa011439b86310c6a1c8c06784a508c6153c94181410986503c1d78d55038e0304a088d31024222c489a805300a2011c02a87831aea2a142c28e4d1b92390c69c8de3090e00ec27988c08b0b37446c88e412be635ca1d7c0cf0e6e4a0ca0780d5094a18c431a84630d8213a437e92a2833f10b468240cf81760354022872b0e6e1ce43198723019e12846aa854f02820ebc0298585033e039c07b80f1011633d4681866306020aac4958398833f035402280cf1aaa1cdc39184a10a9e04ec1d786350c6e014c019808d0c62118c26180bb0c66067c03281751b4a3444a1b83850cc602bc6e48de325c22084122961c833f035402280cf1aaa1cdc39184a10a9e050409d83af0b0a18d431b805300660234318846309864a0c05d868514365dd40cf8d3d1a7234ec67a958f092e183c05785572702160250dc6350c6e035402280530066023431884a108c6130c39b87230a9e355405d872b0c663ac408186630116361c1438a1b0ade563a50dc63103c2364c1bc8d471436013c7218e451b1e3434307881e9b271cac39c8399286e351c6d68a1b902220546448857015e364c119468580a6035409d8d55017608a4022872b0e6e18cc1c086851d62198c495c56f29991a16bba81c91255161606a80cf0e6e1c8c2a783af00a64a0c6aa80c7281251621d7c0d5019e1cdc391854f0276050494186311aaa011436186370b0a031c1d7891f2f3a4c121d7c0bb01d618cc06a84a1282643dc6c38d75282e35546a383af1a2e34446898cf91a1a33fc307855d052a01721d7c0d51aaa351c05d80eb0c6218d425084630986011435c8637011e547c410881d102a48741439263075e015417280330116032c08791f503d61a141bf8d6a8b0b035406787370e46153c09d8141250635542c281c928b1161605d80d51aaa128439b87230a9e18cca0990f71b0e37fc02286311436161448f8eb0943702ec07880370c660354250941321ee505c318863508c6130c6aa80450c6e01440818033011602341438a1a9bff33d46888d1319f23434bba860f0aba33ec6efc1e3114936f607b80f11a05286e6ba8a1b102232240578d939a22183c6894d87a3e6390c24b8e469aeb05d40b38d749437472c4088859191208cc0578cf903c633ea2c2cd47282e34f469c8d3b1a4e33d468f8d35092e) (ReplayFast.packedGroup 6 0x56c1a084170fae02dc12b8d4b0786355a12bc09720fa1cac07380e1082e02dc39c87230e6e0d0405d863d03c2014401f918902260c04318863304ae0d6416b8dd71c2a0f0e90b8659197d095e02f80610c6204cc41988391096218ca3c82571b06002c90b819886ef035404b80e701c20b940968051007e462408983010dfa0b5402f80611af6379c6e685851aba0ddc09988331036546a1bbcd5d05aa37341ac82d71c3d08ae10d830501b9065605d803d0c6218cc122863d0ffe065465f412da712025c073812d01c10486090814a82a710ec236412d812e014401f91890e6e1ce40a3812d02a6044c0cfc05f0291054e06a830505ca074c18082d500c2211c4378153083e3704a8d8dda82a7375ca8d8dbe82432114453846c81ab36f46958051007e025c8c480cf8176112c39b87230276154a05dc0d5017604840678dbd1aaa0dda067c1530bfe02ec115816d0072048406a80cf0a8a384c2518229008a1b0426384e9033e21041e185191cc619e49fd8e6503160a843d385a91bca155ca30890b091635dc23e8e448cf30f0c06a80cf0176151470984c30456131c68988311b2a011433c8d7700a6518c0f98d3a8cf307bc05d45198786035406785451c26131c36084e90df23992263c0d51aaa054c05d83c30c16393a1e1c83b02a5067e06a80cf045602ec3db94a502a6151470984c30aea4d040cf8d550786131c6b986111aed0f0e0a980bb1b2218446ca419f82a602ec3028d1282a702ec115816d0072048406a80cf0a8a384c26183c31aaa36f428c888302a6215442b85751a065c346864153817603540678545078635540908dbd0456384c26181530f6e15d49a08d03033e33e421283811a11054e05d822b02da035406783c31aaa04846de88830a3219d401c84a3008a18c4319815303160a84a188d111022122c72486170f4e0cfc33e867919a5054e05d822b02da03540678545078635540908dbd0466078428c80391c26130c1148633033e1a0c418858d02a643dca4994170e260a6c2168811091637c2389c22b024202ec6f68e031ad60a6424587128d0703541e18d55033e033c05d8229024229cc30b85191b7a08ac0b680390c660cfc33186831bda380c14c804f09162042341c22b0242035406785451c26130c05d829b085a0ea46f8848b270d067e09080bb033e340a28cc0bb0786048411485190d06146405d81212801146605d80d5019e0f0c6aa81211b7a128c3958737031654246fb851908ca10947348e2d0c2e1e9c1c085790b5115d664487b71a61146611580d5019e128c05d8e631c8e11f450d43c38d72048438280cf01aa0f0c3d48a8287870ddc05d822b02da00e409080d5019e128c35c86310c661c1c3d194ff0d460a1c15186631b5a0f0c41b88150a32121c70295511b8d14661158dc52aa2380a1e1c3770176048406a80cf0a8a384c26188b7078614442438df1085a380a1e1c0bb024209d21bbc121017603e407b8df284570354319866301aa033c2a280bb1aae08ac0908d4d0d7210b46a78d5f188e1c12115c0bb0242035406785451a9a08ac6ae9509085a353a115c0d5019e15146aa8cf7006e02ec02781211a9a03dc70984c30946011435c86c30c660a6424583c31a9e062c15083771a96040c28c8659062e3474a8f82ed104220745b88815243a08acb8d43c38242035406785451a9a10b405d43778916048406a80cf0a8a353414c8d5519ee02ec02780f71c26130c114804506ee347402890e503ae059ca318d4286ef035406785450946062c022913b1a96196467b81211a9a384c26186b90d8618cc063951f05da0c5c410898710da022c13882a7048a3522090c0d5019e151470984a3008a1b0409084e9021e1bf41bb8d5d1106355c1e1829b051e353ca6d8d4a878702ec1bb80d5019e15141e18d4f02e6048467b80f1006e384c36084e90dfa357408784c329722084211951f29e2354c68e94971a890f0e05d812101aa033c2a2837719ee03c401b84a31c261b0427486fd1aba043c26180452e3247dc68e8053008e015ca8f8d431aae20840b3917686ef0ddc06a80cf0a8a384c360812109d21bf405d87390c661c8c1e180f101d6345c67a866306025c646868d0106e60dd4682865919fe0d5c28b8bc4878702ec0b680d5019e128c2a28e130d82048427486fd021e01141e18821106e04d49a0834d260615d44508d7b00a647da2bac0d5019e0f0c4108837110602ec0b68135069a4c0c2a28e1300721b0409084e90dfe39246e7829529710f0e06a81210c66347c47e83c30cc634321e1cd1f11fa216c05d816d0aea035406784a30a8a384c360812109d21bf42618045106202bc04680030012205c9d283c300a611f48c481231b1d0f0e31986630785347e2ba80d5019e151470986c1024213a437e84c30176011468b88312a3e366469e805128c6286e9d28d7a91fb013c05d816d0072035406785451c261b0409084e9021e130c25180450916216c7358811102e1edc0048135015e0d3467c930300a633fc8fb95511a09216e06a80cf0a8a384c360812109d2043c251804505360a3c42d8d0529b6340242dc0d5019e151470984c3253602ea2bac0d5019e15147098121098602ec689929b01aa033c2a28e130d82048427486fd1cc6220c722848b0176344c0788d5b02da00e44108c89106e)))) (q (q (ReplayFast.packedGroup 6 0x220a4c3c85b135525861a8966512b7460c36d897692ab0d4426587c90dba255415983df0fc525564e085dd00321fec4e447d787d60dda206c40d0ed2599a206c40d135a2584473868d0fae17a42ee8955130e256a4d6c5e10bda17d45048a1511ce1a3450689878ff6588c2c983850f65253e02180452de525261f19178921b010402195c906de0c7c1d186409207170452048fd8ea216743fd87aa914300fc02284b909d51f5e20689488eaf1d5c3eb488380ee00fc022807d143217a452384b910d751bc27647d780f20104022807d0fae395242dc043008a1d6c32a483b8a5a010402287570aa520c65338045008251d42e78a348fff18ac91447d78a5616a42a6471383f23b3a341c73b0aa519e638f872d0aa514663bc92fa898f023c074936b2e35089e263822701160104418851902be19e4b6187128cf3089c045801d098e104428c815f0ffe1a0c8b3847b0c664d2c3eb85852985146641884c7044e022cae3851926ce19e2418c4c7044e022cae388310a324d9c5284831844e022cae38a1f098e5c8453385d12cf22942389c713147617745044803a3a21e3a3ffc78107360e5c39d828308f615e23ebd34b05061ea41cb47138ba617a450646838f02057c2b985350e7657e233cca230bde282228cc5190bca178c50f4519946a17a450244c7844e022cae38519298a25242ee85ef12b6131c4a745858f021d7c19d94768a33089c04595c70a3216142fa85e11419161650f85df14cd1466113808b2b8e146450f85f1098e28d228cc5f30bea2814263c041008a16242a6447d87de0dda202c405066a0f84b5643778ebe0cecb354227ab8e089c51080572b8e089c02a805100a60ddca628411044a15dc51b85d7047229aa1ebc05500a21b2435e831c844f014402983d7082e1044112822708fa281c2f281a5141511f620b85dd0bde08e45134417882e25442f7894c882f17cc2fa8a0687af015c02a80530f0215e439d8533074210441e1c3c30bda17d450543c3929a17a44ac437780ae014c2f585f114aa5a0451b437389325b92182c037009250920f3d3a12646521a09cc3ff07ee2d0206ac53f0a8e1cf202cc0150176112c39b872301aa01646b281cd0aa5016606a80150242073402c8dab01de0c1202cc01501aa04840e6837305aa366c0e38d7f02361ce436181d307ae368c391910f00b202ec22586330dfa29dc09c8d230126095c6d4843b03ce033c1bb8d9d1c22091456483e12ba90dde01f86370c6a015405c803283cf35fc9a886310c6618dc58b8ce7043a240c70841398c620b5405d844b039a1bf453b8739038e1b0c0e983d71b461c8c88786330602079c12b8e1102722b245e683e119cd0dce06a8121002a07346cf80ed060b348c09d81e7807e18dc31a929281ab08ac0f380d501ea03cc6f980e91a6e0c0400a8dab060a039c395873906e6245c1d0437381aa03d407994651be50d06981814506e5079e18280e70176112c36081e6860b035407980e901ea005405d844b0d8218cc1158341060a18643eb8d651a46367c6d48daf0dfa0c042b084d51c2213ac61d430581ea00541824341860a1cac39b82570af10c166d5861b1ca509c636084ea845702ec22597ac832b156c08d81f9284d035606a8d0d0e561cdc3198635032a18cc31a8480832b15cc096c49d08f5035606a81218176112c6e140d599f2158405d843b19f2035468780ef19ea5dd467d811b09e207e409040d5802a33f405d844b0d821cdc39184eb2962152a00ac063017603c407580d5025a50e467a86fd0602345c68082571a1a10ec32c801519f2065467d811b03c608ac238937d283108ae12b85611a19079e253946e832b02ec12b8d0d08765dd467b81ef0ac2540c485401581e204b406a94390dfa345c0758cf50602340412b8d0d0cb2065402894630029065605d86310c66010c0f38a6c802b04b407880d501d633d41808d0128721bf468b82571a1a196402880bb0e561cdc36187390c6218cc67d8015008205e40ca8d0707ae2b241e08d09043653342b791fd03d20a9458981e78c7a33fa0cac0150082161409680f101aa03ac67a83011a0250e437e8d1704ae343432c80bb0c6218cc1698cff0c7a065410d822d1625065667d872b0d721b0c39c86310c6634241ec81e715922c4c06d87eb1a162de200ac0f1025a33ec06a80eb19ea0c0468094390dfa345c12b8d0d0cb2014407380bb0c6218ccb1e82d319fe18f400a8a6d0456462468481e702b22c4a00ac12d01e203540758cf50602340467f8245017650e437e8d1719ee045c12b8d0d0cb210ec02c8063007a02340ca8d0903ce005440188ab10a2526423885e30331065605d86fd1a2e33fc31e8cf70e7218c4391821b070234141ba81e906ae2ad2096c0f9025a035454282d71c32065420f8e28832b0c14a19412d81d604b406a86ff1a7d048602f8063024104b609687230176112c02889ad0e6e154a0adc0bb089637a432c8ddc825b014401f80972312035418086fd05aa0164073872b0e7218cc096907d01c20b94182890d06ee095c0ca815b082e36e46e28dc1016e196471a4195822602ec36087370c66358c6b38d691ae24b8c122843b04e22b242dd819510d5095e31986352a5d056e05d83770c7a025c07380e101aa41f4028803f23120c0439587370e7218c431987230b0a) (q (ReplayFast.packedGroup 6 0x1b8428a868f0e01000e3eb8002802f1d241f096aa800b1b24273400385ee000c00e89bb00da000c17b89b70032001400b86fb063e000c1a889710a4626541fa82f7136e0f7c3a0801b126e00744dd803507da2494491891d125238fc4709125101a261cb768431086a463c321871706720eb41d5825326de1e1c4328941091e08b4409401780060d444b88523132a0fd417b89b707be1d0400d8937006a005c1908323007e0fb44928923123a38fc47091252dda1c5c19c87890f0e0eb44c3918f0c86094c24792de807f0bdc0018019136d005e17b8003136e005c00cc6cd130d005e29182f700060d444b8899507ea26dc1ef8741003624dc020803f006a010c02283ed2e622494491891d125238fc4709125101a5bb421884350e2e0ce41d683ab0f0e005c7a68f451cf2123c12980f125bd005e00d82f7000626dc0f3918f130d001617b8003136e00644d9800513561b3400d801d13761b8c1a8897100f201dc00b877b00f6269cb2080dd128209041fd822f1fea3bf4205899503fa5cc203dc003003a5cdc4dd401985ee000c00e80191375006e00e800313760bdc00d806d803226ca00dc0030cea00144d5801d137619dc4d787772e4e2504b9b89a70bbe2672001c2f7003a0d4403c807700f601f4036800313222a4c1f1801b0cea001490088ed123a44943ac852313b5094629285b080370074546801b14f2253c27d800480370bdc00e8a9307c60ea43a48351132223b4491891d11c244943c487590ece276c51a801b05920c7c4b583fb0c81006e01f8043110d001602180450ca1000e0218045000a1944036807b00f20ef423e800304a2006c1a88285131229c4366850d13aa0fd4a80450d8ef6102c4f4425186a226241f186e3129e29c4476891d224a1d649f789d4800b01b41a8807b00f20ef423e800313120f8c01f804310b629c4476891d224a1d644ea82bd074a1bec16e400387c61d2403d807d0752143431c86cd11da249449189291c7e21ec470880d0cfa19d43518789231e190c3c787170ece0944247835d0eae496437d86f900065804219400382e200d4001803f006a3a7475480f70c2624e402e400381e25dfc0018005015a4af4ab5467d8a1a0ea402180450cfa1fd4848467d875214341f188ed1246238443d874906a201e403b8041007e00d400b8043008a5c9c06e82411f8619f480b8eab210a3d5478b878f04a20124247977e8cfb0ea4020803f006a011433f867d0ec23d447528f1502da03c4024808f24811d8633e867f07520104021863d23c63d1c7808e71066e05b4a83450d8086011428686510a1a0ea41f186e30ec2590452b8351130601e403b824112be0fec1178fd70866225487f8759081627323b0c3a90dc600fc02287f527ce421c75689ed09aa423a286c07b00fa143442d86a30eaf1ddcb9b450d80f201dc03d807d0a1a216c90a450d86a2143442d89828a1b0ea4371964106a201e403b803f002e011406e824109f6253c4af822f1fb23f8c7448eef0df203242868fdc89f701ec03e885b0d4511f603682f715120ea41a8898d0a46275c1ee875907ea4494449847d09f648dc18f8e6089f701b417b8a8907520d444c6852313ae0f741fa875911124494449847d0cea13ec9e78a3089f723843a283a92bb911f617b87f508662984117972712c90fc619a8759283e5b9a036c2f700da00663f9801880db1dd4022804128ea0bdc00e807900ee01b451a83f111fa1fec9d343f1803a299c2eb8a1e86ef239c34687750fe622141bf87ac85ef0bdc27d875685ef0bdc3f687d885ef007417b8351132202dc01f804307e25724ae5831f0dea44f43a6837713b62a3417089ba85ef007403c807b0ec22a3423e89bb077a0ea417b83f120f51d8600e883b14a220c427dc7f922c90bde020804320320d647ab426d866a4c2a00ec4fb003a220c136911f1512572418f888f06ee0af44db82e113ad09b6441801d0e9a572400c888f0df61bfc13682bd13ad09b63a6801d04da13ec15984030dba007419a83dd0eb24c2c44587610ed2456417b8a7c8e9b1d343ed4883803a0fc44418a8900321fec4f2488387b613ec00e803f00861d8c44189d7057a0f9416e89b707fa599c18f83a923f1220e3b183db09f60074985833507d626da3edc7f70fb513ee1a8801d223e2632265c3e1036d13161ef81b6881b1d8c8bc41b7880626b200ec041008610343af84fb081a011493b801d0da20d4426284cb12e6273436e83fd0e8e45e43b181b713a9132e00e86d106a2132c1f5804524ee0d44447890d056222bc4c144c587b60dda206c01d0da21034262888325ca22841ed888f057a0f8c4ca48a19106131436e840d003a1b443e89179123a1d8c291895513a9220e3a38749130d1316206835112e2216c4c183e311da2474876895b06a2010402287630ed62624a3a8978881b0fe41a883fd0a4625ca00ec3510fae00744ba899907fa216c4f686cd0e920d444ba86dd2a0226fc1f188ed22f224743b1876b21da220c20689e0803b007445083fd06a225da00ec01d0d9a01e403b807b00fa216c2628a110bba485200ec01d133a17a445089a2803b00fc0218749003a258449788090fa20f6cae592ca803b011402087630ed61da44419475003a01f423c8a2b12fb1b84b06497792ee17a44be49ad856622ba441c9f5098a) (ReplayFast.packedGroup 6 0x510a67fc03701e6472a342c16b09121a1267dc60f02ea4ffa67cc1fb098d24e61f0893899ef01541238a4683770b0c95c840707ae06ea645c12f0a9d320624d953e8e371c6c1e44c7f871203742d585e90bd6567c66f9721163d2d560a2888e93175cdca9d833e87135c9c4c585eb01ba0e243bd973718fd262e06e83890ef65cdc585470f87ea322a373c4b316e6170c9f14389a4b21fd438786e72c820e243bd898b161d1c3e92c83890ef617ac3fa898b19050e2637393ef24b2571c1c485eb0e1e1fd45f6470f8e1e1fd45aa470f83260f7c640870f23ba170c49488ed0fea30a4b828c7c871349643739641071233dc2f187f515cd33de3fa8af48713571c92c86e72c824fbc319877b0f8614ac1c4873d0eb61fd45628aa315ce2c2415983df096a1b7c3784389a6f21b9c9f796412b8e1dec1c4838b2ba646b45628aa315ce0acc1ef84b50dbe1a1c3788b0899170f7c8c940dd8b9e17542e880dd0f86571c64586330dce4de4b2093ef07e62b8c54e8abf2ace2bbc2e0880f0cfe2aba67ad11f15f1322e06e85d10baa5c9c5754c4782be11d63c0971c81bb03742e985d119210a7614e961281bb311c2e985d10bfe48cc2ea8af1223e0b245fa83f502be28843bf8c970b82203c5d58475198e1c3c0c78a79043e0374045858f2bd91c3e1ef95f523ba01dc494870f0fa503761fa880f17560b94a1981030202592464583eb01b9339e0a7911b29c1331e13e86912cc532e688f8cb4988f17442e98c910ba217542e985ff24662bc45108b5d0822057c87082830dd24ad423b8a6101b65a5260dc04d100a26421f2c3e52af60af419e929904ce3dda417c98d105e09ba3dec7bd2d3d302601b803d1d763a943c28eb8979b3a5c8574b798ee6164cb924b718d2e19a25abc77511f92c4e28f920695270f7c1fc9183125e43fc40487d30e224372546c76f2e6d2a261f183df17012a16079828b247655f2150d44906b2218c41c89988007000c1504a83800647f253ec0032e7d29e6001956294ef000c65c4a73800644622dec0030b7906ce00181b291b3000c46c464d80061932538c00323c929b6001931c8287000c0a14a6780064642530c0032bcd06c600181b094af000cafd4a51800656b22aac0030aa9144e0018512948f000cac44a418006489a51dc003240528d600191ea9463000c8fb44578006115a515c00324e9288e001912c943f000c9a44a1b80064cfa50cc00324c9285600192609423000c96d4537800614da49dc0031275169e00185a6941b000c60d490180062402504c003217d281600190de93eb000c87349ed800646324f4c00323492796001918893c3000c74649db800644ea4ebc003226900ce00180328117000c04549d58bde54b209bc16b026d029e05384c0939b1f0cb3849c9800649e24e0c003094e477a4dfd111040207c47be49bb82d2052201ac49300691f6e0c387da8aeb03c42ba4017866a005a4dbc0f12eed1ad61f086b48de31ee437849b38bfe45424d7c7bd2e7501f6027807c935b1d24bd449ab80a650224d3c7e11c71245e07f891693471af4bbd499d8c6e54524ccc1652729265608b945282a712140a949918512546a4c6c0eb28d111d63708474931303a4b8d413f8ebe04fa4c3c75f24d9260e3af93b492f31d7c9e243718ebe0dc2324c75f0c9125de0c181850f6525d637296fc92e700a4b1949718ebe438a4b7c3352dcd25ae3dc961e901f1d2440748818f7a22024b2d6092bed258601e94828a7b1c9429e495f800612ac1568c1a92b75284305922109f525561018165022a1584291942e806b181c01a494f929e3fdc1038efe929f07d40f98f2492833fbc211907a9273202487f8335275e1ab41e349378eb61184883824f04be0d7cb83890d80061184ac048af8ed65db20dec3a10732049cac941bb800606f435e81ba9143079476e488f8a561634190488d8d7a495a441c05700a61dcc2c691849077220c535896f1442447c54a888d1076280a446c5070b8a223241dd2731075223602880531f323cb4038806f00ae09047fe4883910622342f0894c911b1774441c883141d221e0ba81730f15220e2fa895c90770f0c41d485b80e201bc120483b94d629542e88a209027204c3144831894a11843514813839a15320f3c24503cd0dd63af83748fdb024c07581e910661edc90e884b10aa4bb40cc85d109f51f6ea1682408faf05d430782328fab2b1455e85c5159919fe19d867e8c7f1a4431f40a19d06038c06f80a10dca1b2a3b0ce392cb61744583475780063022355c561240919fe3c092a480fb122c03e467d806e34e2321c1e3029519060758b568a4720b445380cd001a11b2228c43b090a1142286c43b29a513ee0f9823289cf00dc074880688fb14ac3b98e4a86a34dfc9af84ed05ba192c38243398ec61da466343238bde17d457943218ea2153a17bc0f129e10bae2099742850b0bbc176904084a73c3c78582eb1e4508b63b987512ee1037616f82e30d7e093c96740d381a63fdc2108fe281a710b4b8a407d80764b0203dc2092a5101e60b5814a80ef22348ee88cb125216c435587d480db3bbc7e482ed1f9501164649125225d010e001808b23ee0ab43d640418006043c89691f70f5900fe34b946c806b05c42ad82030b0248e4485401d85ea4e8c00580d28037000c02992528033))) (q (ReplayFast.packedGroup 6 0x81c82f48f9922623e27f1c0f301ea41b2796c4fd1e593f7625384ec9f0f28d4b874f03a6823c0c7c34fd781d603c473b4fd1991252ca7e7c5c50b7e2daa5a4cb7516ce170c5a44fcd9f0a3f2ea278f4e9c6f38dc8034f759eea41ca7e1c54509d93e669a890109eeb40c432c906a9837091460d4f6d851a40ea768c41b20bd27ee72b89fb0b7e293272bc9eb14c6170c51f4e079c0e395a0fbc07500e216a20f1c1f703c63ba40f58f6c9aaf5d6483941e5a39a06620f1c1e503c63b8247fced11d7a2b7c2e08ad49143040402146959eea355c45088fe850b1a540454253850a094c7cc905c84033de41008efa9dbf07cc0f78ede800b001418c4fab9c4e16ea7c1cfcd03de3e0a2bac5752a813e6e36084e49f330bd48164f7f946a450a745c25d00653a1e7458e87084e3a227bbcfd11fd6109c7ef4ded809637b27bacd571ed53dbeac18eea9ec341344b2842520fd3d5e04493709eab05cc4b04f41855a352a751c42d1d450a1614282529d3f062c7a04d4d9d3e35327a8c52d2b06496cb6d4f4da32a4cec1bc839c9e931b0c16f4e7192f250b271ace351ce13d1e24e847e8f1f128c231478d8f1a1c2c3c740a3814603927a2c6eb062d2e665cc8b930b822e527a0d4290b513cee0bf942902be16a2088c0bf02213ce60eb82d703b13c5e5c185e317093c26027804d00923c2276cc0291db139ee01c803d006e39ea6f6c04f1bd939c67388f3902d23d02787ce270b713c2e26a80069e074d04aa88f7e9e0316249164ef78432027c18680e49dd700acae24e999d320a4c14d90289da32b5c7688afc8d071c9c3414ed9805a06fa768c5c3161d38e671c8ef69d7f14c4296967c9d7b16fc2e28b049d772ac41d48b029d7303e402581672a325432758c1f31d993a7e74f90770856412a6a6cfcf1a9a3f7271ac16d1c6933b642a89b783de26da003c00719da20849c24ead9d5a418c24290689d5b124424590609d53121c7ff4ea5814a00ca74fc429085a415274ec49125be5562229c03b0c7a124422944e789ce487498d4e99a02a0a548464e97899a313a749c055053e022a746c0ff02f6537a4dfc9bf1e4a3fdc0f58f949d0303d40748f2e9ceb027c10c81be898f0bd42634e7182de05b40b28f6e9cdb3a742148e9e9cd73afca9c8f2e9cd30cecb8740ada8ae02b40478f269a9701446a54e6180aa022a72bcfd320b210a48284e558aa63434aa4808a9ca7156c7c24e4d83f24faa725c33b1be5390e7218e4b01ea03bc7374e4b9d2603a477b4e4381e203e40758e749c7716bc2e341f79f523bfc0fb8f7c9c73080c7ba4e379e5e07ac7cd4e3582e6059c79d4e3380a203f40454df3828a37cc94b407d9da23b7c03e8ed89c5b08f411f808a9c53108c7d54e1f895616a270dc61120d938668288fd30846417a05ac0b503ad1a26252843f06e61a2423d4e15816a0442709c8ed0e8e4bd2703c31f1d3210ac2138fe29c030b147a483169bff4dbc3e74dfd8ab652aa6fbc0570932022a6f9c2a72e1d378602a8de09be318e41b94ded80923b620a6c1150299379e0b69153026911e691684791bc711142a94137809604da6f0ca350066091cb874d93809e364a6eec1150ab620d26a6c4271fcd347619d8d1c975f2ebc6a64ddba9e616a26ebc90b25864d026e8c49d0ace05fc2d44dcf807a47b26e5cc0f0ba22fd26e4c5d52ea9370e27995132736054a6e0cdc11b860a6414590349b873704815828f209d3706146829b052e40ba6dfd037051641426dec21127c936e604793749b4b4d742284da382fe29da6cdc49b0cd5200e3a083e30752200c1f64d9983d21c4e6cc81fd0e25366677182031ecd364674084f31cd9255624384f112a9363e898824103121eba40bc16f102d360e6c18d8f1d82133475e4d8f899e134c8634d83a18a3afc26a90d49aff3c44279906a9aeb13dc2788f2a9ae70ab44eb4d7188aa00ca326c74f0c9923663f988d89adf1d7c319877f278535b6311861f030f061c08687569ad318c43654d678d921afcb7f4a8380a22a0a467c5c711a6233c44e884b089a00340cc4d638926229246ec109094223726afc17524353576081805103161d5a181c24706060154252864b059627b4a574d5b822a529a40cc7b9103122be19a83dd0e9222ba6acd02520fe0d5c7ae4d57828e23fc0f181eb1dcd355660185cf181d352e080808a9933352c64c8b11194e179c65e4d5380aa0a8c04549a78bfe269a6a7c37308f92ebe5d785d30bb22eb25d7cbb70bca2eba6a6cbcb1782173c5da4c999a9a326457e4d4d8bda5a126a5cd4b0bc2176c2ea8ca29a97352c58385cf15f5352e2ec85d315e535261028f6c9a8b1dccb2a87aa9a87045c08a8f6898e3177c2ed8c7098cf26cc5788b110bae2bea4d9cc670bc217742ec8ae287870f0ca9647cfa4661f3a4d3c9a70ba6178457247cf8f9e26cc65e4d3f8c7a124496e4d3986163a0c3654d378ec65cb2698c7fb0eea0ed4a6e4d2f8806203a696c939125d34ae25e84bf00650f2e1598403079534a619a83dd078d349e39e854b089602ea691d0f324e24aea690c91d2e910b0e37482c3080e0a0c95c959d013e0c7268fc3350ffd34761f592969a2302e40ee4d0dada6153a685c3f92306440495d4d098b1a162419f4d078f021dfc87b4d0585560a9c1714d0388c61d6c2a74d0181d2) (q (ReplayFast.packedGroup 6 0x45763b183a9066a0fe4b4593529f4743fc694469dacde551222ec74f0d3a1172212c4251f451ef631686d90f79448e3b6876719dd37663a08749176128263a887b092ef563413f82d322460c4a38dc74117aa1d24679423b8e821e1a03bd76f07f201dc6ec915d0e350636883924d04be24320aac7fb198e1a349f68a4114120ee40aa823b12ee0632924c7632cc9491e445911a8e3344941fa87192d3544be374912e8887110c05352118e8a4f3238dc71b2bbd32de1278cb68c5f18bc2938908996f441c65b51358a5e49ea1d0d5ab074106c62048343036248443ba922a87af12fc25e83d7006542ae85590ac83db1044194913503d94906370877f0d1e1c1424d952290331d2440c523b8896384a3b8c7710e9e4f2291cc6750f1948de87b84e4a4631b941948706a453088c1c0821ea44f0fd400b494192824272273c04909cd43de35e87009bc72ff487b8de29ecf3a8c7d282051ecd486e07494eea42b0a3414b9030a4231d449ec834314320f62904c373206a37da805d00b07be0f8c5554fad9a0a0b8c1b583bc8d331a6c34c808a9c5302440498e76884b3eb42128e289f5b3eb42168fb0a40f3a0c37b9532a4071af43825201821a44c28fec54d09424a023d7d22d228213aa393c7750e4e1eba8a1c33b22850bee17d8418a3f3542c01594fca17f07cc85f51f7ad1e1c128fac6bf0e093a8e0fc81ff1ee5335666a9059083e417a736ce6d08563a8a8f9c259049947b64f4927b006547ae4d98ca7162217c46424201a4424bb20f5c1eb0402591266dc6cd0e8e336a8f2c749066a0f32802c29b29710d661ac96069d2b435c7cf855d219d1cd6394873507353a1674290051d29477e39087290f6146be08a97009ae34a1c8d784eb057e0aec6b850e98ebe4f0a869c3450739401632c8e9084ef0b0413b50038e861e2204cc22b01313a2e8019004837306e44fa4d1f8f7e347a283ce8b0a0d02668748098a157156c7c6500b959a0f7455c4975a01642aa04cc7cf145602622d9c751249102663e79367013216cc3e78a470052434c4ba80e523be30645f685f51589477e8ef89b31621477e1fb9692a1a70aec20c86e50652434c94f40998b660264b2f50d3a622566a804c7250e5a1eaa802d0050c12182c8695005a012181c80251cd94fa1eaa69fc51b0a2a022a2d9c5b3239a42aa14ac2951a7d47368e691dea3c70aec01951df98e226cc57d85d715e147363e781a503b602fc0ec87c50ffa14b42dc81410d7a1d4453e854b11ba1c141949373239a475699a9728a39b0874a659728a35b1d4493d45b38f9e402c3fe8fc7298e16cc5238321038e572c1249174a00718043028603200546968da8c989d1718043028fe881334a0c0a291130e7614c429781df2e1e0264745500b8c0218148054d55872a3552855d00f0c12435a283d0ab0c123faa280c5070a01459e8b392ba9b8b1af438344538176114c4b08dc4a3234c4405084ec90eb0ff443a96669ec3595c602496592ca3d847ef518d8052563407044e989d2430637986ca98b702ec26a84cd1a1d2e5e5cb8c5aa0ab02ec22580c504e140be3b183f9066a5b5487940a1820602827e7cab3161e2c249fe8b0a9f4340bc5ef4f818dc61c1a76cc18b239d3a967cb8fa10cb23e025a6ced91dd6048c7524b478916124486041f19f9e2d1c2e08b4c83db0ae44da86e520a907ae0f881ed03d63c8a0f8cf9303e23b728c4c4a72a7d45de25584a70e1109de13b83169fbb128c7ee516b817612442428e46a2cf222443d842e8803100440751638daa5d2a8aac2071df5454e86793ab20910cb6195832d011545461fa880ea28f0cbc198808aa2770fe41fe8a98a26b1b94897c0d9253944b69af8704a2370fd4b76511999e229ba88ace2705f94446a8f93211311228602888a0a2170ea4559500783122392183d00726110bee17d83070d95421e84395bca20307f477950e7840a081c7704eb1887612142384d99914611c2389cd990e2607bc75850e390a6215441f8c89264a052a86fcc8905ed190e08d8642a0232b0c2e88abe9feb40447fa50dda68220cc41f814c934f1d84b2d89a715e113ee07584fa92b703e44ad41bd8e7606f285fc16d217d25d601489749de356ec7784d99831e3662709c6cd1c2531c62f08c708c87059c32143238bd20c8a286c4850a191ac61ef86b0829b05940a650c98f5253ea72fc17b1cbd010625380408aab1b94b4c4407880e155233ec0f10cf910163a48404a17f03c488a4a578ebe295a754c4951d51403682f81ff1f5d3cce80681f31e6542be7c981f91f7942460f981f51e45421e0f781f31db9131e263905ea10b07a40f98ee69b93596c4d38dc882730fec09c50779ac2396c6be50078c06181480350698c0a38ea831c81d109641862d78198a0ab354c18a4e19842e034e0698e18a09f03e49e5504d8c225202825d4ad087e19e281dc75b275140dead090370bd21794636503798ee17bc64f468b86e61a2c87b503584ca55127a9c16d1ea534ae69585b8a05f30142e18c169ef33de40f481ef1ed53de67d381f91ef140ae08191d4a053074c7035019a6de563a796cf2d2191405e0e48e06a02b2fcc1ee8ba8a02307cc0f78ee09aeb35d4b5447278e4e0e727ffc1cb1c0d3ff607780fb1e213dee07880ae9dbf3b7c7bd4ff59efa080c77f4fe79e22) (ReplayFast.packedGroup 6 0xc0405b8145256e02ec731800308961ae4318833f0e0a4c0c8e797851c120ea45e1434f80060cfc3188633189e19dc6284301800618c43198551095652a49fd42718006305205bc0030176112c05b805500ae4a74180822b0c2e048439184c304e236d46c3846f286e0d3a391c0b7060208ac39587230c2e02ec13a84d51a320c0405b822b0c2e000c94e86b900ae1ce4381472b80ae014439b872b2b52000c94e80531af634f491f8e468e471cdc39595a900064a7402b805500a618cc7318de51c8a34cc95e43c3af1e000c94e805700aa014c3198e631bca39146c092bc8603000c05b929d00a2014c05d844b0e561ae436087370c6218d43918f9b0e021fd418082570b6a56a4b6f827518b6071c10f83c284eb000c318863313ee27cc33b89ee84af014402b80bb08963e6c001929d1ca234f42668e3d13bd02de3a686b9045609d430b84a70a3e1c0c12b85890b3e43ac74986b90e561f9405b86c10e6e16d405d844b0c6218cc6788b7f242e32fa3a6c275000608ac30b855111e911be00a80bb1c923d547064275845618cc31a876d04ea0c0405d844b1f36000c318863308de36cc6d58da9099a13c46168c2b0cee30ba237c275060202ec2258f9b045617fc35c87370c6218d439180150c4a1624b6f859f0b361fd438290eb065a5ecc2378c5b099a041c0e98a311aa111be05d844b28763e6c318863308de39443d68dc688df02ec3a688b7113a1134237843b1c8d1eb631e928d18b111be05b86c10e6e16d405d844b0c6211bc6f49217188911be36087370b6a000c05d843b24e240dc278867708dd09d618080bb08963e6c11585ff000600f435c86c10e6e18c4319855109561c1c69a87f5295222c405b8287054616d413a8dab1b3a1234266874d009a22dc44c88151aca5e546d4843b09e253b42f28c2684eb08ac319863504ea1db62c48bfc84eb000c11584ab11620a8c14386330c621544a548d35060217fc05d803d1c8236b413a84cd0e9a22dc44e8815089a05cc21d8e02860308ac31986351b5e00543b68625025a398c05d8e4f091a17fc35c8e45087613c43fa87050a1e11bc05b88b71166196444c921d1bca53b4bd983010be60b940688d3a8edb000c31886330aa212ac6fa94a9085a38223a6c4cd0a211ce602a82d5069d114e08784a71461012615792ee80071b0c00187390092114c37f82de8e7301243a687388683395c4fd923d0b8a279a001c6c1068202ec225876d00de01d411580030c32114ca37476d8fb21ce61a080030176112c7cd8df908a604840e08f650e7227ec91e8c5b13cd1ce61a080571c82014405d8e451a76393c689843b1b71114e3b6800286e30a9c16d43418f5a114c1a0800308a6012439c83711ff60482229c22b0006114c3d6c04900063d243b6c1cd0241114e2d089008093000c0e781208007000ca2f8121028a0124a2c8231824218dc31a815b8276010605c80328007056c115872b0e461e9c0c587a905560484a1b8231094e043c001804114ee0d3e05d844b0c6218cc5bf9118846308ac3d387a91bd5056e115815b00921e9cbc4415b8092367c6da40498176112c09092c302424b043ef822b1c4604843d68df905a618cc31a858d17fa01240e987a70f461bfc8b588a118b61e0c0a28b9902b608c46d58da11b6633f407a829b074e114a118c0bb007a00543088dc7046239420adc2d307b618c431989eb189e314461b8c5518865024476876d0f721494180892302b61ffc705834f1b9922860e480bb1b5e393c7048e991a2636540b984cf0cf91eb6711822b1bf21eb4253975a8f5b37e43ec8e23024208ac0c2872b0e463d043d681c91eca168445089ab1f32399491488fe9e8308ac6fc87d91c4604840e9818509563d047328c5b039250247b289eb13f617044f34e41817612142468e409c4702ec2258121258637e409081d30456388c8c4c4a70176112c360946f231201bca0452c383a609c2960c1c91ec9388e35c870504561ae43d187069bf3167411542958bde1794505423184620a52024c049060236b26cfcdf90856388a69ac0151b5603ec6cf4049809e012469a52b79c9e182c6d74e87a2ee16a2736ce6d1d0d0e5e8a593b1072e1dfc95b52bd8cb228b295ac33f14b219dc52d529d80ea01cc4584d6b85460e726b2cd6b1b4205a46b24d6b82ce05cc6b5526f8a5a49bc926529b96220fe4562524f8ef6452a90ad56926ba4dea6dfc9e90a9d0e4620c839125d10e8690a8dbe8147028c365439b87420e6a237c48708de493c28752938a5a4a02948c7070e121b84351513fa27e11ea93dc475045a11f424f801aa4f356fc38486190a6949d6295949114ee15ca939c76325a61e2a938c48d2c0a144282bc28f1b253f7e2ee85d318ed370e6e1906c90ef21b443b4dc3a0d63c448328dc31f5d3db666785d11929349e14d8f6c94131dcc2c68a088497092cb1844e18a56349c2a596c70ae1110627084409ea7415c21090789e873d0c0b98f529e873f7c0b78f42a4db1c9493e52658c1e5baa931c69922190b4616886ca942315c402b8a109e5b24ecb9447258e3e1c942b946939e5a13c427b8f28800b4e4c00245998b32165c04542858d260a12930c04d00923c1a78ec4f71e39358e3098d62a4a7124c02e52518f4e4582926c52d0a9d492e61083f516f921d61d4876310e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbe1f78ad30bea30921f7d72718824d9c61a85e918490b8661b82e118822d141708c41186e2e442e98d0718690b8620787db07de2f6c17043ef97221d7c1f747db97221d7c3ed8c3f07df0fbc9ea47db881e2b4c5c887c905c20fac20987da881f2e4461b840f15a6585c2ea8c349723447c5c88c4118a630e6ae382e097b71bacb204b919722447c61f874907c630e45ed82e1066a0fe4ab087690ec630ec35b8c3c987330dc8bf8b458bc22b4a4f1c20d2af51fbe47188ec85c32f6c5a28c3f07be0b8461c86cd0fde30f40db953b18811fbe36683df07ea0acc1f681b72a0224746208b91224a2284371964115a643c42968c3485c330fc5a28bdb0fde30f468789e305c22e424f1c66924ee129419d89e323321d741d991469a1f30fc5ed87ef187a2d1418f8d0f0cea1a1c61d87651a2e0e8c1d496351721345e3a083df07ea278c3c4891121fe24e488d8b9106661d72687c3f50cd22e441d496a3049e55123f7c3df168a278c3a78697223a19a446c8b91188209b43b48c3b245a25f23edc7ef110a1f6a3f7c7ef1a1e499c5ed4d0f8ebe0f7c8878c3e8fdf221468b81e1213a1fd461b822f1fca343c3bd83a3045230f468b81e10fde5d9c61f8c37240244c43a09095063610cc84b88950c1a59823edcd1703c21f6c1178d13186d345e1fb83fb17b646fc5a247db97221f6c7f283dd2b322f6a3edcb910fb60f8c1ee8c3f25562f6a3edcc3d17220ea483a87db1a271decbb34d0f93064f949274003a4d2000a683c1a50ebe278c0a2852d0b72154c6868a6d295d33f63b9875119e314ac39e47c18dc21f048b98702996b0fcc8814c658926121c246906f20d6419468387fe98b706040bd926c98b33f140d48d1b18a30afc8f14c4f89ba1b2a622c16b022a4ca2615c74127c1306e2f585ed19292dfe3688b7e97fb535c85144079fee07bc7ca41f7880e07da360d52d17fa1b0260ac29d07392ff6a9683230bca17b45714b998d321c025cbc6d10d9a31125cad23117172454741902696ff1c6448e47ad8a6614743c093db0ae611ec0ab87ac88af17cc22b46c186461b024f5d121062227aa4f8c10322ad0c0611689f1055e0c025a6c5ed014717a457740038006028a168c00305a10bee00182fa9693000c9034af980064302542c00321d11e4e001879294e7000c8c849fb80062d32274c00309d127de001939c93e7000c73842cf80060b3a4f7c0031c0127ae0018d388607000c181467f800619fa165c0030595028600180a093cb000c99a49cd8006273206ac00301a91616001858493c3000ca5f49df800645d24eac00314e526ae00195c2930f000c89c40a5800602924bcc0031e9525860019136922b000cab8430f80060c3a2a0c0030a8123d600189868137000c04d42fd80060bf2094c0030251230600194ca9167000c95248b180064a9a450c00312f11ffe0019344873f000c1cf47df800624523ecc00322791b2e00186ca8e7b000c39e47ad998e29023b6c00317151d36225953c82bb05745084471887611c2022c3df00891ce635f87008e6f1b94b744723805600c425e89e08c6318c4391472b8daa19dc9ee4723996a179c66846c395f2179458246c198ca17cc57246b996020b0c5504045808a348231bcde12afd18d687d800302024452319c3f9158518c62f696ce8b9b3be40f981ef1db5165e57b85ef15d915469a58ac88a03000c8ea446f871e4ba420c41f783ee3d9c0f78f6888af17d463644418ec64be2203c1f51ecd0f0e1e181ff03ea081c77143c3878644047d243c383d207cc772434f80065362193c31108310c0693d89f084eb0f748ae427187c2479203bc3df00ed095e258850080b31cb402c42318f8a115a115c327225d07de0f48ea283e314bc8d641bd87ba40ba00ac5970029056e2ab89d4826f1cb40de409d813a1102096c619277504863ba8f4c819f00dc54240bb891204da05bc4830899016629d8406808307c45a440158e4a3512003c03b1835000e0018121039a369a001c0030c6602dc003805500ae4a7400a8daf1c22296c3ef8a7f0b8a41544f94015a0aa005400380b7008201bc03a80bb08961b0413a805928de316a02cc007002a02dc09081c70fbe3d941a04015800e02dc00183c3002a155c0fb40418006001c94e805700a60164037805500ea02dc05d844b0d82398c6bd8e4704ae059c290946f0986361c4b0401580064a7402b916b00a6016402a8047017600f46bb8de51c8a398c0b3828f087619646cc8806800f02ec225800727ea033c4f240078462001c05b8121028a08aca2c91890241001e05b815b008204840a2822b030a19d400180bb08961ae4318823118b60d3c38291cf2606001ca0d8b971b41001e62d80bb0922005430888c11a1e38140b980068083056c05b80bb0c6e18d4090812d1b66005409d8145006602340208d1709aa02bc41288d70c0a000c3188633067e313c6288b9527fa1732020c6370c6a0102096c003045604b42a886f911e904b6115812100061b0c31b8635025a36cc2a88271055204ec01980b905b904b609080bb089618cc31b8635060250ec728813b0066023405c8d1726ea10ec0968e468603048400186310c661544255827129520aa495181d31bdd056e09086370c6a0c04391815b08dd1c8e37f8e6488df0484951943727f50c061158121030a) (ReplayFast.packedGroup 6 0x3ac67e8f11030a062c61b94331e9e07648288221061a0b6481881e7202502367d78fd3028e17fc046863f04423d1c988906b1e2203ac355408d8bfe18fc7a3906b0d56158461f82e101761c0a005c1670bfe155c2ca92050c864bfc98c8cfd108e21044248f11011a002c437884d1122066c2fc83f92a8e417c172830d062240c4a0a940520a1256e7f1809109a64c4c05746618b5e02446704549a0e241bc1e785491f0a156c6228f4f038e3a8407889b710a6215441f8c892672529a2a4c3cf20e241bc30786850452188c4ae8dfb12b63d3c0e3958f1d42155c0788d5f092e123c244907320ca41ac21f856b0cc202942a489d492b71a144ad8f1119da345e9888ea099db0f3c342907120de183c4ad8f1102ea03c42ba84d313e241b24adc12f0a9a41bc83882290c46183c0ba83cf01d60a8c9e58853001248744ad80cd20da13f425088dd20d63a84916843f0aea14ac26192808d0b41bc1e78685038e3d3c68b8f1101d633b268bc2151a1f3e142ad8c4499db41bc83881a30d0a071c7a781cb20b2183c1e782291bce0d3431187dd2cbd1a16838906f0c1e05d41e782291d4203c4119885310aa48746448ced0c461a14788808f29c2547ca5984fd0986419483583732d22198a342c857244a08547c286850ab641ac87184c3190133b68378175079e41c430780f104662154644906d092654846af8f11042a394a065c3cf0316032c07880eb19fa3a8478882a7038e072c10a90131e9e41641ac8f848197129c83883cf19da3e141c0821520be3c443028d0f10a648741c29031293e0bd40478ea10212006c14380ca9a1f0f3c119816d19aa07247a74ceda0e2341c0e385451d424194676907109aa3224a4a951f09223c446ae90729a0f3d3c1e7944e9a0741c4837860f079e085478880eb1abd33f607c80eb20da2a0c78843cf879e07bc7c248b59e9e071c75043cf83c208a445a81f303d207d47888faf20be0e0480b8123070208a470383cf1cea3dbc7e3854d0a5a496c71380831a05335e07380de916b07d482f8cd702fe07840f981e91e223ebc09192af272e1594988906b0aae07cc78881e91f5e027c0f082291d42381c11783cf037e16d48388e83116a41b266bc1f50702417a62dcdfb02ea05cc0b3816d20de41447c28f4f1883563c1c3837d0a8e159439e4c3f81d63c44188943298730e0466a4c37a88e3a0c48a4867855e275a151c60509f502ee15682af20a20aa480982a3206208a405d906509aa3a8412a8863107240a461b4255848a30fc9d08f4e81770ab4261886718721514837860f055a0abc82881730552404c01d82a3206201341438c3f1d4203c405d82551be241aa61fc1d320b20d4c9684c3989860ab415790510552404c1519031048a3d3c9d0886785460ab4818804d055e41441549013050e021404080730d32219a61bd5511e9d219e431883910ce231c0b9803b06e641acaa88f4f0a8a270483780630c1e15642c04255855a0aa480982a320620914143825493831514837860f0177122405d950f00ba3e140f085572b1d143679a8f270a1a3cba056ce811cd63a0405644e1857a0fa4aa190f90697068c163c1af134d055e0ab87810b1e15ca124cfd903e63c52123c55b1abd04861a583e9057a45a48d882a5018a1f1c4e08c41024230e41f48c372722068c01491b10f8e41f415e916904920314276824726021382123cc41024230e461b8029057a0fa49c881a323621f1c83e82c722d2091c12480c509da13840e08e5f200e30fa270d11f03be05042a285490a8247bc7fa84e1161e2acc57a83e32155310661c83e9186e0af48b482492b32447c8d880c50f8e1ff437f83310df61d443ba84ed0ffe116c7964c3fa6c20e724d3cdc9134d048606283e9145646c461b939103460d2c61c8c4102420c1c472814103be401c62d93610fca1b02090c0c5188213b422d83e923620af48b48c3704920b1c9c881a3187230fc88f825f228e05040ef93012b320482627c10b1d1531061a583e9057a45a48d882a5018a1f1c4e0cc4f138215340a08d3e93833f744e08185141a077a61fd11f034e0fa43e38e5f03be0504ac7901f19fa102c06a87fd12e904861f482bd22d246c41528120987b08a471b86132c99048609087fc98730fa415e916923620a940628c39047a38b42898c3b88b613b261cc3e9057a45a48d882a5018a56e40a0851324fe13b21a5c6bd24ae1bdc8d841a78696069c8824c37857a0fa40628a71260930d63728a41065a1c1a34ac695079e3e2a1f7c3ef0bce2b825bcc3d9038a440a2c9cb7911fa353c3a8859323fd23f647e87fb0a2e30943d4861e984b1dd43fd94dc91fb30943fd851721ee46e447e859d039a4d82612c7fb0a2e5caa5f7c58d17dd2f6e269881e9723214c2c080630465292681f85b692575d4442a40cba43a206c49580ca92ff12ac04582af2ded221e4bf89f68ee3221c1d684328e23014c52444998a5611f43c18d090ea2126428086890a9512663c18d0908fa14ac35d875123d2152c24c866308c61dc41c295b08dd70fcc1fa87e70dd62a8a387c29101ee0c9499e94a48e1b0f7c159870f0e1a1c444409246968b19d491d47f9a23e335a3edc24f13590b861f78c3f05c21fe41f79165187d0fbe3ed83ef18821f2461c4ad3a95e15323edc3ef18820b84207c7f50749)) (q (ReplayFast.packedGroup 6 0x57c7d79357022e024c0fd90590782106c09a819720a201844278851070a21b441690310626007417a91a92ca6175c59a41fb9f5e024c08b81e1001608dc0e88ea120e2338c2d7906d0332213c428883710464d64a8f906f09865bea091d05f02f6002c12093b901ce04148368ea102463ebc0fd8ce320e104d60fd83c10836065c8288851070a20b4a4f90308247023c063905f038a41c482c952108362074828921d070a40c47f3949e8197032c8288123039e41641c58ed08247032c8288dfb023e05ec0918211203e073406a838f1d4241bc8389031074205dc0268037042205ec00591332772039c07f906d1e22416ca904123a0be032c82881cf08364162065cdfb03823ebc005838120be032c62081cf06fa41bc838905907a60f040ff86011589032e1078f110702417c0e08faf070a40c417a81cd19f23a82005c00b1f0a04d40b1812320de05d40b88fd31e9e047c065823902c1032e0058f85026a048c837817720a20e04091813520de032c0ba8fd3201a08e40658135024641bc0bb905102e23d3c0ba8fd300163e140e796cb06fa41641e987dd2015048e09a81231fa605cc828800b1f0a05b47a78dfb13c1048e11c861902461624065900d20e23ebc2d7813502c6002c7c281610226049c2db868a824704d40058f850b12563c1c08f4f02de4142065c13500163e140658fd303823d3c0b7905107025d5c7f380cb02463f4a065c0cb0aae002c7c2813500ce316c2c48d02824704d4838800b1f0a070403d81c31e9e3c44750817120de1864671906c8197002c7c28123026a058c26881611fa6188c31281730196414209ac00b1f0a04d4837836d1fa608047d786250446085c06580d28447002c7c2813520de08047d7817f0b124aba100c5f90bfe0db47e983cf044608043388f108bf304d4837800b1f0a17e42ff836d1fa60f3c111820110de3c42100c0eb040213ea111d071026a41bc2fc85af06da3f4c1e7800b1f0a17fc111886f1e22024c27d84fd10a641ac425939702260662437c10301be009cb6095a68447088c338c00b1f0a04d4837836d031e17e483885af10de05fc54181030436014c6fd8159118a0df41c283870eae0a9c3388f75231a34ac3ff86511aae32fa462c36d01a521be10d856729ae00aca388d5d01a5088e838813520de16bc0c7836d1fa60f3c0058f850bfe3c44111809309f613f4429906b1096206c2b38f470332195c1c78381001e40c41d082728bf318941b6c13520de162409a906f0c3241b40058f8520e2014c2688faf0b5e17e47a7811706da4f940168027148e1a2c0fe94f91e211a2e0058f85024e41b48388dfb12b63a840e890590d162ac43af89e513051a2e1f1916516090db60f0820f1e223ff404984f706da03322fcc00b0d163e1209ac00b1f0a04d47a785110bf21a2e11c958e8bf3002c7c281351e9e14442bd85570c3e17fc2fc85810906125c51d9073055207340e782e28bf3002c7c28dfb038241c47d785af02f2047c2ff88bd117e23442e385c90f9217e480f81cd039e3a8482c84d520ca150433f838b0686403480545f990d2212c2ab90710b5e002c7c285ff03c208440cd85f907f2417a12ac2f520620e1406941358af6188c09a857b00163e1402985ff0c3e35b4839849704aa155ca3d85811f5e231445f8381041221bc3db838520be40c41478131001e09bc9d182e520563c4212ad073092e41c40058f850bfe13447d79359022e16bca3d88330ab2212c835849b04aa0784107819901263c4212ad34327c904d6828825526b23ebc288813506aa071482c45878a5647f2288c57b0c4509562bd862320a2144475085ff107a231c2c390731072218c2bd861f020a002c7c2817b095228ec6a982a92062095480945118bfe20f446385870f6e215441c886300163e14288868b00c603c407485811fa63c442ab820f23f21564835468ba0e6002c7c285ff114a1a2c7e948a5879e08ca345c4a902f6043451d8d53055240c4809835725a114462bd861e873f086c66a41958702381a005c1950015079e83684931f5e07347508fe30122134c0578825117614420cac39f1e9e41c40f38faf0236065483681f90b5e256c0e68ea0873f41c40ca861f02ca079c7d7811b026220f446b819520da17fc0c481f90b5e51cc71d895b0aae158426184cd1d4241ac83281051bee1a2c90441e783ce0c460e08f4e83cf41c40ca906d2eae3c440b28115061a06d69979520832b17fc30c906f20e205ac2ad81e720ca123c6ee81951e9e3ebc0da942700224ffc26a830d83863a820f3c1e7087e051c33196af29f9079e30c906f0bfe41ac2448ddd1e9e07042ff861920de41ac2448ddd1e9e06d42ad88a51f5d06d60fc81c11f5d002e7e983cf20e217fc31186250016079c788830d20ca0c447a781c71d4226dc26a81b510a90c4604f83cf022a4f2c0788ea10396335410c950a861b0c342a2830b1e9e20cc41f8d5a861b155c2b0906b087e53f2185c54526823d3a0f3c167079e41c407582a310a6215490e8c8903ce3a8404794e1296613f48328f0120d5079e83880eb03cb071c05dd3a51e9d002e7d7811b1fa641c42d7800b1d4226dc04881e480175adc005408d8442087ca19830b06220e7a005c5ff20e23f4c7d785af001604240a3808d01761aac835859f14ed02ee7d78fd31bf6) (q (ReplayFast.packedGroup 6 0x23601e8faf03c202340e08fca811b04ac1d1803d1f5e3f4c70380858392341a01ec03d0256020404481e1001602340bb82851fa600747c28169010a0734750907101220c348a0854510d50c362ab85af26310a1604684c3025607840b9830d1d42065c40f40858746021404080730112002c7a78ddb0ea216348258de3050a1322186c0c5011905de04684c302560e8c8378177061a3e1400e83c11d420db442a87b707a50f0600e8fd303c2182440f436d803a3f4c0f0907106da1f5a186c12b20de023426183a3061a3f4c1e08c890f6e0bdc75083d3a6b240a47a743c18256046c0f083c0861b046c0f0830d078321044dd430d99121edc42683051d42547c788821300c10c160e693591e9d09165ed9070829f52947a7408d829e3a84095808d1fa605cc040808903c2002c838852120da386c5ed414f825602347e98173031e00f404481e120e218142d78a49001628e451e8c43050e02249998c7320da1424282950e811b04ac0f0801d02463e140468f11042626ec42087b7109a018475081d1039a41644ca8f4e80c3048c0c7806120e10236095801d1f0a05a40918287010202240f0800b011a3a844dd921b1082211464483050a42547c282906c811b00747c281e103a2073482c804f9e9e0d54b03403d83c241ac0278faf007a3f4c095801d1f0a046c046814f1d4241c4420884d0b5e0914109905f03a2066c1e09058829f04ac835803d1fa6013c7d7801d1f0a05a4838814781223932046c01d1f0a07844dd403d809e04ac0b98faf011a41ac040808903c2002c838803d1e220f4c290906c807b00f4750804f1f5e0244095817320d6051c7268f84828f04ac11483a3028d00f6114812b0746053c7c2830d20e204ac0b9804f1f5e41ac0f080eb07a641b4100803d20c90f4e1e992212a2500f60958173050e0784302803c829f04ac0f082290746381c0e98fca809f41ac09583a308363e140b484c7009e3ffc750404f825641ac20d8f8502d2131c7e9814f20e2013c143803701e2135483289c11a0d131e7c281e10386082c7508f1109fa1584673441b82560e8c00e8e18811b41ac09583a3011a007420d8e191f5d106e00e8fd3025605cc83884c307460a1c1b68605003a3f4c0f0881f04663a8442c88a9007a419410094b720d900f6027803d090a543a1b6c01d1fa603ac186cf11028f086c069408da0e2130c835812b03c237ec7c28169028e3f4c0a78faf0c0a207c3558ea101f20234836414f9f0a3f4c0958169074607842b0814f1e220864069414fa0e203ac151892b21c622d20a3c12b1f0a05a483581e1028e3c441b68faf0ac213f40a78845105a5384186436d828e41c483582459e22024c0958f8502d239320a3c12b1f0a05a483884c320d60784109820b1f5e158408d814f108221244268891026a41b40308ea104024194a4581cd1e9d01867d7809100c104d60f0951d09e241aa095c287010a020404481e120a2276c15382af02563f4c09a8147048a0db420d8f7520da03e4809803b2062013400590711c36543c0ba816d20de3d3c2a285471aae56cc329866f19a5106e83680f9055e051c153901300760204044808513b640c40268287001641c470d950f02ea05b48378f4f0a8a151c8328d570ca63a5a1b6d05102563f4c122906d01f20abc09a8147054e404c01d8081011202144ed9031009a0a1c0f0836d239621641e9d04d20e10db604080730112002c0b381751f0a41bc49d8dd0848b41441578135028e04ac7e982a7202600ec0408089010a276c818804d050e002c10090651aae4ccc261870320e218fc37294331e2203ac122952f125a10e42ab844f19f6226c83788110ace059c7c24245a0e641ac7ba843b0d0255742274223838e3eba100c00b11b9051e839800b092a124483688dd20c904d6828812b1fa63a8407882a7202600ec0408089010a276c818804d055e41cc14381e1040241bc0a3849120ca15140eb8545026a04ac7e982171a0e3e120a3c1e1050e41440408089010a276c818804d054e404c01d812b1fa63a840788135028e543c0cbc60520e1051e7e9816707023e1209ac12b1fa63a8407882a7202600ec0408089010a276c8188245009a0abc839828703c2417c09a8f11028e3e1410a8faf040241bc1b6822302da3d3c2a29065032e2084430955886db1244245906506b341ac21f856729ad088e09a8f1101e240c4026800b100e19f4a87881b0986182c139906d19023dd2100c175092e1824a87414783c20abc153901302563f4c75080f120e6059c0a3906f28fe21140fdc55b029d051e0b381471d4203c415790730102022404289db20620a9c1438fcd202600ec02685451d3a41920cbd4451d4104d60789031011e527c415886d274504ae0408089010a276c81881e10256082c0e1820d1e22131c750412b824600747c281e11f5e04ac0e781d11e9e3a848388165012216bc0cc884f10864bc2095c01d1f0a0a9c80981e120b204ac1ac8f4e825707346824123803a3e1408d811506223eba065cf4f0906129c250849b20de41948358171087613f42ac812a80c33ebc8069060803b032c7a7803902f6002c6fd8e8d00b63c4400e821122664ee40738105070241b4750905102de41c41c7838b2a420e844108c65102900760058e8d1e22417c0658f4f0016031c09181e10412) (ReplayFast.packedGroup 6 0x3a84078801118b60f3c1198855191200f47d7801320de08a46fd812f03be02147c280cb011b0284788408580ca3a84078808c80cb0044988801320de0f3c008800b1e22019404284fd0ec241ac92c93cf1e8d0216032803d1f5e071c009906f001606a404284a7018a4cca042cf4f20e23c44075801320de00448368e1b1afe4e5c6dd8f8480cb00f47d781c71e9e41c478880eb0022316c1e78826807b00f4009906f0022316c1e78065010a3c4404990710a8a419405b81970466074c42a8fd11d4102de0329071010a3c440088c5b079e002c82c81970fba063c4ae864119aa2c3c0a283f30f9a2acca808ac513ea46c447f4085810a41b40088c5b079e41c470d8bdb1a2d02160088dfb014101967a78117079e065c9e5403d81e23a8400880eb1e22025c66b40138c12004462d83cf0026155c2ac906b007a08cc42a87b70ab63e14ac78f4f0af6152405d403d802203e4075906d23f23c42009c57b0c12002c1e7801100262bd201ac849107e231c5c84013879e004400590710a920674a758fae802300d47e9803d00221a147d7401180263c4405b906d006a3f4c0328ea1010a322401e906f00223e1400582f709863204835855d0c125e4205bc03d20de124c01a8fd30c26019475080f100223e140f0824680cb019401e906f0022394a032c0b71092231c01e906f006a3f4c0088f8502ce07840328faf1ac641b4100906520e2123c307858080cb00f403240b780223e1401a8fd303c2242c32182231e9d0216420803d20de00d47e980111f0a059c0f081fa807b00f401a81971fa500f60088f8500263c4401e81e1010a41b4541818503163d3ca2880111f0a3d3c08a9051006a3f4c420883f0f6e214ca299059016e03c475081cb017752947d740b780223e140098f11006a3f4c211866720be08647d7408d82ce24ac452408580223e140428f4f022a00d47e980f903c24f2a042c0131e2200d47e980851f5e08640464085830a00d47e980111f0a059c0f080851d42207c267814e810b00447c280131e2200d47e9803d01fa38cc53b84a320d641942b094cf26fa190a008c0131e2200d47e9803d010a3d3c0bc80bb19fa2a0c836860b20e2004407e8e3314ee120c251906b20ca13c421d84cd0a1622dc44e80b68023004c78882151f5e00d410d80851e9e02ec7e98179007a2a0c836860b20e216bc67e905f03c23a845ed84d312b6019c17b8011104220744128545113a212c45d88d720ca066c28585cb083e113c1e284f509de1bc205dc0131e2208547d780351fa6078483781750c12031c83680bb048a3a8205dd06f018e41b424980bb00263c4401a8fd30c1202147a7805103c2002c6af85572032074c04c40c78176004c78880351fa618240428f4f02f2014401e81e10206022c241849b20d615646af40bb80263c4401a8fd3010a3d3c0bc821b00a200f407380f901e2022c8368ea109521284a1981d3028a45c4abb4085806a3f4c097808501f203c48368ea10402153401a8fd3007a05fc67e4085810a004c78880351fa605b410d803d03c208cc06986090c1605f48378a8320d9021601a8fd300263c4410a8faf2a962152009c0131f5e00d47e980eb010a085c7c280c7039202ec83840c7806a3f4c0098faf010a085c7c280eb20e2079401a8fd300263ebc04282171f0a059c83882a310aa322406380eb026a077a0a7c54520c902160098faf006a3f4c042808d83923352042cf4f010a0232065c0eb039641c47508605011e52cc85f906509fa0d62042c853243a004c7d780851f0a00d47e981e119aa072c75080cb1311023601a8fd302da0232042c0131f5e00d47e9808519a904d60e3854520e23a84832808f296504ae08a956a818f004c7d78065806a1a147e94013806a004c0c780c7043d004e09580351fa6004c0b9934e802704ac1f980650026063c01a8fd303c2002c83894c7054618142d7885310aa212c4688145033638ec2e487bb176d04ae009818f018e00d482f82550439019601a8fd31e9e05b408b87ed00c9032e01a825520bd004e0f080351fa626344158843002601847c24013802600d47e9898d01960e1482840cba43a214c01a8fd302e60232032c035029e3f4a009d031019600d47e9898d105621b44c89013113a00f4032806702ea05b40b9882f20de3d3c8288243002615141b582692a0a4192065c0351fa6263490e8853011b0a8c838406182ce4bc201ac01d1f0a00f401a906f031201847d7808d1e22014407f8a8314ee022c836906b0946158483294cf1132236c09a9070811b00d4837801d1f0a00f4046856120d6015c24e8a78811b031c030803520de078404684a7094612746e1408d807a29e4030801d1f0a3ebc08d81e100ae41ac27e808d108a0542046c82d114e5384a8981531d4241b4100906480c30c441058f1100c241b427b8ffd006a41bc00e8f85007a07840b2811512aa41ac02b849d25663a8497594e080c3083482f820b1e2200d48378189003a3e1401e810d094e29dc730808b20d640c4189856105ea15dc4bd403580c23ebc0e082350069018600e8f850ab6078408d8079108232243db884d060a3a8403082131a023c4201ac20d20be082c788801d1f0a156c2bd803d1e9e045401a906d021a032c0458e610e2240c418982f512f500f601e808d1f0900f601e841b1f5d)))) (q (q (ReplayFast.packedGroup 6 0x2c3c00280250046001458487470d9a138456283df0dc62a8c1fa803b156622842968afd23262b9a01dc62b09c22b144ae875911162b9c4d78afd18b22582012cb0f000a2c2436684e1158a0f7c56b802515460fd415996a50d9a22842968afd0d9e24943de8388804b2c3c00280238826221419f82eb06520ae48138fcf26220fac16f400589c22b141ef877b0f8625743ad88d9067e1d040118ab322160cd401293af003a0fcc1fa86eb154600148508ad6800b443423080c50df61be45398004804b248c48e887b11c244942178759049e2a8c32783490cea580c585402392ba29b200ec74909c22b141f0895d0d5a1b4436683c715ae2c24444887b126d004e24488348023004c79080571e56014c7708011039e07440e28ecb1cee3cd47748165028d00460098f2100223c6402b8f2b00aa3c340298ee100b63bfc0b3801d004a008c765836903a6072473b8ee9009e018401b803d108a3c1414491ca804b3f5c07b82d70015008e029944f1dc100760298ff48027004c77f801d039a3b2c0298ee100460d344cc8839113e015c79580551e1a009403a82a11e0a099c06284631e4e143401d854c8047004c77f801d0386073476583db00223c6402a8f0d00a63b841508f05123e4594011805d127a276202ed1a706f64412011c0131dfe00740e18f3522ca03141f189b91336170ca6389a4803b004c77f80571e5639dc00e81c11dd23cd471480231e4e121421d84d5089a227441080b0804700740a280531dc2004c77f801d03823ba408d80111e32015c795807100e6013c2a28f310aba0e3200ece7707b6015c79580551e1a014c77080231d960a84782801d00ba247caab87551e6e1964af289b107c629fa02ec0531dc201547868ecb05423c1401280751a820d344cc88391046017423184c301663a0407984dd00161bdc165405d9d96014c77080551e1a0a8478280111e320d8c1ed9298803b014c77080551e1a0a840098eff003a0d3402e401d80a63b8402a8f0d05423c1400e891e80bb015c7958f27090a014c77081651cee00444cc8833107220f44518823113e231c056803b1e62157490a858308e25b44228403b80ae3cac0298ee102ca04549c784c32961007679380531dc2059408a80571e5618e46d2813080270f6c1148013003a3c1401d8e771fae077c01ec037123e18e40298ee102ce015c79580551e1a016c01e8f270c96151479b8f351e620a3c2ae9264807b015c795804f006e016c21d84511136204401e80688077007478282d50856002a00ec0531dc20154786801d1e4e00ec02e82a11d95017602b8f2b00a63b840e3804f0a8a3cd47748f310aba183c6ef403b803a3c9c02a8f0d051200ec0298ee102ce015c795805b1fae0a84765804f0a8a3cd4798855d0c1e017200ec0551e1a0a240298ee102ce015c795805b090a007473b8fd721ca00f626a8f34803b015478682890452014c770801d1d96071c79a81e3007a3cbc3088eb8807b08a4029801d1d96071c0f18ee900ae3cac24280551e1a0a2401d8ee102ce016c0308847108a21948e5955901ee3cdc37e800a803b0154786805305423b82009c0551e1a014c77081451d96004c7eb80f700160b541508f0480270d340298ee1028a3b2c4cc88390f6e00e40b3822907b6004478c80571e560154786805b20ae3cdc0098f0506c60074408828b00160b540ef401d80ae3cac03880731a82121424384891e4e3cbc798864b0f2a1ffa009c34d00a63b840a28ecb133220e4431805525a23c32008c0531dc2004c00e803d00223b2a027c48509123c9c2a28f30807b051400e801300a601c4037807313421e0493a401d803a3c1401e82d905aa3c84213800a807b0d34011801d1e0a004c02a80531e1a0a34770816900ae3cac02d8e77006e00f4765814d06aa211479082d3001603cc67f8d93090a3cdcaab8f26807b39dc0298ee102d2015c7958f35007a3bfc0e081471dd100f601e84291e4100f600e8f0507460b4c9fc401d8026014c770816906ae0d4c7658f21039e074c0e48eff1cee3f5c77481e31e6a38a49028643263221042df90de8027014c77080570ac23caa008d2c50299002e0098fd3003a002c0088f8503f23eba008c0131fa600747c2800b04065d5c788400b80163d3c01e906f00263f4c00e8d0e8017002c0098fd30022060402780131fa60704838803d20de140c30681e6807b41c40098fd30312004400593b9007a180c8364065820a58fa01ec0131fa60624008800b007a013e9dc906c807b004c7e9801d1f0a00f4828806520b202140e6804e810b140c008800b1d42134caf78ad680cb140c0098fd3003a3e14008800b038a07447d78ea101223f8c26980af15ae20842768837061500f60098fd3003a3e14008800b007a07440e794e71d423d3c0918f1102ca06d201ec5030022002c0098fd3007a2b5c26980651d4100f60098fd30022002c01e806509da15140ee4065820a44c201ec0131fa6070caf740138022002c11483cf002641bc0328ea1010a41b401e90711c36134c56b8fc303bd00f6042934d007a3ebc0e48f4f010a41b40328ea101e2004462d83cf20e2134c2ba4085a0e218140328ea101e2004462d83cf1bf608cc42a8c89010a3d3c063951f0119031e83880651d42004c83784d5029d02ee0c291ef016f0e2c06a408580ca) (q (ReplayFast.packedGroup 6 0x11c138c77b2045011e1388285008e01c4037805100a601cc03a96c11fea28dca62824714aa178c510428580a20044023821b00e201bc029807300ea08e430c94c504063e72138c04700e201bc03980751442144411c94c504320a12122c7790541088e10d806f00ea05ae92d8520808f0c3402380510022559c50e936f12ce0324489898e808f4f3cb108057008e289cac38a5b141e11ac02a904500de086c03a852100a200440b586fd00160bb4489898082d7561c52d82232b0e443495a876f2389011e02b8053048a0c4cac3821b00e201d451682710b5228bc3a082f1140e1b8c02385c1144a4eb48cb8fc512c24ecc4e28a29031e0ac44d083350d9a0f841e6404789860144008805700aa011c029807320923e7c867915321ae11a423386fd106205ac00590c701da0a2c6e742f1843601bc03a852084e3086c03780750a420c4c028801104361b8c9e08a0714521b3417885c1144a4d9c9d68fc512c225444e2818f05620324138897b2c8e2682178d3c114521b34ac38a2d140e1b5c31687b900a2004402b80552092433c8a982f709f21bf449288eb05620bc47a2897a86270c4c0298f9f00ae158486742f7a7820bda189d6210b82015c02983131f2e3e743078f7d2b0e086c038806f00ea14841a995d927710c4e2e0958700a2004410d806f00ea0c4c2af85630aba397429086e306a64eb48cb93b312c20ac41ab846b09f213fc4e986f114dd0d5e4e18a13133e1b3440c4353948a11ac505431380ae1804866431180ae014c74a430d861a593c51b430d861a29542e78a6a861b086c03780750a4257645108051002201c4037807300ea5314064898713250c2e2e98a0e85eb17a44a641b1834606c2111c05700aa014c86890470aba3a9210ec77b08160bd210dc21d00ae01446ba82232a762884185821b141d0c2ea9d8a210b26281c20b85e5048e282a111c22300ae01446ba8219140e189411c8417129a28842f3830b1415088e02b80511aea283c1868a07279e088c510430d8bb6173c144894c861758a403a8f810616281c038805700a2014c4a6877b2e6e23942d48a0f187a4002185c05700a235d2182d47910ba264217bc05724d6433c514922314dd0bd61a1922a85974ab44a242a18a565e2a12ad11f1529087610e87f5043a447c028805304aa287450782a1129a216c38982cb138606bc50585c1210d0b2e0298051129a1c4c5078021003e0efc0df96290bb6281a150c255141e0874b0d8a070b9e0a269b38a0a84ab087402b805304aa0a2415085d72c4215c49b38a248543177c4ac96290bae2542144ca3f2c52289c9b385f10009095610e805700a617442f18a27048b1de4a48421d848a08742f182a1223e0874144824504aa015c0288a270b821a4a12ad11f04aa0a8610e8245054208642f48a36854308742f18244851309142f48a94843b447c10e87110b12095644187fc843b0954144821d147d0a26122828914aa17bc5124289848a01c4037807300ea091c14494c50bde2542144c5f5050b17c451b4269848e105a12ac5ff043a1f3a123c05100a608e4b774245944209145078247141608649b38416848f288410c85e5140d091651085ff044708742e98a0a843b531c0d2883a8437220c2ec8a0684331624388420b80ae015437092e684030144029871283f7496c29987c50b1a1d4423a847d0a021a242d941e7a6c249f42a6856f03cb1d6c1b941e38c3e188c0e08586836b1fd4b9b862303824d820cdc5f50bd633420cbcff703d23f020c2c43111c642820bbc3a90e821d9c1ef8939112a24443b88431086643d4b9690f301ee125cb15414f829e400a0a8c677238e053e1d18970829b1d7c51a873c828f02e4a924135826a02ccb2f413581624d9c80585df2029048e371896081a702c49b3900b17e602cc2ef965e81675a3405980b1a6ce02c41ef83e31706034c091900b0bbe5bc4b2f4123acf2034e1f183df170a2e0c9b385f12015032e24c8474816302cc1f183df170602cc058920e81674d9c0598ba9016602c405b40b387ba308c0599014818f483c47440b7a41e2f5a059d367016317d480540af8dee5a3a056cff303863ad2046c0ad177a4d9c55b808d233a2f52046c0ad177a2adc0469677176217c45d340ada2de2f5404680ad279e2ec2056c5e3174d0236056808d067d02b60568bbd0fea45bc5ea40ad811a0cfc05687f517a902b65d380ad0bde2ec2056d6790bea2ada046c08d156e177c5d3408d8bfe021688f97270ff901a62cf971080c315c4392852b2d9247fa02ec393016d016e1ff83f717cd013e117928e807b12ec0138c51017a13a201dc00313de037a011c52d114100768ed87d0800b447c4ae803b161200145368ab2800b138456280051622008c5518403161e0cd41f0801d036d00ee2708ac5000a2c440118aa3161e009636684c4804700145888b0f09c22b140118ad70da20094584874725360f7c6c687d11616248c35b934b11c20cfc33a87632e5a55848018ab306660e8c0a28970804b2c3c0118ad70da200145888025067e00ec35b8b0a80771da431684e1158a5dbc40c93bf1565009656b86d109c22b143a087630692458c5854023800a2c444ae802316121d6c883910d08c20aa457385ef15ea47fc2c78d3f2b82498a011c005161e13845628b110d62063c7e29658800b) (ReplayFast.packedGroup 6 0x142e01184f88a133d5c450916089f302cc27c8b38836b166c02840b38166034c59a8223036a13fe0a2875f276613a62cd8f508167034c59a80b3036b2cdc2f18b32816714142748b410fe22cfc0598b2701a62cd43b394c724b62cc4850892311c243cc2bd81b489d3034c59a85ef1665034e28484e91676034c59c96f116661b342828b410ec61d0436d96cb164e0f8c285917889d313fc59880d316725bc45a08b330bd22cdcba086d10a5614143b187410a22144c8bc936509d1144e3e486690165144627f8b3101a62ce4b788b41166617a459b86d10a0a1d8c3e486750b0a2c9c09a97532e59142eb9084e889ff034c8b68b3881a713e42858b410dc614ccb3483f30a2224a440680d30a2610cc11784fe8a2714141d488a1164d034e29987c91142034a288c50525125554598450d90124a2492d8b308a17177459945058a16143459a85052cf22cda282cb3d0a0a2d042f48b328a1b2cf42828b410a1a176459c450d967a14142868b35166617bc5a0450dae42142e59e8b330a0a2d042fa8a988a13447c59f4505966614145468b388a0b14142e88b368a0b4d9c0fd8a99166a17c459944ffa6ce2a6227ccb370ba22cca13cc27923e513d61ff83f9159513be38f952689d304e489d44e185763dc20b5c02b004e02e40b544c787ee10ca24cc5d30bd230a2238c17b11c911a619d875f2b1e53d44fb446788320e5a231c17b27710b3e0d28920848b0914167445382be57e203bd57f00ed114611783f7086624e444a444f866a0fe41ee8a5d12dd08ee3a486d1129105363b187410476244497b90ff101216bc95440118022053201ec01100791136008897e831b00440c641218022048221dc011186910a60088c5888470044628441f80222e6220dc0110f59105e008872287a7004422941878022061a1e7c0111b7d0f36008859882ab00440aa43cb80221a620dcc01103710f0600891ec871b00448e64099802202621c4c0111a7d0db60088d7086d300444fd432d80220cb21b1c011228d0d660088d2a86af0044acb435380223dfa1a5c0111f0d0d060088e2c86270044326431180222432186c01113910c2e0088936861300444af40438022010a182c0110ead0bde0088b0c85eb004453e42f1802229e2165c01113a90a8600885bc836700440d9429580222362144c01114e1050e0088142850b004453342698022298212ac0112ce5091e008962c848b004452b405980220162118c0110a25089e008875c84470044536421f8022291a10ec0111455086e0088a4084330044518420b802208c2100c0111445068e0088a1e82d7004450d40ad80222862047c0111429022e00891c880ef004429b4075802224ea039c0110b4d01c60088a0c80df004448040578022281202ac01113d9014e00889e88067004401940518022022a023c1ef1de5008637186ca8023011c00885570bca105c2f7828880230044023964f140e17a4a638a24803f1d8cab040118022014402387e10696011c4e185dd139500460288011031e011c1fc801f223e014c95d91dd126a467c105802080a7011c4d489b90bc217044a181a5134900860238a7f14b617842e08a45034a258a00fc01f0022011c028818f0d620c24038806f00e601d411183412212240c52c401f87d6004418483bf00a2011c02b80550042007c0a28223068206fc06281df052a08342bb8a3280a301440238053043217a450340538432011c1348a2480a3011c2ab8269052a011a008c05100a60044843801103c2011c10d805700a604b42b884168023086c038806f00ae014c0088229038201dc047820d025a09042b8861d06222542047c05700a2014c0568f5d1f2642dc791808f01d204540b2856109fa4bf40664077802207140238077034a068c1f9805700aa0fe44e385770bca271203bc3fd07f224fc8df89448023011c008807707e60fe416540778022011c3f0807100de01cc03a807712b206bc0b58227083105ae02b8051216e3c8c27e894c80ef004417a80468023011c0d281a30022271c2f489c2802306940c780470022447c100807702d628fa100d11f23ba24a4023821b0a2e080452689e70da25d22100c5e9040105ae2ee8a0a8023568c1f9816b0022011c2f4830a80ef01dc2e98a6282d7011c02a92bb134a0c241f58a4d07be1ac41e5903914860c14133901a802317fc0b5804700a2014c008900f1f3e03ac2f4816704664364429420180ee28720b5c0470436015c02986170ae217940b592bb061226820b5c0771465011e10d807100de015c028805300e601d4023816b0402187430b8571146e08745018245210e531412395a3043e29541f9818f034612cc29285b113ba233446591dd124e4aa412a421d82d608740b5820104362884023861700ae014c2b885e3146d09160b58a03048a29542e18254848b011c10d82010c3a0144029861700e201cc037807502d6091ca6285cd0df21fec76f8a910f0a4ecc1de8ed2843b496c52a420182d6011c10d806f00ae015402880750402087437f86f30df21fdc54a8521048a4ba48d8899313ba0fd41ef880f137a0fac5e64245808e05ac10087f7152a29ac2e0822314a9087602b897d150d08060b59723008d05ae023821d2e4e1fd4b10806f0fea086c03a824502d601c403782410042007c0df8201000a25642e78950808f))) (q (ReplayFast.packedGroup 6 0xa9483d8f5b2039019e0078fef01a2017c03340d18b1a15942b48117001e3fbc712817302da41ec7ac8c410a8e1cf41b28f3a80cf003c7f7805d0ace428c08b8557024a05fc06890b080c7159c851856902fe155c0078fef1c4a018c0338487090a42a484f85450ffe150c858860501a20d0c1a2821f0251049600781271fdd045e00796c081a30784017800f1fde08cc4298859243a21a42fb85af1f6a085c10a909d1e42148c068848b05de42cc1009058805f00bc08b81250ace04c485184fd1e4208540bd4125801e188c0924131805e04c408b8567214613f4790931113e20772098c117024a003c854862709e2159c8514117824a003c311802f001e045ca4981d8822f04942ff800f1fde00bc7ac816d03c2045c10b8215213a3c8407584f709fa42a4851849b08fe13ec429921d0c464f2c00481df293e042481e827d1b45045e0f081250bfe003c7f7802f1eb23ed408b8171026105ee00781d8826300bc7ac8fb5022e003c0f081250bfe06547f74125805e3d640078fef026207840ac81251f6a045c0bd8195a09e42a20bdcf5902e3017c9e54125824a04c40d28dfe82b3003c02e8fee826304940078fef00ba003c00291eb11f25972092c00f1fde057c09290ad0c12049e002965d03ea4274a338194824b057c7128567214613c427e90a901423c82074d01900f500be01785470a7e003c71289e501c30d3c4a0402f805e003c0af936f0c4601ee9b387ce80bf389407b80f101d641647598f2101c250cc26f82fc805f003c7f7802f00bb1814858402fab1e003c01790a900ba5974b60800480bb003c98889f103b500beac7800f1fde140c27884f721463c842b38627000a07d40f4909d1f6a0e046a38e06801f0174856802f001e42a4303805f038201ec27884f721463c842b580ff041e4b1c71385bb1226187cb2d407b80be07047da805d215a003c85484930c0e07348588eb300cb134c07a8e1729e1017e02e90ad1eb205c400790a90926181c01785570b0222fc644805f1f6a070c03d8eb31e425484858405fa15a3d642ab90a90926181ca3d400f801e118c0af802e801f00bc02e817b00be3ed410481c123de070c75990ad1eb205c42a681e70a56137422a84c3046215bc89f82872eae195c13e8f21207a547c410883710da04c4007827280bf00bc0c7819d216217fc086805d215a01947ac805f0602047c2d7802f02f638940e682392d963acc80f80e90a82427c26a8ad518922e4c0ff83a9213a0e0483d40e987160df4074405f89860174856802f0bfe42c40328f590b5e155c2e388d311aa4894411805f29e2044e0e68eb280bf018c02f858080cb04bc9ac883d03ce235c0ac402f80ba42b42688fb500ca4f94ac7802f024e3d6408985ff024a42c49ac883d11ae47f40acc4c31c750496089805d0c3d044e03284d11f6a017485681132152181c00281fd1d1a3c82089c46300cb13447da805d041e3c840328f59022e42b40b8809303c204c4419884b05250196108820f1e42134402e90ad203242c48d4909d03c2180411c81cd046e3accb298ce305ca42a488884c309aa427c250852080bb017411c805d216201942688fb50b5e186485485ff02f638949f284690226049409385b70b3a056484f87ff070e0e4c074d07b01d242720acd58f1eb216bc24684cd119e171c0ff88d3213a20dc1c0815881d307fc75d40658b120176074815f00ca42c4759805d03ba03a40af8297000a180c09690a8852f01747ac80e90ace428c2b48e2500f63c8427e8207213a0e041c5838f1cbe41ec81e800b074205bc17684e7090a1ffc84f405d81d2057c2b390a30aae389402e81c1213a4d5c7da94c70fba151485881ff0ec2001475e948d213d03a60bd84d101d205846de81e1041e4dbc84e8f21052e3d642a2909f21620aa4759951129ca13f485487cf2146129c52442a981d213440bd8161041e36f484e8297039a3d6214bcf211f6a045c14b936f1f6a1f3c20b94d72146041404981e12bb20a4cb7d8851215220b4a5e4297825e07720acc13102de41ea074c4d11f6a009c14b815929f23acc0178f2103fa03a4a7084fd17f903a67598f2101d25dcc414429782b20192149c1990b5e42c2067d07b0526033c80e412b8a8a427a07ec4210015038604b80fd025603820b1c381085a41ea095c2b9051a0b6c98889b503c20a3400580fd09520aa4b4e82f11c6617fc7f7816301ee10b4119907b10aa060c0be87b71eb204ac7c6428d865250ca067d07b1c4a0a3414b829b207a416406790b2860748b485140cfadba260c181404d809a033a0f3c52b03cd160e0848050853f0aac00dc4a1021e006a045c2ad011501c614f80708aef3e241018f1a88f711ec0fe81f91dad11ee77282031ed111de29585730af2162c23d40ad881602b4881431da3fe198c8c240db8dd20a0c8708453063a11dc06d82688aeb14ec0194571839a13b20f1c19d2b06078a2b1c3e32e5a474485040c78b3e166c30b83630e0902de06380b68abf0fd400e455d8232045c2d8455987d255e22a4c42912c114f629688c08a6f40442ea85df17d5144e88f8c168a2314ccb448010825359f409481d88a1b153c29e854c8a17178c2f38abe8a0b104c44240d381662ce40698b350a0a17645a0450589f202cc59c850501a62cd488f8b3f0a162c9c87a850d1221) (q (ReplayFast.packedGroup 6 0xb04162834714a108ce1b18706842f14ac4e642158b120674ac181e70382106c31041318ff604c43d94211858a27bc1878318841f11ec102820703fe3b32104c207040a3b72100d1d70831018603086c083cb496c94941db9dce080c7b54139827258dc567419f84063c8a0cac1310ff64324384417b8c3658fa0bac2bd2a9e05c60e196b080cf019c000416b835e1b0209ec13d07de31320b3c4911e15045608a8dfc82cb56dc0f981ef1d85058e3a8873d0a7e1ec20aec4a3095648da0accfed1fd1055e8528785214d054e6e992452f76318a010c7c30041052631886c31649050e17085f1186504f617085f30bca2b52098c7fb11fa04c409e879f0d2e143209ec7fb028604c63fd813103061fec09e8b13039e073417a917d05bd04f63a881830ff6042c09e4143a0120c8209ec7750719030e09e80c316ad04f6612859d0ff604c6314851f0a3a01d2061c69f0d420d02013c027005a1e040ae40bd8ebe44d43af925d017a0afc211813d079d02f692e82db05be098c05e80c300a6050a095d3610a9e15340f2866a82530ef48e78370824f1fd4b7c4125855a5ce41a080c5094a0b3208bcb232e7a2c0a089c6732ada19b207ec08301020434085929081f3042418240f187ba1142075c7c50a2103a6062836c80f31d6c03c405f8112017a06dc41101b503863a190ee81ab0fac0b540b18f9202c205dc217017503461ff913a819f0aec13c40cd8a56055a04cc34512ed025e3df92108127060c7d6407988be0f2c88e40679ec60d5484740638612080430f405f8eb6117ca7b865080bb08141038ed4806b174cba3402f8f2650b200dc4ab1aa5000600d80011f1a003486e8f5880370004855801b001e00d47f780cf0bfe00ba00dc01b006b00047c680352c9607e4bab8fb4801f00347ac80011f1a361400790a900023e3402e8fef03de182c002405da9ce003c85480012c96001430190b0806b00347ac8001289e3e32017c0011f1a0034a6a8f58801f003c00681d9025a062485884a7001e3ed40008f8d001a3d640b281e11bb600d484e82131e42024c2d78e4d2dc6428c2ab802e806b0784253810d0312014403a80011f1a00347ac907b2c0e1bbc15280fc801f00d4007855700023e340068f591baa375a01ac00f0aae00347ac80011f1a375c00dcfef000207bc7c6400f80023e3400d90a30ac2003a00dc00d003600be253935b0ea211e200dd0b1001a3d640008f8d1fde07bc302805f29a9003e0068f5900023e346eb81e113e2592a006c00d001e00047c681f900023e3408d802f003600d484f401b803600047c68545215a52241814035801a07347598091216200bc0008f8d0236418c0008f8d033e52ca017d0b110822134006811300023e3408d809120c1006e006800f2162006c84f8557001a00047c681cd1d661354048811b03f216bca47401b8a8a00340898001215a155c0068f8d03823ed485881f90cc1003e0e08fb4801b3fbc02e8fef019e00340008f8d03de059c119885310aa20fc644947d02923ed400481c721623acca59812a801b000485590ad1fde00047c681ef02ce00d403c864300123ed40e390b11d6626dc07893688003000400d958f01d200340078622803700340078623001a0004007809926c2408a006c00f001a0e4c1c38940801b003c7f780cf001a0564712801b0466019c0178f590a8e14fc070402f90aa1edc429921d001a0564000802f001e3fbc9e594a500123ed4066806280cf003c7f78001019e0564006801b046621543db8853243a38941c2837d070240f484e80d51eb24f2ca5280091f6a527c031d4d11e41006e0078fef1c4a05cc0b6907b1eb20df406a400d8002003c7f781e103d2524c7da4001801a427c00090a9001e3fbc03190ad0c1205d407c802f0aae0ebc26690b08003018c856800f1fde05d42ab81170c12003484f848f0b02489442b80012146006c64084fb1e41006e00d800f1fde018c856860902ea155c006909f091e160445f88d1098642c42a681c720d23ed200dc00f1fde018c856860902ea155c006909f091e160445f8eb3292a42c2006c001214615b40078fef00c642b430481170aae00bc00684c3003642a427181df02f2019c14f8c3880cf478419f96750402381a00dc17501f20eba006c001214610fc2b5800f1fde018c85681750c12155c0178e2506e61d6c00d90a901f20ebc0068067012e0b2a033ceb309a642c200dc0012146045c640800d822e003c7f78063215a1824b2e815f000900060078fef00c642b40ba8609022e155c01784650912160445e88bf114632240a9846d213e003403390a90036000423e833e80373fbc26184e31ef63aca000c0672152155c03190ad091200bc0078fef02ea18242c088bd114611b421c8153213e11cc461801b0002033e07b80f101d64164759828d1e41006e143867b019e006c859800b29460a4480e40678aae00bc03190ad0912003c7f781750c12160446188a901f2143a031c557005e003c7f785672146019c854806302da3d642a290b12976427a031c00f1fde019c854860b01f2018c2c58567214605fc2ab812501a2002c09381f502c64272093c11702fe159c2c580672152155c8518063001e3fbc07c860b024a03441cf8004824b00bc0078fef1e425974291885909f503460078fef0c16428c0178d4b0556) (ReplayFast.packedGroup 6 0x10cb4740a9839e05140b180a92c7e08341098309030207342a28363094e12747ee85a12e4645c40008d831aea4c1c544838682c71054b1f40a9ac7e10540544149975e171c1ee8d54815358fc0c081cd041a084c2a2853f088a1aec35f86bd2db21b8405496fb1e8e052422497230f221e9c3768162888b06042a281cd088a5304253946f29620bd436284bb096e1c0c3c887a702c709a40b1444582925c8c17a870484e71dd4222414984e63a1a09ec13d029112a6aa682e32e66561438184a90b05011e10180468aeb02940ee4231818a13ac2768055019e08c20c5c4ab031601421b3c3672d7500463e28575002117e6014802d0c6d106e88f841a8147447c0514149a23e052205bd11f016d04d688f81348bef447c5a645cda23e1c6a2e5d11f1c41172688f900a8b8f447cb2f45bfa23e3e822ded11f2029010688f804082a7447c0a945bba23e23fa2d9d11f0fa90bde88f82f68b63447cb8945a7a23e5af22ccd11f1309161e88f87b48b03447c53a456da23e265a2b5d11f149515a688f8b6a8acf447c5f94565a23e31ba2b0d11f15dd155688f8ba88aa7447c5534551a23e324a2a1d11f1961148e88f8cba8a23447c600450da23e333227ed11f160913ee88f8c0c89f3447c65044f1a23e3322273d11f1791138e88f8cdc89bf447c67244dda23e2c92268d11f1599133688f8b1c8993447c67944c7a23e315224fd11f1905126e88f8b74891f447c6474489a23e2d6a234d11f1845119e88f8c96880f447c63143b3a23e33421cdd11f15710e5e88f8bb28723447c5df4387a23e30c21b5d11f15bd0d9688f8c4a868f447c5f24345a23e330a13ed11f162d07560ea879d0f4e49340e4834684cf0d1410f41d5868e14b49b2821d1ede065e0d6839e822712f425f839e81fb065c0fa81ff1f51026e12e80932e4e026a056cd1100a5026e10f87ce8127447c13382bf01260fac04d86bb03aa450c1d987fd08d202b407e9130815b447c3fe86e5069a02b420c80d11ebe044c7ca41d584ba026c372809307d60dacac78397015a106207cc181039a239416f409b87d602b488f83eb0126097413382bf06761ff404d80f92286563c2338555065226d4918813709520d9209bc72913d60e4207cd11f0136024c15f87fd07d609741a683b306d603e420c80d102123d7c71883871f2a04dc383930112f209f4b0341379f2a3d7c9008113880e581a07cd29f136a03e4918410986761d7c20c80d12b560e6c718813713c9026e88f8093057e1ff41f5877f01360ecc1b5810906c61a3c6cd87008213447c04d83b30efe0afc3fe875f069a1c1c920920104f20424081929f245e106406889f71f2a26fcb038f5e81371dfc19d91432b1e576c8a5409387d62284049877b0f8609743af813f13ee452c1b5809b03be097447280d500a5024e37188a10ef609741338263057e0fac09f809b03aa4ee4472824123ee024c041914302261a8a0eac25d0ef62284b0887c30dc60fac04d875f028a14b44d581d481371b8c3e1809b00a50afe1da8d1c83b31d7c0a2926f03b1024e09d877b082a563c0e681cf05c6024c24592870f860afc2448a7b142d122e1a2961489131dec1a5c7f50fc90afe12f82651ad20afc211875b00a6116488e854b0892127c1a09284819f0d140674261ab0614b43af834b1a1a09847a84487866a1ee4498892f12122024b7a41239ace048a23fc69503d511ee37a80a488f31d7c0a280530aa510ee3ba89ff05ea11120aec6e52df20cac1668517102605742cf843a88e71d2419a976c88db118488686f910be5c0a18ac3172bc20c5213bc6e5065a09da22ac27f21a5114eaaa8214887f10fc63b85cf18d911461fc805b1579111626488f700e910fe2eb85d1193d10e62ed85d5193d10860d2834687af31c48f541398d921af425f84bd2d0e09a41eb853b0e790346068813886430c8455d83f71719106e3fe87792cd9105e1118cea87df34347a8409da42602720f1c5ff2aaa34240f1437787fe0fdc61043759fd610b483c43598da2171400b430f8ef61fa49b787c30ebe228419d83b525420ddc187853f06e90d1e4ef8347068a0d621bacc1506e90ebe0c78056874301d45f7439f84d2277a1c9c0351ec10c760af80db06390e363c08cf086e30f74263436dabc62db21b2d4a91ad61a8a18cc07f02120c62089c37f02261114339434f87f20ff427c40638c4a187c6e290f70312018a0acc1591fa90cf60f086c086430fe419043378472444a0ddc811049e1edc1ad8361066e55aa02cc059037616d2059c55101650c861ff8aaa86334abcac781d6861f1dd41c0888711e20d3a0cdc3ff0c65028e051819b18f22d3464b40a3960a028c592430587d60002181c3e900010c0688f8b20850b2ac42fa8b9e836b014c142814102761d6c019805308b2152c9fb81b484b303fcbab8faa82230b6c088825900a10bf61ef87410f7e1aa489583ec85df170c02242d1ab8e034a075c7792b0603aa162c1a12b9d0aee270835685531f0c33f409d83b2075c0e9809d0a990a960fc81fd1db9027604e82d0853f062c3d48e1e801300249984297867e3f7c7b6429387b2072c1e8428da4ae0314b0c40ad851a46d4056821d0d8102b63bd833d0ebe1f1c056873c851b1f1c33f427d8ffa26fa13cc3b107660142139c2f50e11036e06d845321c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1da4b828cac83d307546598233030a2ffc2a1827b16c606dc36681e884f706145ff81d519660fe41f582330a864efc94f8ca9017e3634656833b027e4d2c8708867252d08ce0c28bff07be150a0eac1d515ee08cc9b38c9e846709c43fa833f0b5610fa0f4c6d11952442417041d584e21fd419f85df18d9061688b81d5030a10e457b4185a22e327caca818483ab45fc19f840f196606ee22b8af683330acc20186dd0fc5061665985e918d9058e2b8854c829f563c79c413791420f8c1ef83db026e17540584137843a17542ed8bac816302c45c3405580aa13aa008c7c50dca245415c832924622e5425e84bf1d060c5c09b827f002103e607c8be7029e2f740b185ed1579058e07c8be7029e2f742e98bdf2e421794170414f829e2af45ec967905c203e42f78be6829f03e45f385f517b103e60a782e12d1a2f7c07c85db1579053e0a78bdd2de22f7c07c85d51579053e3bc973717be03e455e822f0dc659a41f9953b17c614cc3e183472d122a145c08135075210cc44a880911da2f84ac1875b059503e607c936717b903e65ec85d117be1fd49b740f38f6207543d540b58bae0012001c3b300062f0401f8c0f07be03cc07c8ccf2e460cecb65814519461d9c0b18cc511da248c48e88e1224a05440a78ccb0cea1b84663877f2a4619b41b682812bea063c916814524be11e430d859f016a29da0b1c00304462f0207cc003178203cc3fd802081e70ecc01f8c0f07be000c1828bc0807f000c1868bc08007000c1d9803f07d20f8c00087fb01e60fa48d240f3807e1db4001c0f9069a00fc0908c4d07d20ecc1f18a4f14a6333c020800101e6328c2c4800281f300fc15e83e9196903ce1f186d107da248c47087672e5a43cc24b857f1252203443d83a90e920614219831f01ee0a640dd8558807f303c01f82b316da1ab415883b307c61d2419480f30fa203e4492892307e623cc43d96cd02c609acb1382f905b631ec0e9865f111e328a07cc0f3181e00fc1598b6d0d5a0ac419a83b307c61d243e89219124a38fc07c83a30d6e332c0cc81e9046633120ccc3b307c61d2401f86ad0fa2248c0798c0f056a0adc19a8a4f14a616042ce858d197a328caeb811d0a4e200442785db033108ce3a883292e5219d48c7824f05f20b6cac680b903a60f3a0f4c74f0d2e5ca207cc3b307c61d2401f86ad0fa2248c43d8c0f1272225419a9219056610c421989ad0e1e0d72079cc0f007e0acc5b686ad066a0ecc1f18749199e0ea41f68923123a24a443d9125101a10bc1ae824f05f2031462680f307920614387843281e7303c01f82b316da333c1d983e30d5a0fb4491887b085e093c17c832905620b6c0e881cb0e920ea419a835d025e1b941a683f3078a5b34212827b22c2027201fcc0f07660f8c07c887d111624943ac8d2916da00fc667842f2142093c0798c4c807f0ecc1f18163007e23b466241638eea0fdc58383f3204e0364b66827b0dca0d341d9824f06f226b43a7869706260e8cb9487fb079a02a207ccc0f01f223cc1d9834d02c61d646948b6d07e60fdc37283292d9a409c583826b2c4e0de406c862d18f61b5c4b5865f189a328c0f48ccf0b621d9432e41e988ba1d3c34b83a082c70cd41d983e30e92058a07ccc0f066a0ecc1f1874901f234a40b1c88923ba24a43e888ed0da23314626887b061503e660783f307ea2db41d982f92d9a0314b138c7b189a18b436b896a81e7031417c400387663134368852b25062f043a483e30fa2248c43d80030eb649f409792c9181e0cd41ae835f0752093c01f8cce80070ecc295928317820f8c62686d10e921f4448e80f3160e331407c81530ff6333c1d493fd1996058c16187c718f60ecc6628bc127fa332c37083a90c560f8c3688b070b022db41fd80c911f60614173831f07d2156400183791e0d058e1d983e30e921f44494880d123a449460783f706e207a48d140f9998a0ecc295928317820f8c62686d10e921f44491887b01e62c1c07c8c0f07ee100435a8b6d05621b94194878102c61fec66793fd085e589c127831505b9058e1d9852b25062f041f180f3160e32f4b9180f10ea20e8c8ff8b450f6103e666283b30a564a0c5e083e301e61db466793fd19961b841618c7b0f8e2c1c5b680c907d2000c78f40f381e60ecc3a8852b111e47fc94181410276112c5e0874907c65c8465e80f9124a38fc4568163189a4914368953118f5058e1d98749089607c49e0845b198a1b34323824f018a108c1b182dc81f30ecc89488ed189a4f0466240f3ae425c8a074c9e324cd008615f9722801b0034010861b06360214054d53b0f9d02160e094c6804300340418181004208fc2d44021801a04342ce8237039e042c43980f8801b05140e781c1004206040068239298e166c87c85c9067a186430d80438dc608ca006c0210c360032020d72300010086020963f010a06040208e1f2982070487b87390b7200843e7404180861fcc0e681cf253e02a4b1f81cf0382073429f81450b42010c0b185450f461e9c0f083d50082426484d905321263ecc75784910b5e03cca5a9314808314fc0e085b7027603a40208f5287ab16dc1ea814882c706041b1404182a60ff402040438302051429f8547039a07040e780a902c616dc2d080432d62052400040438eea010a109c21d0269058e2d0876f0fce) (ReplayFast.packedGroup 6 0x2afc0ae83f5034105760cf8abf15e2158402c800502ba2b942e082a9155e203c0d0d5c7153905762ab8af10f86158401f8059000a16ac0fd925b0bfa2bb456888db0e824a2441b8923123a24a443d9125101a057419a83a9234610cca52835c833f158401f8abf00b200141fc85d315ca1f14053925b15a21b4454084c5123a2a7433f90ed224a2abc8cf93d315d61d8c35b8aec82bb19fc55740a7936601662b080c315da1d0402c857b0b122b8c3b380a715a200fc850892311c21e1c33a815d033e1c2490187f51f8e2bc42f28ae4833f01640c6c59b0b3e0d8a0aec0590af615840618aed0e82029c568803f2142248c470858915c61d9c3c38675123a43b42cf861704360684b468fc715e25afcb33832b1539029e02c8589014e053692d86c0814f145c02c859b0b3e1fd402140598ac20164568814d0fea344c37181272e720fcc18f80a704522ba401f87ef0869053602c8ad10a2e030c5768af10ec60634b338a9d0e6e01645688af101862bb43b1818d2cce2a740ae8561007e053433a86fb033e0b349888e0e833f15842258461033d05762b0803f0dca05749f3844b08c219d40cfce1315d10636578805915a2030c576819f125e202449888e10ec615843a088ed031a2ba20cfc03f0ac105360618aed15e21d8c02c8ad10ac21d0455f814d153a5a0c4998931125e38fc4708809031a2ba436688ed07b642d20a6c0c315da1d8c02c8ad10ac200fc1fc976f05fa0cd4557814d125e2024476910915d105363af9135233e2bacb65956e80b3030c57685ff0986016457196f1042a2bc457285610e822dcc48e90ed0ec6067c01f8929101a248c470892511e622b4571852b1296251c3c080cd0ade069c57582c32696331c55f867513ae0fe40a6878901ce1dc4b859760834f11943b1852b0ac21d0432b86d50e56196c3318ae90cea45c202cc5610da2030c57687410aae1d9c0d387f515e200fc2f287d115ca24748769667153a560c02c956f157e458c57541a78342158401f80010c460714a6341a18aae09c4360419facce17a454e413f833e3e4a058c517047e08f40e8935f083d029e883846105aa0b32052c1af081646ea02fc3e5034e45c481a805f08b20d0401981ab2b9d00fe052830d07c6029c05280b107b600fc8da8284816302941ed803f236a0f8c05885e90bda2aba01fc0a507b6566418680a7014a00fc1ed91b507c62aec2f58baa80ef1d7c460837f00ed04de1988bce82131fec31140b1861a0292053c0a507b60872052c0b1014e029205ec1450ebe14b468693b3067604fc2c289df0b51029e2968223028a1d7c1f740a58162051409b875f07b6029cb6581d90676392c8a1970f043609740d98d0d0e661cb402980ad014a03540d086e10dca11ec08440a787be029c05e8137180a17740fe40a787be02f4053839507be02c409b80bd014e05143af83db0a5649f44478d0d0af6163cb9183630016107421382450f960772122ce670cfd07762e0833f0b7e49ccb219564814f0f6c05881d92d9605143af8d31014e34342a781b306c6086ca6086171c0e098c25440a7817a02c40a2813707be0f6c399873b0a5e14c402992972e1e091401480b901aa0d9c07c80ad014e4a7c23d82390b860bec1a790bc83b3051411e859f03be4a0c05c80528367088c0a2875f06c64974af880d500a60f3cb6f81b3017e395422682632bd506ce0ef81dd04723baa05ec0b1026e0f7c05e8c190366076400185c301f20314ae68517059a57c422d836283b3088c27f41b3826e0f7c05880bd183234c461096cb18061d9c1118c1d0e8e1b341ed926b124a247471f88c9216a03e40d98003276615ec0ec8c2a83675b2c60184b304a2179c0c78337159d02f61ef81370162088c60e83db036649ac493880b017906ce2e285c101f2000c062918b085202bc4b040bd87be04dc0588223183a1d1c366814507b649ac4928e3f036603e406281df057646cc92f80bd252e116c03742bb845215ec7ee81890c2a0d8c28192872d1e4f5a0d9c3df026e02c41118c1d24d624944568bf50d9a0f6c2ef84d9159e02ac27081b3006b00d46e542a59816308412ac5e917e109160628517057507663e286750cee2b243708d6f0efe598c29c853b0cd60a042118255228904de16586e32e4e5a343e180b107be0f6c15f8137000a2fe40a285e7180a4ecc29681d9250a14240d481df048a39a209bc0b12e4e0f7c15f81371596177c5f84053828a14bc298863700a504de058972707be0a9407c83db0e824a2449188e1028a04dc56087670afa1e2c1d19142826f0f7c09b852d0baa176c5fb42cb855202c2152c6e30f8602c41ed8299114202c214cc0c509c205142ba805284f70fec06940b184f602dc1ef83e3016217a45c1427b87be0f8c058827b17125bc478b427b87be0f8c5c183df07c6174405842338f4e4ef44f9972283fb2fd401a8bec83d307a477381ff1e4507a610381fd1f79076e15281da83ab42147d381fd1df506661ef86dd03322a4c48e870b0fa506ee1ef8b7f2511038647691d101c106160f4818517fe07546598543011a3764119827b19521b340db8b6305720ca41fc85a3195a569420881ba84f706145ff81d51966150c119827b05c21b440db8b6306925d3c656427b83aa32cc0c28bff07f206145ff81d51966150c19a82332ac2)) (q (ReplayFast.packedGroup 6 0x8fc01980d71c29011608384c9007e03bc6108ceb0e8e23b4491887b0266023419a82b906520114097835f049e47ec17c4045899200fc67588ed01de3084099808d066a2474892892511e6248c3a3810701ea056c69492bb056a0adc0c781a7030a0674b908ccf164616bc02241a786520ae437282e5192a058c663828324820c541a081d682c713243dc8a8f151633bc891865f139e575c317828f04de14a4402415b86520ae41f983f72d9a5694591826b19de5c8464a865f030904ce0838123828a1d7cb2382b906520fac09b80d505b6076402982631ca9041e07a84c9007e03bc6108b7d24965404046814507d6088c67588ed123a24a48a19125101a0e8cafa95fd086503d626486d10d9a3184a748cea81df45fc0779117000503be60d8b2281c31b24b53408b807e1fd407783ec80e3030c0a680110da20272021c0c3045201c40458043047a08fc01f800103a2073c07091b915ba03d437186e515c22a6c43a83eb155903d60618add00220274366870307962b62070c6bd1b8a5afcb7c851d07962b4a021c0710c3237148bb81890116030c008803f000207448dc80430245022e03880c30022170c368810707b6022c0c486190e12435433a81d11d82133c709823f0796027458a408b87b6073c06180110b864ac449288ad0c3e140cb8b953c80e308a40618011063e00fc00081cf011603842e192b109663d8c48e8929119220342ae8437086a05bc1f98d13029a0ea403890d70f0a436c37e861e80e3073c7b18039061204b40e890db21aa360c7608495094603d409980710f6e5184824408b807e000428b810b047a07448dc82cd011643da070c03f000203840618add039e00fc18f8229047a056c494880d086e10d41d483f3155a344c1f3845115c1056e01f88ed06c62b6422f854c81c3030c56e810b007e00442bd8189025a048c3719259083e2b6c0708ad8824716ac091813c829b045c0d3412b8446023208bc59308a6045a04ec15b007e01640a683ed124617a4470887b0e821e0c01f8afb0b125b2cad78abb02c6027458c875b24fa04bc1ae92c9066a2b3a04ecae10b865b2c55d87832b5e16242958741007e18e49fe8b1f0dc21df4b5c809d0f1219d4a91812b06e604bc0a083610c7a331c1de9082813b1b8455d85ab0e2a1c5c373835d198e063c09783410139058e57d96cb1576145ca748b1927fa2c7cb5c8cc70682466a0adc0590b56056c0a6ca8d2de21fd420780110bc62b043868913153d049e01f80ef0fea0c0a077c6cd0da22b8458c916d029900663a08011007e1fd4583876300b21b6c07787d122f2249449186c107fa23cc470878125921ae4295801881df1b443668ad505122bfa00cc72b15fd004602c8127003203bc36881630e820044579876703562b0c0fd974d160d07ee561874112262a840eec6d1007e1c64bb541ab82c60064077812700220c8c1d28b068023004488b85ef0db61d8c36887412e962b02008d1172d1a2b3c29687c50da21d0401f87d1123a449438c8aa90b6e063c00883f31729004601f8acf2346004455d41278032130c07781238b12079c31181cf020f00fc00040ef8032130c27e8215016b33d4052815d09b9006600c836b24b613f200cc16302462b5400c80ef2d6e145c08385890169041e08393e72df20ab42528340820f145c44640ef95e60574583401995aa145c3a085ff0dc6408468981272eca519c33a803f0356077407787770032041a077c05915e61d9c33a895312ae2c049b1846b0dae22e479590cb07560eb4077848d2419077637181270a2e344ca338059007e5d9433a9021218a3c9c70984f315fe430c9e8892c8357112c709846115fd048e0d581dd0246145c25c918b2ebe112c01f800105ae145c38486751c2646dc58c41dd83565a3457041ab8fc258e401f80010ec61d041f483eb08a203e4aba8aac82c72c0c0b18add024655540d3c5971645058e581968d02c6000459183010da21f1402c84b10db6069c56584f5098a4c341f58aa505620234372832924622e543a489eb0b46080458d41a7ac1e17bc0c24163807e0c02083c4e509da268c0838e930b3e204a05ac1630c51029662984d12d1a00143e1953b060202942be8cf52b8e19fc2a9839b0c124a3a052c0b50f8619fc67a968d000a02942e784fc816b069ca9d830118a613441cd8745016a09f4ae383a90aa61d641f88889049e238491c864e816b54ec180839b0e8a314c26880a509fa571c05a8552834f54ec1808c5309a2029427e871f0e7e1d7c3ad966d073609f405a84130aa502d631583a905661d641f8888b111223843c6863b11020162052c0a5016a03ae3718548816b5a3400280eb016a33d40d0d3b303ce531c2e481c10392141a05ac0592d1a02d2075d68d000a016407585d719e903ae2bd84d10dc654ecb3480eb21fa0674180821f07e60e6c364818f22ce348c127876511de13320cfd34b154105762f78058814f17a4558405982ba029c3b680a702ba1f1c02c80050ac22bb40cf8ae5259219fc5748aaf27fa03720cfd11702b9029e0ae8c53014e2bc20aec19f15e21f0c55f815d034e2bb43bd81a115c6158402c80051296251c0d58aaf150a14b42e78ae483570fd40bb41a7833e2bc455f8561034e2a741fa82950fe62ba418786cd2a022aba0d3c19f2b8e2bc20aec19f15e2) (q (ReplayFast.packedGroup 6 0x61c0db819f1601048e05580a501d6000c05a80c3029a007c558874107f200fc0dd8aff0d9a06dc0918aa083770294343910916022b54368819c816b02d4075c7c30dc606ec45080eb07d60a62075c0a501d602ac02187f316061d040fe8aa115aa077402c41fd837622843e180ab0652245406a84472c8e13020ddc0a501d602ac02187f316061fd43e18ab11d7606ec550841305d62e2c580873727fa1d9433a8aff0ac611b456a41bb814a0fd440795012d4616ec366824f220e2bfa075c0430fea0014038c5d100b1010e13880eb016a029401f800107d6030c038814d003e2ab405280432d6d03ae0558b07016a03ac57d8589014a010c31140eb8bc6016205ac9a7015706ec05586e32d1a001405a80eb07e60fd4b34936c81d702d4b4680050ef61f1405280eb0a5a07f42e28a9b2a021b3456c82058eb6099c39e41fd814a0cd43a4920b031e531a05ac77b08260ca405a40ab83760cd40528749077e00fc05589872c723f14068800500b2063c2ee92190d9a5b8458c40ab83760cd40528749007e02ac00280c3029a0ea400f8ae112da25a4850845300b2248c57d81dd10f623840bb876715520d743c583f3065204bc2bd93610169007e19a8749007e0fe400f40ab83760efc05580d103fa02945708359155102ae05287490f8a245425e84bf00b2177457086d1225217144928923115a21ec26c80ab05f2093c217839f164506ee10280bd0376080455d41bb814a00fc37181bb011a141414a8a97156a016415986df11da1bc448e84af224a0ebcafa41bb8dc6001405280590a922ab40dd95c7152d02f61f580bc840b0294b4680c3029a1d04b1c821315762ab43b186d1040a5d2a109c5ab018600443af833b048e4ecc0a284e8841b029401f88ed21422b6209cd5450eb6093c10b833306b5035e11481c508660fcc1e840b585721f1448a86e523e22e2c382931112e604e432482dc814b029402c80d7016a114c2ee8004840b1b6c02c41138f8a044c48a4201800a07f62ee8058820b1dd408241fb8eea09ac48d85730cea0e148ef850083cb17a402c40a5814a028a0f1c3db0425076611c8517233506e63a08749011906d61d683a7011906ae3a48486821b043418c41a7ab0607920cec03f0b45011e102804680a70fac029419187d60762044c08904ed062e3fd8628831300fc2de4187807e36320bac03f07d901d63ba8075073100f6015803c82e30d0c5bc404b809646ba01dc63500750266208809882d700fc02041638ef61fd494a415ba20e097c188903a82930fa40dc40379dfa3bb47628e6f1dde3bd40b78036828f14ac23e858d0ea2198c2a541438b6a06fa099c4b3096a30ca095c7630ed6061201bc037200a51ac4109440801320540044107851603b417691c0820b0d0c3ef40e987ba034a05cd3790ef214d2054c03f257d01de7ca944f1ebd00561eb8c66801701dc054800b047202e400a861b000204d42e48589067901de005823f00ed02e60548015001605d408582190b221694a1480e902d655ea054c00b0b3a06249bb800b002a033c10f823900e7162436040158016186c30c801500e60c247c040158016344c3e1861b002a0aac153954d0fca1c7c39688c080e7002c054810b04320aac03940a98016186430d870880e70fac0399428813717cc0a140778b3609e200ac00b0b360d04005c015021a129c03a8015001601dcb9186f31fe101de00a84a7021a062402882a707a6061c03b81d1243d01de0838050802b062404d88e500ee0054384409b80ee026c0548015045902a603b801501523b6438440a9813608dc2c58278813702a474f83eb01523a7c006809b1cd102a63cb8077002a23dc11b8074811f172c06983fd08d101de0c487a72e4608cc37196410481005605c829f0612432433f86bb0e0d003e2c680a88017005400587a7001e16340e294c70151005600a9285041a1054024d4c70f9d00560248083010250b4178801480930124005818904821054b91804103a20fac76c83bd054e487a024c557001612ac86480b907020d3413c867f001e00546be804903c2396c6b0400b820a002c1ed812b00ee02f43e740778312023c120820d2266002c48b83b104f20e0c53b818b094e15e439987010d7a051c03b412b811e06249b78240811f08dc005801582161d7c48b83b506f60e0c1bf9285277a23d445982170d761b1c692400b820a023c00a810b001500560c48241226604141ed91b5082a04d40958075002a0522095c1051db204aa082c7a7046605ec20a9722811f0c7c1ed891702660414a1687a10f2e0dfc11b815b116205c4047415b87b65a3c974914f083104ce18f8189048204cc2048135082a0522099c58d02570f6c0c483bd020f0a9c25440f590ee0c9206bc0a509b902e61578233031501e626480790e8e105c2e64079808a132401f800100f20cd41f5808c80f3132401f80f50fa22474892892511e6248c1df807916460ddc172804524320f1c0c7819303220ad400181e3030a3254ac5816280f3011411c96c126ce40da022c0450256011408380f5099200fc0778c210e920cd49d7892512462474479887b224a00cc06b815b04be099495d80b9031e075c11e823f00f20d0206bd58d2a8a1a6c17c80b9817e02e40da40338eb604bc0a0813b06be093cac695450caa1bec37c83cb08b2) (ReplayFast.packedGroup 6 0x210475b87b7039a07447af8995008102e6b918e310e4a4b641c6406588ea0122030d65108ea106a024d67f0091004e02e81e1041e004c09780ff022e01940fc8d8b00c21bec37680e280cb0784107805d01fe004c05c8f0f0bfe04bc08b817b215e3da47c88f8f024a124c00185f30bea51ec79e81cd00ca39fa05cc05d022e04a4b91401383c2017410780ff215e344cb1f8241022a021c0c08f691f7602e479f86010ab6350c41a801309263edc8fc8fb8822b4764689805d041e03fc85781e12c7e09040c0811503f204947c88f3d1f1e1804249947b0be231ca08ac7c3014101860f0805d041e03fc7b48fb91f7e125408b806102f6344c7dd8241226206047d88f3f0f0a0452030c1e1041e017407f81171e1e05ec030412981fe045c0bd81290df61bb409e873301c504f612c95b51931038e071821129f104a607f8117226205ec09441398e6e038a097c0ff022e05ec30e91312e461be4094c72f27d1045e00281171f8207e47ca411783fe045a093c23d05ea04c2092c1ff0b5e42ba08bcd491f8103ce7418dc4808f06340924027804e011c76b81f31ee5035e7368d4d09a63ddc21583748193017c3f987fb058d02d6b91894e80bf0c3415e83e92a8645fc87c83e9019200fc05a80050082035c0dc9117024203cc498892f11c220240ba90a100be0ea42f68b9280bf1d8c3c4867500be17b45cb40f3816a035c00283ff0ec6445c0909249230617b42fa919f0da61f642218b5321c231d206bc0eb01ae17b405a40d7a22e02d406b80eba2fe001206bc5f518ed03268bf80c8816b45fc05a80c9a22e028a05ac2bd037202d488b800316e6170c494880d068644148d58005057a0fa409b91bf2206038c1f9803f07d23c7c0f98feb086a0c7c4e840b582422e6c63082bd07d204dc8d591bf000a2d3c071803f075202d478980c9186502d61f48121007e0af488191ab026e46fc0718005222e02d40a98381025208f477840b5824231845cd82bd07d204dc1a191ab237e440c882800501c600fc1d480a91252203483c80d7070211fa055c5ed0009017e3ad83e9271a017a053c1af0831027e04f8fc7037d02962f4855480ab03140ad910708c204ec12f8054813b0ae4870934b0cca08ac6b99398811704d40004071ad2e007c24d405d83ee08840024059841204fa021c05d0aed00f620c838f2d89009e02381f5040e3b3a00dd25b05c217c461440198b2a006a008c6870cd100160088005222e010c052803f07d201040a6801900b217a4021814d000a445c02180a50032049c04e401198a60016013803d159e001417282d0800b0044002802700e2022c56085cf24b62b0a045c0272aaa4042038c011000a01c433a802701162aac0218acb014a03e4368856310061d9c2bd8ac100b217440d08ac280e3009c008800501a600f4567808b1556010c56583a9014a06e401f8071124a248c494889710f6238440690f5158204e4563862b27fa2b2455f93550dbe119405380f912d6095c17482f30861029e01380431596022c555801100e2248c00288e121ea2b04aaa853680e3009c0218acb014a00fc47692bf158e44342d94011804e00f456780432de21fd4560850b002100f6100802702ba2b040218acb08a6079401e4043aa76029401380b500e203ac56386cd01562b042c6852b014e2494479877501162aac3a48751008603cc3468ac9033a07ec1f996cd01a1010e01380c300860012075c02701562b042c687750ea2030c002869701e6010a05ac0c306861db44ef8c9880e3030c0028027159e0d0c4ef80710005022e05a80052d96009c1868ac1004e0c34045815d159d02d6013830d016a022c56785ff2e4603ac2ec8ac081d70c3401380a50b0a19fc56185c11ccd02d6013830d01162b3c0558b55158102ae06185d90009029e05280c3000a009c01f88ed19d22b1c9e080f881170aa40458005004e0c3456088a10a5a173c561408b81160c3401380a501861fd4565809d0021022e1868027014a1b343688ac7221203e2021c5d3158500f605280191585009e05a802701d602ac0394033adba4b9ca7f402781d602ac01386c106761d7c045838c804f00cc3a880b501d605343ad80ab014a01643608027041a079c491812f10f6067c00f80a6804f009c06680c50a2e08c4310835708b6033c1a04033811603ac02180ab006644d4360838d007a09a2019c0eb015600cc57081e515a900ce04580b501d6010c05580a50da2045c5838abb0b860cd491393af1552248c43d80a50e9200fc360838d23fe49f48a4803306e5045e05a80eb0156029402c86c1022e029a091c3410c41022e052803f008602d409187330e421aec04580c70a9e02ac2ff81bb03a6170c94180eb0c42145c5708aad027a045e00f811683a7073c0e085af1b1106ee39987210a9e387472c81c92e5e074c6cb8db12c4a34520cfc0a5016a03ac0a68741007e56bc9218aba8117010c05a812301d6029433a819f03762bec0fe857b0b3a05343a0876727be022a0fecafb0e661c84052803f0a96153c225958f1c262c642308ae10b8639642ad8d788377067c02180b502461b1c39080eb014a16248ff86fb022e022c8c38675014a00fc2258e13163245b43258ae109b60b720cfc1e5024702ac0758003016a0294061814d003e2ac409183f9014a00fc3348aff0d9a)))) (q (q (ReplayFast.packedGroup 6 0x1bc40418c5c80fb5c8402e804b00ae01f4b3c8c4c80fb012c01f804100ba315c1fa85c1101e01fa02bc04b00ba2d3c02b8c570102012c02e805718ae4d9c626852518c21d9c2ab8411010e01f462f40878096017463087410f7218b4043891101122e6c19a83a927fa025c38e8c5d0cea21fc3ad87db0c9d0226025805d067605140a8822318b9021e025805d18c21d0401f87b91012241c4768333066a0ca462e8227173501fe1f58b9a80af012c02e807f00ae0b8203fc04b00ba036c1678c330ba23132025d7270095017602e805f00ba06c4002807f0bc217d40058c28810b0ffc002408387d6091c0004081ae420b8202ec05d0016020417085e50bde309a040c05d2e42020200cc2390822057c11280d92bd21e04b5a8001013226d4b6680191421020602e800b00ff00142f685f5184d01f6870922d00d2027202ec0f907f20172039c1e102be41da02ec07305c201f403f807305c203e402e87e10ba617742f08005010230b48cf892f12720b3c5c983eb02d5020607c805d01b630bc6138b430b0a49246968b8e80ff01cc170807f0bc2311c002407f80e60b8403ecc29093217d46219679000901ce2f785d9185101b68bf80f880bb017426385dd070d01ae20896cc80bb017417085ef070d014e1f5875f04724d9c0a281b3058a014c686405d88a60d94b9080aa806300c42fc40578bae30ca027c4b900ad010e11c800b2d1a01cc11e823f0472002cb46861f0a3a0d8c36081e70a5607340e787810ade02bc17194c90e0500b60068418805306e43e8400d8dca0ca423790268017114c88b8163009e08e410f802929f20014016823d27ca010c005861f0436022420c805c8017560c92d8043222e013c10f80292962002c00680630b7207141a9808a8087013c11c821f005a4f9430d911702c601940278239043e00a4a7c80052766531c09a81c50382010c9b081a7083250a422a406584ce277a030c3f7246901768738f2504063e52027c453009e017410f802900c2551cb778005004e1c4c0d780650c461fd420c406580ba087c01480612a8e013cb7780050c2e3fd2030d3670c4a1fd402e821f0052013c00280e50e26029c013405d80ba4d9c10f802901be040c31287f50c4241f4ac1804f1f8e496ca63920300c2528cac640618a5a01843af93b680c3496c88b802901be040c040907d262204d49288061039219e4341824b0739018698880051f06035c04d82e080bb087cac6805d26ce013c67b80050e2606bc09a8ef105a603847e3405da6ce001402780270f8a1d7c29e804f26ce018402e821f2b1a09fc245872d0b6a03842cd832c80c3087c9b3805d0c42563412d821a80bb087c014807f01be0b0413f83292d89013e9b3958f043e00b40b095a7010e069a025d68d001300243e1867f067605141f580932e1d00260048005009e012c29185eb093d012e025804f2a760cfc004800507ee06e402e83a92b8e01840c9923522ce1b34368824f00ca17ac6144065a20e17ac63e406198e62d9ca8081dd07e21b3465b8c42809f012c00480052a76571c02785d500c2177c5cf4061800a175407883a90bbe31da027c5d5072215a4027850c80970024030953b000a017c0254061aa76017c29b405d976e17ac5d0404b97da17ac602404987ee09ea01cc13b079d00de2ef8004805f2df4a808c20804706e43e9401b8d221a3c02840098ef61f0c296820500921b8c1a5852d24b64d9ca638fc72b0600240e281c300365cd4940401ba00e4a1a004c6e30696008c3f5953b298e06a4ac1821f1f8e4d9c92d80490a5a006c01c878f272e57fcae391a10d061b241c7824d02fe569c2c583810012072c16a9333022100269cb8f092b4e155c0bf858b048600140178e7b019e1a8c1b180e71b82002401b8ff9009601ac40a88ab104254e47428e8f1d623a42025cf43036a09247ed8fe11f9201b474484d50cb22d2a004c00902da05cc02e40099cf63c24004804b1e662d1c03090431e52041c8334061a8d610b4816404ba1124234a3590328013370473d8f090012012c02ec1f31d8d012e73d804b00ba2054785885705463b22025c42d1cf100266e08f090096002421681f31ce5002602e8009102d01762168eac8097092402581671e161214845404b9d4e3aaca358e9a80734a040f38c12805f569c2c5817f019e014200dc6e30696008c3f5953b20463f1c3649367000a560c10f81e30a5a5a24a6380490f8601740e5826900c2006c01794290346069a00dc1650072421c7e386c92b0638d4769848b11de0b7423b84810dfe1bec6f68e431dbe0a6c032801b00fa125430884d3009636446db407d9e0620e40f981ef00f9006e92d82e10bb6006a032ce431bda38e473e8ea90e61018620991a080bb00140ef93111de1012610f80230dc60214a6381c903c64d9c0e38005028214b43e180490aae4084b3490fd0d9201741c080bb071e0e2cae3963b0a0e572c16f813706c615048d0898b29921bfc241926118120564721806102ae349c0b992531e3a36da030c1f31e25017629687c30a32151c4ce40498a5a0214a6381c926ce563c2da9367000a008c37187eb2a76078c77891571a8e27c477b80830102480c4d186a28027004c002805d0472017400980490aae018403297231f823e5485e85af0172046cb91800b210205a498c814b0122) (q (ReplayFast.packedGroup 6 0x2d60258418815f012c5be40a9809633aa053c04b192902860258c20813f012c5974087809632e2042c04b08cd01ee02583b280ef012c5d5407380962f4a038c04b171901960258c1c80c3012c655405b80962dea020c04b17a100561bf96c4801f003c002802d0776004400a830712ea028402080a71fea04341c0843a808300b40088041002b003c016801500b64804231812d13f1016e0258015001e016c6e290fd134d0056025800f0029016e025800f005a1dd402d8093021611c49808d8f09de021c20c405b802225d418383d3021e10ea020c58d12e900d614088e6801f00b40078011006a146c045400f805a00440078035860e08d411b82f504e5003e0168751001e1a7c2d084a12012152a007d367005a00442908237001e25d2016c04b005a5c8c0088041006a4d9c14b80030096174423385c10152248c470852b01ba24643b2857b048a43cc5d540358096016c2bd80110bba174c0208557005a5c8c9b38297059200d40de8b9f0cfe0514039405b80825c7c0164041809601ec016c02d015e531c02581af035a07140e08041043e098409a402d809602bc002972300b6253c7fa8061035e00b2030d4c7015d016e02580af2e46016ca3380f30b7206bc0d4809e80b7001407e91bd0352456c079809e809f163402d4013a10e07140ed40118026013c05781130021013e008801300aa013c21091d280ab1dd43a8858d0639013e0098421188e02e2009c04b00225c8c009804f0a561e040af80cd0ae6162c0f6404f80264d9c05d40138096001400984df007e0104b918015134e445caaa94c700121614368806080270cfc00e804f0026012c00285f5134e445c5f6801f0b0a2e82009c04b009e00fc020801d2e4600440f0915f2cf20e4c208815f07f2004c0e48076809f007402796790b0d013e00285f5093d007602587cf0a5a4d9402580148023015405a8149009601540328071010a02d405e86e1034a00fcb298011183200740278cd900121d1c0ee8c8480231b7437081a5007e032402780090da2032c11d917917121d1c0088c1081971b840d287630ed60cfc5fc868d2ae65ae4150879b2eb9032601f81b70da2013c00440bd809600fc66f8149159206dc36886cd0012334cb3c9109194a22bc5e240b5810a01c40328055016a02f488b8ac8817b012c66f803f036e1b4436680092dc2334a05ac04b010a00141fd8065007e015405a91171832007402580bd00963364366967b1795007602586e10022082c5e580090e920cd4368801c816b001405a91170bea2fb205ac6e1007e06dc368854900110216025805500ca021406980b5165a00fc05ec3eb057e010205ac04b16ee22bc5b0853326ca4fc2042d11700a901c602a8071010a445c0694085809601c40328b77016a00141ff818716de1da436a803f080a021205ac04b00e22ddc3b48065007e45fc02e96532ede061c8cf8b6f0356021659683eb16e20102038c05500e259e402a911700aa01c4a63804b08320154032803f2342012c0028533229a02140e281c9111e02d2044d09123cd021602580cb008101c602580150096019402a81e10292594c05e807114d2299460c8ca7179605dc210833e80e305240d286d90c5a1da48c189331f8a16e400484af0da208ecb6b8b8880cb0194289805f00aa0194082851280cb015424d806500960acc1df84df07fa1d8cb32892f21fe02f4044405580960324b91833f0126594c02a84df0a26126c3b186dd2d060acc4998931125e456447090ff01120fac111814522861fe41d192d52006138c33a877f0f81015602580932ca6032419f8741007e010402a8b7718320fac5e583350eb2540440788890d9a054c43d830b19b1015602580c9007e010419f80932ca61d8c01f874107d601548bc86dd01a601c45964055807e1b44366800900aa30440388bc280db01b404240c98176311c05740bb80961f3a05cc04b246632f2057c04b134d02ae01f8cc116d21b342af40a7800a009ca4983c2813b145461d409ba45a1ebc28a84ec813308fc0934093857a0fa409b805f22fe0d0c88280c90115024634f85a50261022e21d82f704e50196032833e8113139c6948512810f0bfc980900708e21c9a030c18f038a021c5e58c190e920182043c22f0b8a403a041c2b9273e45ea040c56d08ce32e42f18002807300e41e0407f8aaa17a41c8406da2fe0d3a02ed17f01a5016e7e281f1032d015e65c85d708cd002602e8057080e016c004805d00ae5c9c203405b80ae0174b46840680af016c02b911701f1016e02d805701f200fc02f83e90ff6000202dc04b00ba315c626805b0baa001202dc06d00af016c00280810096017403f8c5700ae10842e78c4c81030b8403f805d0096016c002967902a6015c3b9803f0ea21634295928317364a2c48e91250eb20c745a7407f8186015a03ec59d1626049c084405b80960174619805b0bd6313202dc06500af0efc025803f00ba31843a08057000a016c03e8b9b066a0ea40788c5700fe0b842298c4d03264f1c90c88890b1214ac366887b18ba0d743ad8c8a80ff015c002804b00ba318403e8b9b075203c462b85e70016313203ec04b00ae001402e83eb02d65b2c00582e10bce313202bc04b00ba4d9c6268c330096017463089fd1402078402b83f500fa0b840bb8b9b06760acc01f86df096a) (ReplayFast.packedGroup 6 0x47c2029c0070002014c1a68013032a50b40f0813880a707848908063000226d2009c01303c2000402980670e1226d48904067802607840338b4928ce1cd2033c1e10026019608080010271014e009805300c7001c0f0861d13e23de2029c0530026078403092c71ef10186000873680a7004c0f080010e6e4682023c1e1006700bc0f540138026078402c802f81260ca405a4013800e0004843801303b6070c0e080670c3a47da012c00700022d5a00dd249181500462f7800e8003001c02a834d0036164c0088025005a011407380ef01ee028402980a701ca0004057802f03ba1b3400480a901623424b9c4025800e004400d84530b26021c003801b0b26017c00380330e2e1c2c008801b08a6164c0128c0b18ee0ce434385f501560014141806a804b001c01987690022006c2c980470bda00142f48c8d0d0e036c643802516b1011e003859304a900ce00380110036114c2c9803300be00e45f885e9181500e601f84728067004400d800708a6164c28680310bda5c240024011800e006c2298675006600b469b890f21da00e400883f901590046003802d0ec6114c8c18011014500e68bf80a28067001c1d48675069a00fc01987631a6e007c03d8911121e002440490ed0a2e05d4b33809324ae031435280d30d7a460c19483f306a2020a019c0070036114c001803300725ae434883412d821be48cd40398eca31fc05e4033800e006c2298003007e19d42b1972d0012244428b880902ea4afc476809324ae031435385ad00c6025c37d80648037001c005804b000e00cc33a803f0036147c01c8185008e1a1c03089111012428419880bf06a20022030cd37010a5cb2023c0070066006c01c8185075208fc01f87490cea011c04087d1124621ec4708d372e5a018438b8e13178e0d72040c6cd00c231a42f48c9a808f19d42bd8803008e1b340304039800e08fc28f87fb2e55006e00380330036030c0c2401b800e037411c8033008e00e400d4047800e0ea401f8675069a34dc03d801f1222002440485172d6e23b437d8121018a0d445fd4039800e00fc019867500720184709844b00d100e600386750d0e03343b285630071006e1e5801b00c24ff40664033800e00cc00580090aae19d4025808b0186038a019c0070a2e00cc92b80471b8900ce01980070ff619d4004800b0062026c3b585e500be020204dc007001600c400487fb0cea0114045c7670ac500ce00386fb0df21bb43fd8557069a0a3406284ed013600ca032c35100c9020645785631815015e2e1800280ab17fc003404f86aa3d7200ec6750f0a1a72008c02d0db61b5404085a6801f31dc9248b52800f001c002801d001e311c06b4007800e17840084037826a0f741c84035818a02741b1402187fe015a003c01d001e035c3b6858d005a004401b80b90042001c0018a090ea617042ea803500ee001400480550da2489c05d4021806e007400780d70eda00b4b3c804f0042030400280090da2022a01bc01d002200dc00885d10005034606880b5217903de1f0805f014101ce039809f06665642018c09300610356b908510806300c4056c02d014b13ec04ac5e90acd00c60188095072202940164095805a0fe42ff83dd066a02543b1874504ea06f41d4968b0d5e113c43c8893121e0d742188d37023203dc148849727965c042f6856a812b00b43fd80878a1a17a42a840858eca033203dc74108824282003c2bf000e1fec00880030d2e1e9434f86a10df601ec020802d0006170401f80ad0fa62474892809300ca17543ac800500b60bc4208896480f700b43fd80110b821e643d186fb0cea17ec92a844b049e15340a082f50a9a04ec05f82dd084614bc2a54007857e001a02bc07b00d9001e33a86970d1a001c3fd85d30021001e3fd8093000e0fe41c940078126004402b834509e20e4427d86d50ed2297c8cf89050e960f7419a826d1a161abc359892f2abe10f408e88df21fe19141e38095000d015e0428057233e061c356892f17723e8c60340858bba31d203dd15f0009015e3b486d5007e45e40c392cc805b00b4043805700f6178c0424057801600b402b8010807353a4004402d810a00b42c98011007200deb3c8036807300b42c980390021030635b8146805b00b42299721014502b63a387490081009e002802706d20f0a045c077017259ec05d408181b6123a03cd7210bde2fda029c0790141014601883eb028a4654016403181260144005803080a306440a283eb0a3a086c1b182631be655341b791b3280a0abc063403180a206441f5814500621d7c02981b30b36343490983cf1d7e02b406a847b008501460c883eb0a2e031404e81b28073166400185d1010900d61dc83b70ea20e24b5980810f4e00e401a808b00a2116c25691ff1259022e0608c4f22590206045870101824d7a01cc7510071012e025808080af012c02b402f809600ba006c04b001900f6025803c811f012c04740fd809604ca022c04b008903be02580ee80f3012c03c402180960082001c04b000503e602582a481e7012c19040d180960342051c04b014502de02580b681e3012c19340e780961732072c04b2495038e025903681c3012c2d840dd80961b0206cc04b0b01035e0259722819f012c60140cd809632ba065c04b16c903260258bb4817b012c64840bb80962d7205cc04b17e9))) (q (ReplayFast.packedGroup 6 0x140c37c801d003f000c3a68068803b1d8cb338093002e4d2c00d80011706458c5d2401b800217a436d974b170d005e0008b2b0bd22ca200ac001000a17b45cf4013800e08f43104011800e08f428b8620801f001c0008051005a002c03f400d8186001a000c001007e001c0168001069a078c00680c300be025400f400d87ba00060038001001a145c92b9203065e1af400880c5013a031c091400d800e002c0068009001e015c016400f800e0024005800d0186017c000834d001e0cd400a85c30da2132c014891d00264d2c19c80388027001c061801316d21d8cb454015800e002c061805f000200c44da804b002a155c00e4015800e00040058031136a030c02f85e90bca00aa007c0070016030c02f80a5000e0034061805f0012002c1a685c30da200540148763123a43b4b33800e802303140084015800e002c6054013811e170c00b4011800e000428b935f27cd003e0038003000202cc8cf819b00f22faa006c00f0652001c0068005001e1044372936700020d3400980090022006c3fd8031285a50a43a486d1002a449c00180fd124a22b439b96cd0a06185c4ed84d703065c5a00dc001136a003a00ac00700020034002800f0dca004c004915f26961d2436880150bca17a4b908be92e9e31aa00ac74900020034002800f0dca004c00486d122be4d2c9b3802f002a17bc4578bea802b2fdcba78c9c8027001c47e80e08023001c0068005001e104411c8964801f0034002800f2e42001a007c00f003600b400880cb22a2033a008c007001e00b4006800526ce000c00a82392d6e002436885e30036003c013802c801f0034002917f00220094006800526ce004c00e800f17ee06645af400f800e0034002801526ce00440128013003a1d2400b8239069a164c01196b7123a002487686d1001e1b6c20680f9098a2da200ec0070ad213ec27c85930039004e0088025002617a4015402f800e0034b9080048057001c24485670aca164cb4b85508027001c0088025001a00149b3834f251617a448e90ed233e004c2c9815518d5004e006800526ce0d3c015801300b900ae697924917e1009601f8007001a00141ed91b507ba0352008c00d000a4d9c1a6801107b646d400f85e90311007e01f803709f50046006800526ce0d3400d85e5002e0094008856909f60076b4b850c8023008c48e90ed0021006e00680ea802b00340029367012600540018017000e0034002936700621fec1a6803f00462474876801b101e007c5b4401b800e4d9c3fd801b00b9005e0368002802b001c049800d000a4d9c01887fb069a005400b8045016e008c491802b0bc614943b3800711c24d9c018874921e65cb405c887b066a0fd468f801d00b500ae0039721019e0fd40654017802a0034002936700d900560038093001a00149b380310ff600041a680150a2e495c901831f002e00fc01185e91252203460f8b5903322fc200bc007001a00149b380310ff60d3402280b7257e24a44068c1e802b001c006800526ce00c43a487fb00121b44b908015004e178c06780170195009e05d922701710056893891d21da17a42f2812b2cce2d42009c01f16b10036003801500260784000800d07020e141be802b0a3e147403a802f0d8e1afc8be803b0c3a002c02f8026805f004c006802b070a0e0400a81e123864484129802f220603a401e402f800e004c0068381002a0e140f0802b23864484129817d04360a9c143837d005e012482e9041204a3c8c4c880ed01e900be0f0912102e20f648489155011100ae003800d002a0d34009817d032a0ef4153800123ea0b740038055001a00541a6801302fa06541de82a707020e1400091f523860df40f08293288e0124129905d217642e47919041204a125407d899110e222ec27b850e801b001c00981e1001a563c00a802b0b12188400081cd039e47da015c0070a2e00ac30e80428057001c009800d02f2086c663851f03c2563c2c4852b0f02047c311856f1c5e54bc01591e901be1c840ea8af9057a050a006c02f002a004c0f08047001a383c4f892b8801b001c000800d136a27c4988861d03ad011e0f0804d0126012405a804f008d013600a802f07d207848908049016a417483f842d23ce07a2017c061009a00540178061000247d41ed91030092013e027907e809b000400a802f23ea00f4026834307b207144b2404d805e000400a80490e0a417483f90bb217235647ae842d0dc2125414e82d902de479c8208eb5009a3ef201ed103008d00be0038001002a1c243fd81e123ea004c017805f007900be00380010e121fec02f800101e21c1200ac013000200bc00a4053a30246fa023c1e1009202d484c402f800e08fc11e81e101260ca4197802f0092086c09c80d1000e38ac0f086f500160da40f44015802a00ce00386210dfe188a00ac0070b12004c0f0817f255e053a009c007069a004c00a80470066014c314807d1db1014e003823d00de02448e74033800e014c00a801303c20d343fd91cf047a00ca029c047002a07840324047802a078402383292241011e0038015002614740378046802b001c00980150a3a014c0f080010016421c02c861d06fe0e0c93c80dc802b014c0ed805300b2001c00087090026014c8fa801503c202d40d7834d032a4bcc1c18063285214d406e4063800e186c8434015802a) (q (ReplayFast.packedGroup 4 0x4028800b00060e442f2802c80070004005800d001e000c0288009000a17ac03b4009800e0004028800d007e003c008800929d20104476892311c2249447986cd0c56023404980710016000c0dc80d903b20324292876700ee24244d7976300e500460008007001a003c028809300e2002c00186d105de0014b9080c90bc601da007c093000e0004028803f001e002c00880090a2e53a4062828d09da093c2258cdb177217a45d14011800201440468763037200fc00590a10da2248c48e88e121da599c0088b8716560fe4b45801b033a0ccc00a9591177500462f68005000e0144b9080010bd217945ce400f800e0634008800f006900460078363000e00040048051001e0044046831f001614740098031007e4284494880d006608a411c8435000a0fec07983ff00a6027a009c007008618a2005c00b000d004600381310022147c17a4011800e02640c5400f800e167c0038001047a0144006808d001e00fc0dc80112e72002400586d12142247487680130ec6599c00b8019173e1b6c00d8021230500660008007007e17a42f285ed173a00640024013800e0004028800d011a003c01f823d00225ce400490a1124a22b400586290a06007a008c001000e0144006800f037200fc04680110012002c36890a1124a247445690ed0026) (ReplayFast.packedGroup 0 0xe0004028800b000600c40168391000a0e5cb8485f6800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38873 : (runProg 6 (evenMask 217) (s38873,get4 s38873 0) p38873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h86 h91 h96 h103 h106 h110 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38873 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R Z7473 u64 64),(R u1 Z7 1)⟩,⟨Z722,Z4511,Z722,Z722⟩,⟨Z1567,Z5557,Z1567,Z1567⟩,⟨(R u47 Z2455 47),Z6502,(R u47 Z2455 47),(R u47 Z2455 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3585,(R Z7704 u64 64),(R u68 Z169 68)⟩,⟨(R u91 Z958 91),Z4705,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1817 u103 103),(R Z5735 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2689 u56 56),Z6757,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,Z5031,Z1161,Z1161⟩,⟨Z2000,Z5978,Z2000,Z2000⟩,⟨(R u120 (R Z2906 u118 118) 120),Z6948,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4228,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1373 91),Z5328,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2264 u42 42),Z6238,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7226 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,Z7533,(R u65 Z25 65)⟩,⟨(R Z754 u111 111),(R Z4552 u103 103),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1611 32),Z5585,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6564,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3641,(R Z7750 u110 110),(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),Z4929,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z5794,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2710 120),(R Z6828 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),Z5054,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2078 u103 103),Z6038,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2931 121),(R Z7000 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4280,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1393 91),(R Z5366 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2282 106),Z6306,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3094,(R Z7292 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R Z7601 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z809 u96 96),Z4626,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1692 65),Z5679,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,Z6630,Z2580,Z2580⟩⟩,⟨⟨(R u78 Z269 78),Z3727,(R Z7799 u110 110),(R u78 Z269 78)⟩,⟨(R u117 Z1062 117),Z4970,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u103 103),Z5825,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2747 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4058,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1271 121),Z5234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),(R Z6100 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4378 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,Z5396,Z1450,Z1450⟩,⟨Z2351,Z6366,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3491,Z7660,(R u4 Z153 4)⟩,⟨Z899,Z4666,Z899,Z899⟩,⟨(R u106 Z1755 106),Z5706,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,(R Z6688 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z330 u103 103),Z3757,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5001,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z1957,Z5850,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6916 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,⟨Z1314,Z5278,Z1314,Z1314⟩,⟨(R u47 Z2207 47),(R Z6168 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2999,(R Z7151 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z705,Z4478,Z705,Z705⟩,⟨Z1507,Z5526,Z1507,Z1507⟩,⟨(R u47 Z2411 47),Z6426,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R Z7479 u110 110),(R u1 Z12 1)⟩,⟨Z732,(R Z4522 u103 103),Z732,Z732⟩,⟨(R u91 Z1591 91),Z5561,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 Z2461 47),(R Z6518 u110 110),(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3593,(R Z7714 u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),Z4722,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z5741 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z6782,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z3837,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,Z5036,Z1165,Z1165⟩,⟨Z2034,Z5994,Z2034,Z2034⟩,⟨(R u120 (R Z2911 u118 118) 120),Z6964,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4242,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1378 91),Z5333,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2269 106),Z6256,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3074 u64 64),Z7248,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R Z7562 u110 110),(R u65 Z29 65)⟩,⟨Z758,Z4600,Z758,Z758⟩,⟨(R u32 Z1618 32),(R Z5656 u103 103),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2506 u110 110),Z6578,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z225,Z3647,(R Z7758 u64 64),Z225⟩,⟨(R u68 Z1012 68),Z4936,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5804,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6833,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u86 Z1212 86) 120),(R Z5197 u103 103),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R u57 Z2099 57),Z6050,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2935 121),(R Z7018 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4288,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1407 32),(R Z5371 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2293,Z6322,Z2293,Z2293⟩,⟨Z3098,(R Z7306 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R (R Z7629 u64 64) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5684,Z1706,Z1706⟩,⟨Z2601,(R Z6650 u64 64),Z2601,Z2601⟩⟩,⟨⟨Z301,Z3733,(R Z7819 u110 110),Z301⟩,⟨(R u117 Z1069 117),Z4974,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1929,Z5830,Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z6893,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4078 u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),Z5251,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2182 106),Z6114,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2953 57),Z7086,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4394,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨(R (R Z2371 u14 14) u42 42),Z6382,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3158,Z7412,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,Z7671,(R u4 Z157 4)⟩,⟨Z914,Z4671,Z914,Z914⟩,⟨Z1777,(R Z5719 u103 103),Z1777,Z1777⟩,⟨Z2659,(R Z6710 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z335 4),Z3776,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1132,(R Z5006 u103 103),Z1132,Z1132⟩,⟨(R (R Z1974 u110 110) u118 118),Z5856,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u117 Z2845 117),(R Z6931 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4117,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,Z5289,Z1326,Z1326⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z7179,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4486,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5533 u103 103),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u47 Z2415 47),(R Z6446 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3260 u111 111),Z7448,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7492,(R u1 Z16 1)⟩,⟨Z737,(R Z4530 u103 103),Z737,Z737⟩,⟨(R u91 Z1596 91),Z5566,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2469,Z6534,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z180 1),Z3613,(R Z7732 u64 64),(R u1 Z180 1)⟩,⟨(R u4 Z982 4),Z4728,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z5746 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2699 120),Z6786,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z384,Z3859,Z384,Z384⟩,⟨Z1175,Z5041,Z1175,Z1175⟩,⟨(R Z2056 u56 56),Z6010,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2918 57),(R Z6981 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z613,Z4250,Z613,Z613⟩,⟨(R u91 Z1385 91),Z5354,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2273,Z6270,Z2273,Z2273⟩,⟨Z3084,Z7260,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R Z7577 u64 64),(R u65 Z33 65)⟩,⟨(R u32 Z777 32),Z4614,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5661 u103 103),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3686,(R (R Z7765 u64 64) u110 110),(R (R Z253 u14 14) u22 22)⟩,⟨Z1023,Z4944,Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z5814,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6842,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3883,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5223,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6066,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7030 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z637,Z4296,Z637,Z637⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2320,(R Z6336 u110 110),Z2320,Z2320⟩,⟨Z3102,Z7344,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,(R Z7642 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,Z4646,Z879,Z879⟩,⟨(R Z1736 u42 42),Z5688,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2609 u118 118),Z6666,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨Z306,Z3743,(R Z7832 u64 64),Z306⟩,⟨(R u86 Z1110 86),(R Z4991 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1938,Z5837,Z1938,Z1938⟩,⟨(R u53 Z2761 53),Z6903,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z519 u27 27),Z4088,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1296,(R Z5259 u103 103),Z1296,Z1296⟩,⟨(R u106 Z2186 106),Z6130,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7120,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4402,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1495,Z5407,Z1495,Z1495⟩,⟨(R u47 Z2403 47),(R Z6400 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3180 u64 64),(R Z7430 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,(R (R Z7684 u64 64) u110 110),(R u68 Z161 68)⟩,⟨Z940,Z4682,Z940,Z940⟩,⟨Z1789,(R Z5724 u103 103),Z1789,Z1789⟩,⟨Z2663,Z6717,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1141,(R Z5011 u103 103),Z1141,Z1141⟩,⟨(R u47 Z1982 47),Z5868,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2892 120),Z6936,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4190,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,Z5293,Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z6206,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3027 121),Z7192,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z713,Z4494,Z713,Z713⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5539 u103 103),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u47 Z2419 47),Z6466,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3293,Z7456,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7521 u64 64),(R u65 Z21 65)⟩,⟨Z745,(R Z4542 u103 103),Z745,Z745⟩,⟨(R Z1603 u96 96),Z5571,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2498,Z6546,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R Z7737 u110 110),(R u65 Z206 65)⟩,⟨(R u4 Z989 4),Z4923,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5789,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),(R Z6805 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3866,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1179,Z5046,Z1179,Z1179⟩,⟨Z2071,(R Z6026 u64 64),Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R Z6991 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4266,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),Z5361,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2278,Z6286,Z2278,Z2278⟩,⟨Z3089,(R Z7279 u110 110),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R Z7593 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z788 78),Z4621,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1659,Z5674,Z1659,Z1659⟩,⟨Z2560,(R Z6614 u110 110),Z2560,Z2560⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3692,(R Z7783 u110 110),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4950,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1905 117),Z5820,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6858,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3947,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1253 57),Z5228,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7038,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z641,Z4308,Z641,Z641⟩,⟨(R u91 Z1430 91),Z5391,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6350,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7364,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3472,(R Z7651 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z891 86),Z4652,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u106 Z1746 106),Z5693,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,(R Z6676 u110 110),Z2623,Z2623⟩⟩,⟨⟨Z315,Z3750,(R Z7848 u64 64),Z315⟩,⟨(R u86 Z1119 86),Z4996,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z531 91),Z4092,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1305,(R Z5265 u103 103),Z1305,Z1305⟩,⟨(R u47 Z2194 47),Z6146,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2979 121),(R Z7136 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4416,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,(R Z5521 u103 103),Z1499,Z1499⟩,⟨(R u47 Z2407 47),Z6412,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7436,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3563,(R Z7693 u110 110),(R u68 Z165 68)⟩,⟨(R u91 Z945 91),Z4690,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1813 u103 103),(R Z5730 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,Z6736,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z352 4),Z3799,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1153,Z5027,Z1153,Z1153⟩,⟨Z1990,Z5962,Z1990,Z1990⟩,⟨(R u120 Z2902 120),Z6941,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z574 68),Z4218,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5298,Z1340,Z1340⟩,⟨(R Z2241 u111 111),(R Z6220 u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7198 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 Z718 47),Z4506,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1557 32),Z5552,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2424 47),(R Z6490 u64 64),(R u47 Z2424 47),(R u47 Z2424 47)⟩,⟨(R u120 Z3304 120),Z7461,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,Z7474,(R u1 Z8 1)⟩,⟨(R u47 Z723 47),Z4512,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1568,Z5558,Z1568,Z1568⟩,⟨(R u47 Z2456 47),Z6506,(R u47 Z2456 47),(R u47 Z2456 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3586,(R Z7708 u110 110),(R u68 Z170 68)⟩,⟨(R u91 Z961 91),Z4706,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,(R Z5736 u103 103),Z1818,Z1818⟩,⟨(R Z2691 u56 56),Z6779,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1162,Z5033,Z1162,Z1162⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u120 (R Z2907 u118 118) 120),Z6951,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4230,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1374 91),(R Z5329 u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2266 u42 42),Z6242,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3052,Z7228,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,Z7534,(R u65 Z26 65)⟩,⟨(R Z755 u111 111),Z4590,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1612 32),Z5586,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6566 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3642,(R Z7753 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),Z4930,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6829,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1190 32),Z5055,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7005 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4282,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1394,(R Z5367 u103 103),Z1394,Z1394⟩,⟨(R u106 Z2284 106),Z6310,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3095,Z7296,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R Z7614 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z811,Z4628,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6634,Z2581,Z2581⟩⟩,⟨⟨(R u86 Z270 86),Z3729,(R Z7802 u64 64),(R u86 Z270 86)⟩,⟨(R u117 Z1064 117),Z4971,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6884,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z482 106),Z4060,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5247 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2176 106),Z6102,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),(R Z7078 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4380 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1455,Z5397,Z1455,Z1455⟩,⟨Z2356,Z6370,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7400,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3493,Z7665,(R u4 Z154 4)⟩,⟨(R u86 Z901 86),Z4668,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1761,Z5707,Z1761,Z1761⟩,⟨Z2646,(R Z6694 u110 110),Z2646,Z2646⟩⟩,⟨⟨(R Z332 u103 103),Z3762,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z5003 u103 103),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z1963,Z5851,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6917,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,⟨Z1316,Z5282,Z1316,Z1316⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨(R u57 Z3000 57),(R (R Z7169 u64 64) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z706,Z4480,Z706,Z706⟩,⟨(R u32 Z1513 32),Z5529,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2412 47),Z6430,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3233 u64 64),(R Z7443 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R Z7482 u64 64),(R u1 Z13 1)⟩,⟨Z733,(R Z4524 u103 103),Z733,Z733⟩,⟨(R u91 Z1592 91),Z5563,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2463 47),Z6526,(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3594,Z7716,(R u68 Z174 68)⟩,⟨(R u4 Z976 4),Z4725,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R Z5742 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,Z6783,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z377 68),Z3841,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1169,Z5037,Z1169,Z1169⟩,⟨Z2052,Z5998,Z2052,Z2052⟩,⟨(R u57 Z2914 57),(R Z6967 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4243,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),Z5334,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2270 106),Z6260,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3075 u64 64),(R Z7253 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7567,(R u65 Z30 65)⟩,⟨Z765,Z4602,Z765,Z765⟩,⟨(R u32 Z1620 32),(R Z5657 u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6588 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3651,(R Z7759 u110 110),Z228⟩,⟨(R u68 Z1013 68),Z4938,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5806,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6837,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1215 120),Z5200,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6054,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2936 121),(R Z7021 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4290,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1412 32),(R Z5372 u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨Z3099,Z7332,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,Z7637,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨Z2602,(R Z6652 u64 64),Z2602,Z2602⟩⟩,⟨⟨Z302,Z3739,(R Z7822 u64 64),Z302⟩,⟨(R u86 Z1103 86),Z4976,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1931,Z5831,Z1931,Z1931⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6900 u64 64),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z515,(R Z4079 u103 103),Z515,Z515⟩,⟨(R u121 Z1280 121),Z5253,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6118,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2955 57),(R Z7094 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4396,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1471,Z5402,Z1471,Z1471⟩,⟨(R Z2372 u14 14),(R Z6386 u110 110),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3177,Z7423,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,(R Z7672 u64 64),(R u4 Z158 4)⟩,⟨Z917,Z4672,Z917,Z917⟩,⟨Z1782,(R Z5720 u103 103),Z1782,Z1782⟩,⟨Z2660,(R Z6712 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z339 4),Z3778,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,(R Z5007 u103 103),Z1134,Z1134⟩,⟨(R (R Z1975 u110 110) u118 118),Z5861,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u117 Z2847 117),Z6932,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4118,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z5290,Z1328,Z1328⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R u57 Z3011 57),(R Z7184 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,Z4488,Z710,Z710⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5534 u103 103),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u47 Z2416 47),(R Z6448 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R Z3263 u111 111),(R Z7449 u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R Z7511 u64 64),(R u1 Z17 1)⟩,⟨Z739,(R Z4532 u103 103),Z739,Z739⟩,⟨(R u91 Z1597 91),Z5567,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2472,Z6538,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z186 1),Z3614,Z7733,(R u1 Z186 1)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5750 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z6787,Z2700,Z2700⟩⟩,⟨⟨Z387,Z3860,Z387,Z387⟩,⟨Z1176,Z5042,Z1176,Z1176⟩,⟨Z2067,(R Z6014 u110 110),Z2067,Z2067⟩,⟨(R u57 Z2920 57),Z6982,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z615,Z4252,Z615,Z615⟩,⟨(R u91 Z1386 91),Z5355,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2274,Z6274,Z2274,Z2274⟩,⟨Z3085,(R Z7261 u110 110),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R Z7584 u110 110),(R u65 Z34 65)⟩,⟨(R Z780 u14 14),Z4616,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5662 u103 103),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3689,(R Z7768 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u53 Z1038 53),Z4945,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5815,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6847 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3884,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1235,(R Z5224 u103 103),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6070,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),(R Z7032 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z638,Z4302,Z638,Z638⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,⟨Z3103,Z7353,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,Z7643,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z885 u22 22),Z4647,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1738 u42 42),Z5690,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2610,(R Z6670 u64 64),Z2610,Z2610⟩⟩,⟨⟨Z307,Z3745,(R Z7833 u110 110),Z307⟩,⟨(R u86 Z1113 86),Z4993,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1939,Z5838,Z1939,Z1939⟩,⟨Z2806,Z6906,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z522 91),Z4089,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1299,(R Z5260 u103 103),Z1299,Z1299⟩,⟨(R (R u106 Z2187 106) u110 110),Z6134,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2976 121),(R Z7124 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4404,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,Z5411,Z1496,Z1496⟩,⟨(R u47 Z2404 47),Z6402,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3181 u64 64),(R Z7433 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3539,(R Z7687 u64 64),(R u68 Z162 68)⟩,⟨(R Z941 u27 27),Z4683,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1790,(R Z5725 u103 103),Z1790,Z1790⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1143,Z5021,Z1143,Z1143⟩,⟨Z1984,Z5872,Z1984,Z1984⟩,⟨(R u120 Z2893 120),Z6937,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4198,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,Z5295,Z1337,Z1337⟩,⟨(R Z2238 u111 111),Z6210,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3028 121),Z7193,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4496,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1553,(R Z5540 u103 103),Z1553,Z1553⟩,⟨(R u47 Z2420 47),Z6470,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R u120 Z3295 120),(R Z7457 u110 110),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R Z7527 u110 110),(R u65 Z22 65)⟩,⟨Z748,(R Z4546 u103 103),Z748,Z748⟩,⟨(R u32 Z1607 32),Z5575,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2499,Z6550,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7739,(R u65 Z207 65)⟩,⟨(R u4 Z990 4),Z4925,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z5790,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2705 120),Z6807,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,Z5048,Z1180,Z1180⟩,⟨(R u120 Z2072 120),(R Z6028 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2928 57),Z6992,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4268,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u91 Z1390 91),Z5362,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2279 106),Z6294,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3090,(R Z7282 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7595,(R u4 (R u1 Z38 1) 4)⟩,⟨Z791,Z4622,Z791,Z791⟩,⟨(R u1 Z1663 1),Z5675,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,Z6622,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z263 78),Z3696,(R Z7792 u110 110),(R u78 Z263 78)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4951,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1907 117),Z5821,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6861,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3967,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5229,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2128 121),(R Z6086 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7042,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,Z4310,Z644,Z644⟩,⟨Z1436,Z5392,Z1436,Z1436⟩,⟨(R Z2346 u110 110),Z6354,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7365,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3475,Z7652,(R u4 Z145 4)⟩,⟨Z892,Z4656,Z892,Z892⟩,⟨(R u106 Z1749 106),Z5695,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,Z6682,Z2634,Z2634⟩⟩,⟨⟨Z321,Z3753,(R (R Z7851 u64 64) u110 110),Z321⟩,⟨(R (R u86 Z1124 86) u118 118),Z4997,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1949,Z5844,Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z6912,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z532,Z4094,Z532,Z532⟩,⟨Z1310,(R Z5266 u103 103),Z1310,Z1310⟩,⟨(R u47 Z2196 47),(R Z6154 u110 110),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7137,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4418,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1500,Z5523,Z1500,Z1500⟩,⟨(R u47 Z2408 47),Z6414,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3206 u118 118),Z7437,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,(R Z7696 u64 64),(R u68 Z166 68)⟩,⟨(R u91 Z948 91),Z4692,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1814 u103 103),(R Z5731 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,Z6740,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,Z5028,Z1157,Z1157⟩,⟨(R u47 Z1992 47),Z5966,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u120 Z2903 120),(R Z6942 u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1368 91),Z5302,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7200,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z719,Z4508,Z719,Z719⟩,⟨(R u32 Z1561 32),Z5553,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2425 47),(R Z6492 u64 64),(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨(R u120 Z3307 120),Z7466,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z7475 u110 110),(R u1 Z9 1)⟩,⟨(R u47 Z724 47),(R Z4518 u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1569,Z5559,Z1569,Z1569⟩,⟨(R u47 Z2458 47),Z6510,(R u47 Z2458 47),(R u47 Z2458 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3589,Z7710,(R u68 Z171 68)⟩,⟨Z966,Z4707,Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5737 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u56 56),Z6780,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3833,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,Z5034,Z1163,Z1163⟩,⟨Z2031,Z5986,Z2031,Z2031⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z6958 u64 64),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z4234,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),Z5331,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2267,Z6246,Z2267,Z2267⟩,⟨Z3072,(R Z7237 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7535 u110 110),(R u65 Z27 65)⟩,⟨(R Z756 u111 111),Z4592,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1614 32),(R Z5654 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6568 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3644,Z7754,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),Z4934,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5797,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6831,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5056,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u57 Z2095 57),Z6043,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z7008 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4284,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1405 32),(R Z5368 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2285,Z6314,Z2285,Z2285⟩,⟨Z3096,Z7298,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R Z7617 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z6638 u110 110),Z2582,Z2582⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3730,(R Z7807 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u117 Z1065 117),Z4972,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨(R u117 Z2749 117),Z6886,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4068,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5249,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2177 106),Z6106,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),Z7083,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4388,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1461,Z5398,Z1461,Z1461⟩,⟨Z2362,Z6374,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7402,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3495,(R Z7666 u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z903 86),Z4669,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨Z2649,(R (R Z6698 u64 64) u110 110),Z2649,Z2649⟩⟩,⟨⟨(R Z333 u103 103),Z3763,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1129,(R Z5004 u103 103),Z1129,Z1129⟩,⟨(R (R Z1971 u110 110) u118 118),Z5852,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6923,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4114,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5284,Z1317,Z1317⟩,⟨Z2219,Z6174,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z7172 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z707,Z4482,Z707,Z707⟩,⟨(R u86 Z1531 86),Z5530,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u47 Z2413 47),(R Z6434 u110 110),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3258 u111 111),Z7444,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,(R Z7484 u110 110),(R u1 Z14 1)⟩,⟨Z734,(R Z4526 u103 103),Z734,Z734⟩,⟨Z1593,Z5564,Z1593,Z1593⟩,⟨Z2465,(R Z6530 u64 64),Z2465,Z2465⟩⟩,⟨⟨Z175,Z3595,(R Z7728 u110 110),Z175⟩,⟨(R u4 Z978 4),Z4726,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5744 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2697 120),Z6784,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1172,Z5039,Z1172,Z1172⟩,⟨(R Z2053 u56 56),Z6002,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2916 57),(R Z6970 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z595,Z4246,Z595,Z595⟩,⟨(R u91 Z1381 91),Z5339,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2271 106),Z6262,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3077 u64 64),(R Z7256 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R Z7574 u110 110),(R u65 Z31 65)⟩,⟨(R u32 Z766 32),Z4604,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1623 32),(R Z5658 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3675,(R Z7762 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u68 Z1015 68),Z4940,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z5808,Z1865,Z1865⟩,⟨(R u53 Z2725 53),(R Z6838 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u120 Z1218 120),Z5201,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6058,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2937 121),(R Z7023 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4291,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1413 32),Z5382,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2296 47),Z6330,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3100,Z7334,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R Z7639 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,Z4644,Z859,Z859⟩,⟨(R Z1734 u42 42),Z5686,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2607 u118 118),Z6654,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z303,Z3741,(R Z7826 u64 64),Z303⟩,⟨(R u86 Z1104 86),Z4977,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1935,Z5835,Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4080 u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨(R (R u106 Z2184 106) u110 110),Z6122,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2973 121),Z7110,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4398,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1472,Z5403,Z1472,Z1472⟩,⟨(R (R Z2374 u14 14) u42 42),Z6394,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3178,Z7424,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,(R Z7677 u64 64),(R u68 Z159 68)⟩,⟨Z924,Z4674,Z924,Z924⟩,⟨Z1787,(R Z5722 u103 103),Z1787,Z1787⟩,⟨Z2661,Z6714,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z340 4),Z3780,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,(R Z5009 u103 103),Z1135,Z1135⟩,⟨(R (R Z1976 u110 110) u118 118),Z5862,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u120 Z2890 120),Z6933,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4119,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,Z5291,Z1331,Z1331⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7187 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R u86 Z1544 86),(R Z5535 u103 103),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u47 Z2417 47),Z6450,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3291,Z7451,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7518 u110 110),(R u1 Z18 1)⟩,⟨Z742,(R Z4534 u103 103),Z742,Z742⟩,⟨(R u91 Z1598 91),Z5569,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2480 u64 64),Z6542,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z3615,Z7735,(R u1 Z192 1)⟩,⟨(R u4 Z986 4),Z4732,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z5751 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,Z6791,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z5044,Z1177,Z1177⟩,⟨(R u120 Z2068 120),(R Z6016 u110 110),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2921 57),Z6984,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z619,Z4258,Z619,Z619⟩,⟨(R u91 Z1387 91),Z5356,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2275,(R Z6278 u110 110),Z2275,Z2275⟩,⟨Z3086,(R Z7264 u64 64),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7586,Z35⟩,⟨(R u78 Z785 78),Z4618,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5672,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6606,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3690,(R Z7775 u64 64),(R u78 Z256 78)⟩,⟨(R u53 Z1041 53),Z4946,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5816,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z6852 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3886,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),Z5226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z639,Z4303,Z639,Z639⟩,⟨(R u91 Z1424 91),Z5389,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6346 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3104,(R Z7361 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,Z7646,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z887 u22 22),Z4648,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1743 106),Z5691,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u118 118),(R Z6672 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z309,Z3746,(R (R Z7839 u64 64) u110 110),Z309⟩,⟨(R u86 Z1114 86),Z4994,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1942,Z5840,Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z6907,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z525 91),Z4090,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1300,(R Z5261 u103 103),Z1300,Z1300⟩,⟨(R (R u106 Z2188 106) u110 110),Z6138,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2977 121),Z7126,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4410,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,Z5416,Z1497,Z1497⟩,⟨(R u47 Z2405 47),Z6406,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3182 u64 64),Z7434,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3540,Z7688,(R u68 Z163 68)⟩,⟨(R Z942 u27 27),Z4686,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1799,(R Z5727 u103 103),Z1799,Z1799⟩,⟨Z2666,Z6725,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3794,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,Z5022,Z1146,Z1146⟩,⟨(R u47 Z1985 47),Z5954,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u120 Z2894 120),Z6939,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4206,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,Z5296,Z1338,Z1338⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7196,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u47 Z715 47),Z4502,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u32 Z1555 32),(R Z5541 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2421 47),(R Z6478 u110 110),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R u120 Z3298 120),Z7459,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7530 u64 64),(R u65 Z23 65)⟩,⟨Z752,(R Z4548 u103 103),Z752,Z752⟩,⟨(R u32 Z1608 32),Z5576,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2500,(R Z6556 u110 110),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z208 65),Z3635,(R Z7740 u64 64),(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R Z4926 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5791,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,Z6818,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z405 1),Z3873,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1181,Z5049,Z1181,Z1181⟩,⟨(R u120 Z2073 120),Z6030,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2929 57),Z6996,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4270 u103 103),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1391 91),(R Z5364 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2280 106),Z6298,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3091,(R Z7286 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,(R Z7596 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u78 Z797 78),Z4623,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1674 1),Z5677,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u86 Z264 86),Z3725,(R (R Z7793 u64 64) u110 110),(R u86 Z264 86)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4967,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1914 117),Z5822,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6862 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4054,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1268 121),Z5232,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),Z6094,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2945 121),Z7044,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z645,Z4312,Z645,Z645⟩,⟨(R Z1446 u96 96),Z5394,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2347 u111 111),Z6358,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7366 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3488,(R Z7656 u110 110),(R u4 Z146 4)⟩,⟨(R u86 Z895 86),Z4662,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1750,Z5697,Z1750,Z1750⟩,⟨Z2635,(R Z6685 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z328,Z3754,Z328,Z328⟩,⟨(R (R u86 Z1125 86) u118 118),Z4999,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1951,Z5845,Z1951,Z1951⟩,⟨(R u53 Z2821 53),(R Z6913 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4096,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1311,(R Z5267 u103 103),Z1311,Z1311⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨(R u121 Z2981 121),(R Z7141 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4420,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1501 32),Z5524,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2409 47),Z6418,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7438,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,Z7697,(R u68 Z167 68)⟩,⟨(R u91 Z952 91),Z4702,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1815,(R Z5732 u103 103),Z1815,Z1815⟩,⟨Z2680,Z6749,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3803,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,Z5029,Z1158,Z1158⟩,⟨(R u47 Z1995 47),Z5970,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2904 120),Z6944,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4222,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),Z5311,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2248,(R Z6232 u64 64),Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R Z7201 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4509,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1562 32),Z5554,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2427 47),Z6494,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨(R Z3313 u96 96),(R Z7470 u110 110),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R Z7478 u64 64),(R u1 Z11 1)⟩,⟨(R u47 Z725 47),(R Z4520 u103 103),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u91 Z1590 91),Z5560,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2459 47),Z6514,(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3591,(R Z7711 u64 64),(R u68 Z172 68)⟩,⟨Z970,Z4708,Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z5740 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),Z6781,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,Z5035,Z1164,Z1164⟩,⟨Z2032,Z5990,Z2032,Z2032⟩,⟨(R u120 (R Z2909 u118 118) 120),Z6961,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4236,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),Z5332,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2268 u42 42),Z6250,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3073 u64 64),Z7242,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7545 u64 64),(R u65 Z28 65)⟩,⟨(R Z757 u111 111),Z4596,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1617 32),(R Z5655 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2505 u111 111),Z6570,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3645,Z7757,(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),Z4935,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6832,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1211 86),Z5194,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R Z7015 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4286,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1406 32),(R Z5370 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2287,Z6318,Z2287,Z2287⟩,⟨Z3097,(R Z7303 u110 110),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z88,Z3428,(R Z7626 u64 64),Z88⟩,⟨(R u65 Z840 65),Z4638,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6646,Z2585,Z2585⟩⟩,⟨⟨Z281,Z3732,(R (R Z7814 u64 64) u110 110),Z281⟩,⟨(R u117 Z1067 117),Z4973,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1926,Z5829,Z1926,Z1926⟩,⟨(R u117 Z2750 117),Z6890,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,(R Z4077 u103 103),Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5250,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2178 106),Z6110,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),Z7084,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4392,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1469,Z5400,Z1469,Z1469⟩,⟨(R (R Z2370 u14 14) u42 42),Z6378,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3496,(R Z7669 u110 110),(R u4 Z156 4)⟩,⟨(R u86 Z908 86),Z4670,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1771,(R Z5718 u103 103),Z1771,Z1771⟩,⟨Z2658,(R (R Z6700 u64 64) u110 110),Z2658,Z2658⟩⟩,⟨⟨Z334,Z3775,Z334,Z334⟩,⟨Z1130,(R Z5005 u103 103),Z1130,Z1130⟩,⟨(R Z1973 u118 118),Z5855,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2843 117),(R Z6928 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4116,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,Z5285,Z1325,Z1325⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7173,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z708,Z4484,Z708,Z708⟩,⟨(R u78 Z1532 78),Z5531,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u47 Z2414 47),Z6442,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3259,Z7447,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R (R Z7485 u64 64) u110 110),(R u1 Z15 1)⟩,⟨Z736,(R Z4528 u103 103),Z736,Z736⟩,⟨Z1595,Z5565,Z1595,Z1595⟩,⟨Z2467,(R Z6532 u64 64),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z176 1),Z3596,(R (R Z7729 u64 64) u110 110),(R u1 Z176 1)⟩,⟨(R u4 Z980 4),Z4727,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z5745 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2698 120),Z6785,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1174,Z5040,Z1174,Z1174⟩,⟨(R Z2055 u56 56),Z6006,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2917 57),(R Z6978 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨(R u91 Z1384 91),(R Z5352 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2272 106),Z6266,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3078 u64 64),Z7259,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7576,(R u65 Z32 65)⟩,⟨(R u32 Z768 32),Z4612,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1627 32),(R Z5660 u103 103),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3684,(R Z7764 u110 110),(R Z250 u14 14)⟩,⟨(R u68 Z1016 68),(R Z4941 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5810,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6839,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5207,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6062,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7026 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4294,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1418 u27 27),Z5383,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2299 47),(R Z6334 u110 110),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3101,(R Z7342 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,Z7641,(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,Z4645,Z864,Z864⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨(R Z2608 u118 118),(R Z6658 u110 110),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z304,Z3742,(R (R Z7829 u64 64) u110 110),Z304⟩,⟨(R u86 Z1108 86),Z4978,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1937,Z5836,Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6902,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z518 u27 27),Z4086,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1290,Z5257,Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u110 110),Z6126,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2974 121),(R Z7117 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4400,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5406,Z1476,Z1476⟩,⟨(R u47 Z2402 47),(R Z6398 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3179 u64 64),Z7428,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,(R Z7681 u64 64),(R u68 Z160 68)⟩,⟨(R Z938 u27 27),Z4676,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1788,(R Z5723 u103 103),Z1788,Z1788⟩,⟨Z2662,Z6716,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z341 4),Z3784,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,(R Z5010 u103 103),Z1137,Z1137⟩,⟨(R u47 Z1979 47),Z5867,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u120 Z2891 120),Z6935,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4120,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,Z5292,Z1335,Z1335⟩,⟨(R Z2236 u111 111),Z6202,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3026 121),Z7191,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4492,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u78 Z1545 78),(R Z5537 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u47 Z2418 47),Z6454,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u120 Z3292 120),(R Z7452 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7520,(R u65 Z20 65)⟩,⟨Z743,(R Z4536 u103 103),Z743,Z743⟩,⟨Z1599,Z5570,Z1599,Z1599⟩,⟨Z2497,Z6544,Z2497,Z2497⟩⟩,⟨⟨(R u65 Z202 65),Z3619,Z7736,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),Z4921,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z5752 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z6797,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,Z5045,Z1178,Z1178⟩,⟨(R u120 Z2070 120),Z6022,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2922 57),Z6990,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4260,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1388 91),Z5357,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R Z6280 u110 110),Z2276,Z2276⟩,⟨Z3088,(R Z7277 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,(R Z7587 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z786 78),Z4620,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5673,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6610,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u86 Z257 86),Z3691,(R Z7778 u110 110),(R u86 Z257 86)⟩,⟨(R u53 Z1043 53),Z4949,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z5817,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R Z6855 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3911,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1245 57),Z5227,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7036 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z640,Z4306,Z640,Z640⟩,⟨(R u91 Z1429 91),Z5390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6348 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3105,Z7363,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R Z7648 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,Z4650,Z888,Z888⟩,⟨Z1744,Z5692,Z1744,Z1744⟩,⟨Z2613,(R Z6674 u110 110),Z2613,Z2613⟩⟩,⟨⟨Z310,Z3749,(R (R Z7845 u64 64) u110 110),Z310⟩,⟨(R u86 Z1116 86),Z4995,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1945,Z5841,Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z6908,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4091,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1302,(R Z5263 u103 103),Z1302,Z1302⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7127 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4414,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,Z5417,Z1498,Z1498⟩,⟨(R u47 Z2406 47),Z6410,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3183,Z7435,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3547,Z7691,(R u68 Z164 68)⟩,⟨Z944,Z4688,Z944,Z944⟩,⟨Z1805,(R Z5729 u103 103),Z1805,Z1805⟩,⟨Z2668,(R Z6730 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3795,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,Z5026,Z1151,Z1151⟩,⟨(R u47 Z1986 47),Z5958,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2895 120),Z6940,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4210 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,Z5297,Z1339,Z1339⟩,⟨(R Z2240 u111 111),(R Z6218 u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3036 121),Z7197,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z716,Z4504,Z716,Z716⟩,⟨(R u32 Z1556 32),Z5551,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2423 47),Z6486,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨(R u120 Z3301 120),(R Z7460 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z7531,(R u65 Z24 65)⟩,⟨(R Z753 u111 111),(R Z4550 u103 103),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1609 32),Z5580,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6562,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,(R Z7747 u64 64),(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),Z4928,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5793,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),Z6819,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5050,Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z6034,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2930 121),(R Z6997 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4272 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1392 91),(R Z5365 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2281 106),Z6302,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3093,(R (R Z7289 u64 64) u110 110),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7597,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u78 Z799 78),Z4624,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5678,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z6628 u64 64),Z2579,Z2579⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3726,(R Z7796 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4968 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1917 117),Z5823,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z6873 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4056,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),Z5233,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),(R Z6098 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2946,Z7059,Z2946,Z2946⟩⟩,⟨⟨Z651,Z4374,Z651,Z651⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨Z2350,Z6362,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7368,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3489,(R Z7659 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z897 86),Z4664,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u106 Z1752 106),Z5701,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z6686 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R Z329 u103 103),Z3756,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5000,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z1954,Z5846,Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6915,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4098,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1313,Z5277,Z1313,Z1313⟩,⟨Z2204,(R Z6166 u64 64),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7144 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4472 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1504 32),Z5525,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2410 47),Z6422,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7440 u110 110),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R Z7701 u110 110),(R u68 Z168 68)⟩,⟨(R u91 Z954 91),Z4704,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1816 u103 103),(R Z5733 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2681,Z6755,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z365 68),Z3806,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,Z5030,Z1160,Z1160⟩,⟨Z1996,Z5974,Z1996,Z1996⟩,⟨(R u120 Z2905 120),(R Z6945 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4226,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),Z5312,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2252,Z6234,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7209,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4510,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u32 Z1563 32),Z5556,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2454,Z6498,Z2454,Z2454⟩,⟨Z3319,Z7472,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38873 ok38873)
