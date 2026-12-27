import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 981886984891351084) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1144046261378203760) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915977) (lf 114359142055956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 123158993944622) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988943) (lf 15234940950) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 7010591498306157215776) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 14630821942) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 9372026952319524274228) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 12348522552) (lf 2039929) (lf 2039929))) (node (node (lf 4228128795) (lf 15034171527) (lf 4228128795) (lf 4228128795)) (node (lf 11584825526706189451290) (lf 1144034164602814522) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025113761) (lf 8191048001141289992206) (lf 123710025113761) (lf 123710025113761)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 8855401020266358947884) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 9372026979807314968678) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 6494001593950499291158) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 112161864081454) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9150611976940543574062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 184723389874192) (lf 1022408385884373028) (lf 184723389874192) (lf 184723389874192)) (node (lf 132507057660081) (lf 91270471270436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879251) (lf 139646432886789) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363446580124630417428) (lf 139651667968054) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571222) (lf 6124958620587021942796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121530463204868280) (lf 13153894460) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6375858199) (lf 139653010202750) (lf 6375858199) (lf 6375858199)) (node (lf 34638576148527) (lf 1117010369023246422) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206660) (lf 101164599672846) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 9371972904725949218860) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 104463671476246) (lf 1859755) (lf 1859755))) (node (node (lf 11745222795) (lf 1144009971790233646) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 1144013269854765108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 16845684774) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 8191147093527231856678) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1080966174076698682) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796951) (lf 131956428636214) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043081) (lf 8191093036038052151308) (lf 136903762043081) (lf 136903762043081)) (node (lf 1148555360443547838) (lf 118760409858116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 12819308705) (lf 1144040762880540774) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 79791760605869320014184452) (lf 8925921287) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 119858444812334) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1022439171136667668) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 101165404979226) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 1008923976355463220) (lf 11879702701) (lf 11879702701)) (node (lf 5570600981) (lf 124807320944700) (lf 5570600981) (lf 5570600981)) (node (lf 8523817079) (lf 127554489745446) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373275) (lf 126457528508518) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750265880) (lf 1026932877709574202) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 122055186694156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 127558247841886) (lf 3326221) (lf 3326221))) (node (node (lf 125905692565667) (lf 981883686356418604) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 9150666042126304673878) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 8191147083631627206676) (lf 57731273498697) (lf 57731273498697)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 9150422824656682041388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1117018066946818148) (lf 14430052551) (lf 14430052551)) (node (lf 132506789388457) (lf 5903651740395191353366) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 1080958477495304236) (lf 5033271307) (lf 5033271307)) (node (lf 1062946280693907620) (lf 8855401021365870575662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966939791) (lf 1022408385213284378) (lf 14966939791) (lf 14966939791)) (node (lf 1974385) (lf 10737909792) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 125353251864630) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 119859250151478) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 16846028880) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264353848) (lf 108863999754296) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6375612439) (lf 136354072682616) (lf 6375612439) (lf 6375612439)) (node (lf 105015911211163) (lf 1117015865373425722) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062240) (lf 720654009731645454) (lf 123709958062240) (lf 123709958062240)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1026940573351444524) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 1022401787203895308) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 8191147084731138834454) (lf 811051) (lf 811051))) (node (node (lf 1206988890464952324) (lf 119858445475886) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 105015240155307) (lf 9371981913024715604014) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948557) (lf 1044959919126413348) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 828752495416639524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657878806662) (lf 112162669371450) (lf 117657878806662) (lf 117657878806662)) (node (lf 99517816152213) (lf 1035945568885194806) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 892989) (lf 999917870841004092) (lf 892989) (lf 892989))) (node (node (lf 10551960982613844475918) (lf 1035953267681312868) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 69823216705583) (lf 126458468597862) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 8191210130727875624974) (lf 130307766132933) (lf 130307766132933)) (lf 3375413))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 9372026947921477763116) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022431474152505358) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 108861718052886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731791) (lf 837768495663366196) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 1008908583192444980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 712787) (lf 1022439173015715888) (lf 712787) (lf 712787)) (node (lf 2023603) (lf 7010591501604692099110) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 1144016568860000314) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 1080989262411497526) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 7231871351402665394188) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3416479) (lf 8560226107782356140102) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 1144050653720461432) (lf 11476983971) (lf 11476983971)) (node (lf 12752191664) (lf 123159933796438) (lf 12752191664) (lf 12752191664)) (node (lf 108203214782563297027211302) (lf 7231844334202947633172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 1384583) (lf 810742499852582956) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1116988373153005614) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 1022405086409916438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 8191210137324945391642) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1116991671687872519) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 123159933517876) (lf 11879702673) (lf 11879702673)) (node (lf 565269) (lf 811068) (lf 565269) (lf 565269)) (node (lf 8523800679) (lf 882802288551755824) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 139651668025470) (lf 10805797013) (lf 10805797013)) (node (lf 16711622837) (lf 1144026468021420090) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 7231790287708884205582) (lf 15101321435) (lf 15101321435)) (lf 3227925)) (node (node (lf 125906229469349) (lf 9150395803058917769260) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342723) (lf 126458871365734) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755017) (lf 101165002326036) (lf 66527500755017) (lf 66527500755017)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 123158993928236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15503777987) (lf 1144040764222718054) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803241) (lf 84672461881366) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 1144008872412823596) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693858444) (lf 1080983769014206510) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845455) (lf 1022425977399590938) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992432) (lf 107762877497376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 131948911968261) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 1116994970222805046) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 15235481688) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 127555697705016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812127759) (lf 125359359058020) (lf 1812127759) (lf 1812127759)) (node (lf 1126002723126591642) (lf 9371972912422530613306) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827491) (lf 87970459942926) (lf 827491) (lf 827491)) (lf 3260711))) (node (node (node (lf 106501) (lf 3506547) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 1144034163663290412) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 124803965485068) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 7010591492808599076886) (lf 2056429) (lf 2056429))) (node (node (lf 13758505101) (lf 1035923580733145134) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221927) (lf 837768490630168628) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079633) (lf 1022418281623388198) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 11006345252) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 119859250782266) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 15034171446) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 82472767504396) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 7969876249829001691198) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319065) (lf 1117018059967332359) (lf 1319065) (lf 1319065)) (node (lf 8523341879) (lf 125359359623268) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 108861181181966) (lf 128108474179749) (lf 128108474179749)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 918833291707449390) (lf 11611234467) (lf 11611234467)) (node (lf 1794251) (lf 1022399588717477908) (lf 1794251) (lf 1794251)) (node (lf 7584194605) (lf 127553416003606) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 112162266054663) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 9371783757939645825076) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 124806918275128) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 11140562982) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 14631403525) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 1117019159478976566) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 8191147079233580695564) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227913) (lf 122059079008326) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 981880387821486124) (lf 29140078370853) (lf 29140078370853)) (node (lf 12349472928) (lf 1144034166481862742) (lf 12349472928) (lf 12349472928)) (node (lf 9076870068535266394310) (lf 7231862348601457147924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244349))) (node (node (node (lf 1384581) (lf 112161729847340) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 981886985025568814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027648652) (lf 124804636573718) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927727) (lf 122056126218266) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 1144013270459334708) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1144034164200161332) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1022439173955239998) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 107763951239216) (lf 7986798647) (lf 7986798647))) (node (node (lf 87971266199692) (lf 123159664697430) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622809) (lf 8855401027962940342330) (lf 16711622809) (lf 16711622809)) (node (lf 17114603743) (lf 5903633721598635327502) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 8412526037914533249156) (lf 963864884029079596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 1035953273251348580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 999880487445430292) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 1144026467081895980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 87970996813846) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 95666571755566) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1080987067549089838) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 16845586458) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192074417) (lf 122056528871456) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838675991) (lf 136347495350277) (lf 5838675991) (lf 5838675991)) (node (lf 31339638464533) (lf 15034056758) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 15570108515) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933496) (lf 1044939574134423612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375563279) (lf 131956428824688) (lf 6375563279) (lf 6375563279)) (node (lf 4094124077) (lf 123159665279062) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 91268994875406) (lf 1859779) (lf 1859779)) (lf 3522861))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 1144037462198173740) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1044959917515800588) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 999881586957058070) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 1080959575597105159) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 123157382348852) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 1022431475763118118) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 114360215797796) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 136354072559670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495359512) (lf 7674566187574735667212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204310257855) (lf 118760007204926) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1843361) (lf 1080990363332509798) (lf 1843361) (lf 1843361)) (node (lf 17114325167) (lf 139653010784382) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 127552879132686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522871))) (node (node (node (lf 335889) (lf 3473791) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 8855247898978539700270) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 124804502355988) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177957) (lf 87971265249306) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 123157383012404) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1035940076561678388) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973368901) (lf 12348842040) (lf 5973368901) (lf 5973368901)) (node (lf 16712114405) (lf 108862791794726) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 15034056837) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 1144050653250650166) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868874) (lf 999876089398919180) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 122059750096976) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 9371729710346070769708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1117015867252473942) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7010510426915794632724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 1646737) (lf 119858310512647) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 9150422825756193669166) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988999) (lf 1022435872735952918) (lf 14966988999) (lf 14966988999)) (node (lf 1974511) (lf 6789194540624220913696) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 13691297846) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1117015864970772532) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 15235317828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 122057602613296) (lf 16712130775) (lf 16712130775))) (node (node (lf 10335977612) (lf 1080981567239487574) (lf 10335977612) (lf 10335977612)) (node (lf 33539064487963) (lf 1026940574290968634) (lf 33539064487963) (lf 33539064487963)) (node (lf 17114587351) (lf 8191029986742780477454) (lf 17114587351) (lf 17114587351)) (lf 3293463)) (node (node (lf 30239724216359) (lf 1080958476085542956) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649892996) (lf 1080990369036763238) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 7305793440084505690132) (lf 136904835916005) (lf 136904835916005)) (lf 3342681))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1008908582655574060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 1144050659424714872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 118757188632596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 1026915282100977708) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 1026932876904267822) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730767) (lf 16845553686) (lf 16040730767) (lf 16040730767)) (node (lf 2089199) (lf 101165807632416) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 14630838326) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9372062981116543303732) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 15235334214) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 8191210153817619808312) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612443) (lf 131956026155120) (lf 6375612443) (lf 6375612443)) (node (lf 11584834533905444192282) (lf 1026943872825851962) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622460577) (lf 84671925010446) (lf 123709622460577) (lf 123709622460577)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 9150548925446248644652) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 9372063008604333998182) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 747680005542428694) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 963865986695086126) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 9371972905825460846638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884049936) (lf 1022418281489170468) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132506789224625) (lf 6789194542823244169252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83573018345606) (lf 139646903238710) (lf 83573018345606) (lf 83573018345606)) (node (lf 11363464594523139899412) (lf 119861129429046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 6493893502061884063756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 999907975236206652) (lf 2089211) (lf 2089211))) (node (node (lf 6375858191) (lf 139653010145287) (lf 6375858191) (lf 6375858191)) (node (lf 4228341815) (lf 1144031966787518550) (lf 4228341815) (lf 4228341815)) (node (lf 13134568226422340206628) (lf 855761998687207438) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3244337))) (node (node (node (lf 122887) (lf 3219847) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 8855473077860397006892) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 1022407284896333838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056395) (lf 7969876227838769135638) (lf 2056395) (lf 2056395))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 918836590645035060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 124806381404208) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 8560081975002093977638) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1080966174210916410) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 136354475212854) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 90169349013516) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555359906676926) (lf 122058944790596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 12819243169) (lf 1117024662674407536) (lf 12819243169) (lf 12819243169)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903)) (lf 3309881))) (node (node (node (lf 1106053) (lf 13691314181) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 123156979695662) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 15234924564) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 855768595756974106) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1035926879402246196) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 8486466143189543338036) (lf 97318524526737) (lf 97318524526737)) (node (lf 729157) (lf 124807857881148) (lf 729157) (lf 729157)) (node (lf 8121147495) (lf 8191183127821809025072) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 131955086647408) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 1035940076964331578) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 125906229436579) (lf 1008905284120641580) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 9372026971011221946454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 96766955749396) (lf 66528037642343) (lf 66528037642343)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 9371783753541599313964) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503794375) (lf 1144039664711090276) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 693636810013884438) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812062219) (lf 1080958477629521964) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 123159933468718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845511) (lf 1022413882771505178) (lf 16040845511) (lf 16040845511)) (node (lf 62129856716849) (lf 8191210140623480274976) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836929063844724740) (lf 125353386082358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 123157785034806) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 114361557975096) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228128783) (lf 139652607549566) (lf 4228128783) (lf 4228128783)) (node (lf 1126004372998078634) (lf 1144037463137697850) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709957996704) (lf 7010483402019495477262) (lf 123709957996704) (lf 123709957996704)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1035947772606201900) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 13355938164704931299370) (lf 8560081966206000955414) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11610988683) (lf 123156980342830) (lf 11610988683) (lf 11610988683)) (node (lf 97318524510351) (lf 9150666020136072118318) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 15235055652) (lf 14027432081) (lf 14027432081)) (node (lf 1085498367919390896) (lf 101166076067876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 112162669387834) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 1080981565829988406) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 6124994649384040972300) (lf 5973401673) (lf 5973401673)) (node (lf 25502253116) (lf 14496235580) (lf 25502253116) (lf 25502253116))) (node (node (lf 10551960982613441822734) (lf 1080989263820882020) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341883) (lf 131956026736752) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 104463134605326) (lf 130307766132901) (lf 130307766132901)) (lf 3424565))) (node (node (node (lf 1171591) (lf 3441021) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 9372062976718496792620) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 1044959917650018318) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 837768490630152199) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 8412553066105004310580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 1044959919931719728) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 101166210285606) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1144016568994218042) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1117018059967332406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 91268860657676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1144050653854679160) (lf 12013854883) (lf 12013854883)) (node (lf 12752191648) (lf 1026940576170016854) (lf 12752191648) (lf 12752191648)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063)) (lf 3473723))) (node (node (node (lf 1646727) (lf 94566925910060) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1144009971319881774) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 1022407285433204758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 104463939911706) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 1116991672695062580) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 1035947773143072820) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257321074708) (lf 1859644) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8523800663) (lf 999895880608219184) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797005) (lf 139651668041854) (lf 10805797005) (lf 10805797005)) (node (lf 136901614280873) (lf 981902378993893434) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202833862875) (lf 7674512145478718750734) (lf 140202833862875) (lf 140202833862875)) (lf 3277077)) (node (node (lf 125906229502117) (lf 9371756731943835041836) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 131956429504624) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500754985) (lf 855765297222090772) (lf 66527500754985) (lf 66527500754985)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1026932876770050092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1117024664016584816) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 720658407778156566) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1117012566033236014) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 1022431474957811738) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510795824) (lf 108862389141536) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 131950321729590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286643) (lf 1144016568389681206) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631447) (lf 16846094424) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641107641) (lf 936853181466918972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228079639) (lf 126458870669414) (lf 4228079639) (lf 4228079639)) (node (lf 9224227823600260169882) (lf 9372026955618059157562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 6125057700878335901710) (lf 843875) (lf 843875)) (lf 3309863))) (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 1026943871886327852) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7969822184643240591382) (lf 1941707) (lf 1941707))) (node (node (lf 13758734477) (lf 1035923580867362862) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155279) (lf 112162266071092) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206673) (lf 124805710315558) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 8191210142822503530532) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 123157785034757) (lf 5972893719) (lf 5972893719)) (node (lf 828761849185206420) (lf 125358956118070) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 84671790792716) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563509310) (lf 107764890763326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15100813465) (lf 1117018060974129252) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 126458871251046) (lf 8523341871) (lf 8523341871)) (node (lf 130307497435301) (lf 114358739402766) (lf 130307497435301) (lf 130307497435301)) (lf 3408183))) (node (node (node (lf 598023) (lf 3383707) (lf 598023) (lf 598023)) (node (lf 12550774955) (lf 7896017207143898185774) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 1022407285298987028) (lf 1663115) (lf 1663115)) (node (lf 893029) (lf 720660606801412122) (lf 893029) (lf 893029))) (node (node (lf 5435957261) (lf 963869285229969460) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 963882482523619380) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 882806688678707256) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 7231979452087373643814) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 14631403653) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 1144040757645852726) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454455960) (lf 96766418878476) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260681) (lf 127556637229126) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1008901985585709100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 1026943874704900182) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 90169885884436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277117))) (node (node (node (lf 1646725) (lf 963864887317676076) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 1008908582789791790) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027415751) (lf 1022425977131155478) (lf 14027415751) (lf 14027415751)) (node (lf 8523735087) (lf 127553684439066) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 102263507337270) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1026943872423198772) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 12751495230) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 108863462883376) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266199692) (lf 123159664713814) (lf 87971266199692) (lf 87971266199692)) (node (lf 1116994424494424216) (lf 9150548933142830039098) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967070935) (lf 675618013457858574) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 8412526040113556504708) (lf 119858310594604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1080989269525135460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 9932603412) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 981902378054369324) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9372026978707803340900) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 6125057705276382412822) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1117015864568119342) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065127054) (lf 124805307662368) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507191877809) (lf 127554087092256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838659603) (lf 136348368306230) (lf 5838659603) (lf 5838659603)) (node (lf 33538661720085) (lf 125358016593974) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 15571116136) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521802424) (lf 12751192124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375858203) (lf 136354475319416) (lf 6375858203) (lf 6375858203)) (node (lf 4094074925) (lf 1026938376475672662) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747)) (lf 3408175))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 8486529189186280128556) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 15234859020) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 10066821142) (lf 1958091) (lf 1958091))) (node (node (lf 3154239499) (lf 1080959577141149742) (lf 3154239499) (lf 3154239499)) (node (lf 105015105904783) (lf 1035926877187260468) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353741) (lf 1022435873809694758) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 118758262374436) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 1026922978682372154) (lf 3825475609) (lf 3825475609)) (node (lf 1098977826827436180) (lf 139652607492150) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509769) (lf 87970325725196) (lf 123709622509769) (lf 123709622509769)) (node (lf 140203773386943) (lf 122058542137406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813465) (lf 1080990363466727526) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866543) (lf 1117018065604640868) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 6124994653782087483412) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178809))) (node (node (node (lf 598033) (lf 3506559) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 9371756733043346669614) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1022425976996937748) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 90170288537626) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1117004869854494772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973368853) (lf 15235219512) (lf 5973368853) (lf 5973368853)) (node (lf 16712114357) (lf 114360350015526) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698111123) (lf 15034056839) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 963882482926272570) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967331868826) (lf 9395732492) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 810742494550982700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 1144037465016746070) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7231871355800711905300) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 1384601) (lf 119858311258156) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 9371783754641110941742) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 1022439171270885398) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 7010555469509138186272) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 13690650631) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1144037462735044660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 16845930564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 127555160834096) (lf 17114783975) (lf 17114783975))) (node (node (lf 10738630796) (lf 1080981567373705302) (lf 10738630796) (lf 10738630796)) (node (lf 11584834534455804051498) (lf 1035947773545726010) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1144037465621479638) (lf 82472901722126) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490079)) (node (node (lf 56628003282983) (lf 1144008871808253996) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1117019166055792742) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 8560172037099036901396) (lf 128108608659657) (lf 128108608659657)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8412553061706957799468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1035953273654001764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 122055723565076) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 1035922481221517356) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 981902378188587054) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966939847) (lf 1022405086678351898) (lf 14966939847) (lf 14966939847)) (node (lf 17114718383) (lf 855771894291857440) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 15033475126) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 112162668757046) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 16845946950) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264484952) (lf 104465953177656) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214780943) (lf 131956026171504) (lf 2214780943) (lf 2214780943)) (node (lf 105015911276715) (lf 1035951072080609338) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709958062288) (lf 6125039686479826386958) (lf 123709958062288) (lf 123709958062288)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 9371909854331165917228) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 7305658333195195957270) (lf 909411) (lf 909411))) (node (node (lf 1206973497100812292) (lf 963865986829303854) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 8855473078959908634670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 124805576097828) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587536) (lf 8191147092427720228900) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963853893275631750) (lf 139646432886791) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740197) (lf 123159664312374) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 7010402336126691033100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 13288128572) (lf 2056411) (lf 2056411))) (node (node (lf 10551960982613844508694) (lf 139653010219134) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 69823216705591) (lf 15034171596) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134568224772871192612) (lf 999877188910546958) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3260721))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 9150620983040286703660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 8191237156723686408214) (lf 2056363) (lf 2056363))) (node (node (lf 1187857) (lf 98964972421172) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 7896044232040197341236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 1022431476434206768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 96768163708966) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1116994971095728186) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 139653010145334) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 747674507984289804) (lf 136904298930377) (lf 136904298930377)) (node (lf 9408965512754617893054) (lf 127556503011396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 1144046260438679664) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 84672327663636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))) (node (node (node (lf 1187975) (lf 783720902088310828) (lf 1187975) (lf 1187975)) (node (lf 33538124898341) (lf 1035923578652377134) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886822541) (lf 16845537300) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 999883785980313626) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879456909) (lf 1080962875541815348) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 8855401024664405458996) (lf 132503030849709) (lf 132503030849709)) (node (lf 729109) (lf 124808529051708) (lf 729109) (lf 729109)) (node (lf 8121147479) (lf 8560118009296671146032) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868939) (lf 136353133142136) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 1080976073238118458) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 5903624714399380570126) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 99517413531813) (lf 8412526040109193527340) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9372062999808240975958) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 7231952420594004721684) (lf 62129454243913) (lf 62129454243913)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 963882481986748460) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 1080990369439416422) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 7010456384819777716246) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 1116987274514333740) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907596) (lf 1026940573485662254) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966907023) (lf 124804905009178) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 104464342564896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 126452763508790) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 1026922976333217846) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1044959922616074328) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 118759604551736) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612431) (lf 139652607565950) (lf 6375612431) (lf 6375612431)) (node (lf 1126004372998078618) (lf 8855464078357723643962) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976446263456) (lf 7674566188674247294990) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1080983768879988780) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 96767089967126) (lf 1958125) (lf 1958125))) (node (node (lf 13758472331) (lf 123156980359214) (lf 13758472331) (lf 13758472331)) (node (lf 105015240155303) (lf 9372026949020989390894) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206729) (lf 16845668388) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367650955440) (lf 855774093315112996) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 963872583764852794) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 1117010363385823286) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 6789077436038792790028) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 14898937916) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1080989263955099748) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 136354073247864) (lf 4228309039) (lf 4228309039)) (node (lf 134705812644037) (lf 7969876223440722624526) (lf 134705812644037) (lf 134705812644037)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 810743594062610478) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 15234875406) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 118757322850326) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957263) (lf 112162266054661) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 8855274923874838855732) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 15235153968) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 855775192826740774) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 117661435469910) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 1144039658134208566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570648) (lf 6789194529629104635916) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178761) (lf 8560262136579375169606) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 6641611587432091074604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12752126112) (lf 1080983771698561110) (lf 12752126112) (lf 12752126112)) (node (lf 128108608413863) (lf 7969714097152671875092) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 1187973) (lf 94567060127788) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 918836590242381870) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697804) (lf 1022408384944848918) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 114359544709146) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 1144013269854748677) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 1080983769416859700) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 2056252) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 11811651632) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 119861129814102) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 1008923976758116410) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321431) (lf 81373390077966) (lf 15101321431) (lf 15101321431)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 837764092583657516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 136354476015736) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 882786895388966932) (lf 66528037642341) (lf 66528037642341)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 1080976072298594348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503909063) (lf 1144046261780856944) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 7010483406417541988374) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403045515) (lf 810743599498428462) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 1144034163797508142) (lf 26941189349415) (lf 26941189349415)) (node (lf 999913480043151502) (lf 1022439171539320858) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312604388730732592) (lf 114359947362336) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 131948911968263) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 117661435084854) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 1044959923018727518) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 972881979022753852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375563287) (lf 126458870685798) (lf 6375563287) (lf 6375563287)) (node (lf 33539064504365) (lf 9372062984415078187066) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 90169483231246) (lf 1876195) (lf 1876195)) (lf 3375405))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 1080987067414872108) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1022431474018287628) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 101165136543766) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 1080959575597105157) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 963869282075590708) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948497) (lf 1022421580158320678) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 104464611000356) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 123157785649210) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296319140) (lf 126458467762230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901705) (lf 6493974566855176880140) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884026638398) (lf 108864402407486) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1319057) (lf 1144039658604183652) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 131956429389936) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 118756785979406) (lf 134705543946405) (lf 134705543946405)) (lf 3424567))) (node (node (node (lf 335877) (lf 3408255) (lf 335877) (lf 335877)) (node (lf 11611234443) (lf 981883686490636334) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1022408384810631188) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7010483408616565243930) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 119858848112692) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688721) (lf 119860459110452) (lf 62125695688721) (lf 62125695688721)) (node (lf 981902380672499858) (lf 1022431476971077688) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 8191210143922015158310) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 14631403527) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 1117024657037197366) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 101164465455116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8560262142076933308496) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 8412499018511429255212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1035951073959657558) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 6789149498030877360148) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935))) (node (node (node (lf 1253521) (lf 119858310512645) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 8412553062806469427246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989003) (lf 1022431474689376278) (lf 14966989003) (lf 14966989003)) (node (lf 16175194343) (lf 90170691190816) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 102263641554998) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1035951071677956148) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 15235268670) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 114361021104176) (lf 17114800375) (lf 17114800375))) (node (node (lf 10738679956) (lf 1026938369496236039) (lf 10738679956) (lf 10738679956)) (node (lf 1531963) (lf 9371909862027747311674) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 7010438366023221690382) (lf 140202699612375) (lf 140202699612375)) (lf 3227927)) (node (node (lf 8412526040113757855876) (lf 123156845477932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026930679425286276) (lf 1117018066544164964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487591464) (lf 7969849205141493235732) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1008923975818592300) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9372063007504822370404) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 738672806287671318) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624369291) (lf 837765197262700590) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 1144037462332391470) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 15235022880) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057856721) (lf 747687702123823140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 136347495350279) (lf 5838921751) (lf 5838921751)) (node (lf 11363464596172608782372) (lf 131955086458934) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798002144061571270) (lf 16846225512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 972885277557686332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228046863) (lf 136354475335800) (lf 4228046863) (lf 4228046863)) (node (lf 1423171021246464044) (lf 1035945575730430038) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1876069) (lf 96766553096206) (lf 1876069) (lf 1876069)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 8855464070661142249516) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 7969849206241004863510) (lf 1958059) (lf 1958059))) (node (node (lf 9961448974183116652550) (lf 1116988374025961518) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 1080962874132054068) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556881) (lf 1044959919260631078) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 122056797306916) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 1035930177802911802) (lf 5972959257) (lf 5972959257)) (node (lf 1098979476296204436) (lf 125359358771254) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930391) (lf 6125057699778824273932) (lf 136904298930391) (lf 136904298930391)) (node (lf 1148555360443678942) (lf 127556100358206) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 1117019160351539302) (lf 15100813457) (lf 15100813457)) (node (lf 139650796044462) (lf 1080990368097239142) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 7231799298206673846292) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577))) (node (node (node (lf 598041) (lf 3539327) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 837765192095285294) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1022431474555158548) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 91269800181786) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715087) (lf 1026919677798285319) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 1144026467618766900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 680005) (lf 16845832248) (lf 680005) (lf 680005)) (node (lf 16443547829) (lf 118758396592166) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 125358016864356) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 119860459159610) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331803290) (lf 104463000387596) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260685) (lf 122060286967896) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 6862999537914772619308) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 91269397528596) (lf 62129454243941) (lf 62129454243941)) (lf 3342661))) (node (node (node (lf 1646745) (lf 123156846125100) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 963882482120966190) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 1044959918186889238) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 7674638256163890004000) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 13691314230) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9371972909123995729972) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1022435875957178438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 855785088431390776) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813719) (lf 1144031962157006934) (lf 2214813719) (lf 2214813719)) (node (lf 11584834534455804051482) (lf 1080983769819512890) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179345) (lf 5903651735997144842254) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 30239724199971) (lf 918836590108164140) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1144040763820064870) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 107762072190996) (lf 136905372803303) (lf 136905372803303)) (lf 3514795))))) (node (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 8855274919476792344620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512067) (lf 1080989269927788644) (lf 13490512067) (lf 13490512067)) (node (lf 132506789388489) (lf 127553281785876) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812045835) (lf 1035922481355735084) (lf 1812045835) (lf 1812045835)) (node (lf 792728653582860428) (lf 1008923975952810030) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624729743) (lf 1022407285701640218) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 999887084515196960) (lf 1958063) (lf 1958063))) (node (node (lf 12013756563) (lf 15033491510) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 963872580610506806) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 15235416144) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264484920) (lf 7969876246530466807864) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 4228128791) (lf 136354072666232) (lf 4228128791) (lf 4228128791)) (node (lf 105015911276699) (lf 1080987068354396218) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976446263456) (lf 6493974567954688507918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 123159933452332) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 91269531746326) (lf 909355) (lf 909355))) (node (node (lf 1206988890263601156) (lf 119858445459502) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524510375) (lf 9150620984139798331438) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206733) (lf 1022431475628900388) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587504) (lf 96768029491236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117657945956486) (lf 139647037456438) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716973740181) (lf 1026938369496236086) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 78074720927756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 13959299132) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613844508686) (lf 1035953267547095140) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228341807) (lf 125358956970084) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 9529950222) (lf 134706081112293) (lf 134706081112293)) (lf 3309873))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 9371981911925203976236) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 124804099702798) (lf 1679563) (lf 1679563)) (node (lf 1663147) (lf 107762206408726) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 98965106638900) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 981886985428222004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 972874283179769904) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 828753594928267302) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1116994971229945914) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 1035953265466703926) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 7010510422517748121612) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162371) (lf 7969930297422576746566) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 1144046255808168048) (lf 12013838499) (lf 12013838499)) (node (lf 104465954111648) (lf 1144050658485190776) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 6125039689778361270292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 1253511) (lf 783720902222528556) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1080959575597170734) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697860) (lf 1022401787874983958) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 10335256602) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1116991672560844852) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 9371909858729212428340) (lf 11879702697) (lf 11879702697)) (node (lf 5973254165) (lf 127558583386172) (lf 5973254165) (lf 5973254165)) (node (lf 8121147447) (lf 101166881374256) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 136353133158520) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 1117004870257147962) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 6124985643284297842702) (lf 123710025195735) (lf 123710025195735)) (lf 3195157)) (node (node (lf 125905692598437) (lf 8855247897879028072492) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 125359359737956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 7969822183543728963604) (lf 62129454243881) (lf 62129454243881)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 119860459044908) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430036163) (lf 1117019166458445926) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803273) (lf 8191048005539336503318) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 1144008872278605868) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 1035947772740419630) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040648847) (lf 1022421579353014298) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992464) (lf 7969876233336327274528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 126452897726518) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 1080966172666970166) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 14496325720) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 122058139484216) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375858209) (lf 125359359041636) (lf 6375858209) (lf 6375858209)) (node (lf 1126004372998013082) (lf 9150611983537613340730) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709555343520) (lf 8191075022739054264334) (lf 123709555343520) (lf 123709555343520)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 1117012565899018284) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 828744798835245078) (lf 1941731) (lf 1941731))) (node (node (lf 11611021453) (lf 1026916381478387758) (lf 11611021453) (lf 11611021453)) (node (lf 97318524477583) (lf 9372062977818008420398) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 1022413883576811558) (lf 16174948553) (lf 16174948553)) (node (lf 1085497268139327664) (lf 999889283538452516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797335) (lf 119859250765882) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 1144031961552699446) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401625) (lf 7010438364923710062604) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884563640414) (lf 15570108476) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 158331889188880) (lf 1117018060839911524) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672815) (lf 139652608131198) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 107761669537806) (lf 134705812644005) (lf 134705812644005)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 6862999539014284247086) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 16845488142) (lf 1663171) (lf 1663171)) (node (lf 925805) (lf 122055857782806) (lf 925805) (lf 925805))) (node (node (lf 2214731789) (lf 112162266718260) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365777) (lf 9150422829054728552500) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 882796790993616934) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 117661435486294) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 1080990361923141686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 7674638245168773726220) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 104465954111648) (lf 1117012568717590614) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 87970862596116) (lf 135805189808295) (lf 135805189808295)) (lf 3195197))) (node (node (node (lf 1253509) (lf 837764097616855084) (lf 1253509) (lf 1253509)) (node (lf 59927477723173) (lf 7896044228741662457902) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062962225558880396) (lf 1022413882503069718) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 118757591285786) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 1117012566435889204) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721031) (lf 1022431477373730878) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 104465416306736) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805747853) (lf 119861129830486) (lf 10805747853) (lf 10805747853)) (node (lf 16711622825) (lf 8412679170193105797178) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 5682272792713718054926) (lf 140202833862871) (lf 140202833862871)) (lf 3326229)) (node (node (lf 8412490009117514285188) (lf 112161729200172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 139653010899070) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 972858889278554132) (lf 66527500738633) (lf 66527500738633)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 1117004869317623852) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 1144050659827368056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 8191075027137100775446) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 95666437537838) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 1026943872020545582) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 1044959918455324698) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192074449) (lf 118757993938976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 131950455947318) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286613) (lf 14631403574) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 16846143582) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933528) (lf 999903577189630012) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228079631) (lf 131956428808304) (lf 4228079631) (lf 4228079631)) (node (lf 4094124085) (lf 119861130395734) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 7305658328797149446158) (lf 1892579) (lf 1892579)) (lf 3457325))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1117015864433901612) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1022439170599796748) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 855766396733718550) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 1080959577006932014) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 119858847465524) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1022425978204897318) (lf 123709085556937) (lf 123709085556937)) (node (lf 1666396739890462770) (lf 7969876235535350530084) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825410069) (lf 123157785665594) (lf 3825410069) (lf 3825410069)) (node (lf 1098979476296319124) (lf 131956025983030) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901657) (lf 7010483400919983849484) (lf 8120901657) (lf 8120901657)) (node (lf 14093884494345342271550) (lf 114361960628286) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15100813457) (lf 1144039658738401380) (lf 15100813457) (lf 15100813457)) (node (lf 17114325179) (lf 136354475901048) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 122055320911886) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473719))) (node (node (node (lf 204817) (lf 3441023) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 1008905284254859310) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1022418280415428628) (lf 14698504331) (lf 14698504331)) (node (lf 892973) (lf 8191075029336124031002) (lf 892973) (lf 892973))) (node (node (lf 5436088337) (lf 123157382996020) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 123158993993780) (lf 62125695672361) (lf 62125695672361)) (node (lf 729171) (lf 1044959920468590648) (lf 729171) (lf 729171)) (node (lf 9224480056518695862450) (lf 104464745218086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 14631403655) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1144046255204073526) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245001371) (lf 855760899175579660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 118761215164496) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 9150368781461153497132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1080987070233444438) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 747678906030800916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3547567))) (node (node (node (lf 1384593) (lf 119858311241772) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 8855274920576303972398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415695) (lf 972859989528608790) (lf 14027415695) (lf 14027415695)) (node (lf 17114734831) (lf 91270202834976) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 13690650629) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 1080987067951743028) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 16845881406) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 118759067680816) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679948) (lf 1035945570965700694) (lf 10738679948) (lf 10738679948)) (node (lf 34638710399003) (lf 123159933567034) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587355) (lf 7305586271203111387150) (lf 17114587355) (lf 17114587355)) (lf 3277079)) (node (node (lf 1368103) (lf 1026915279751790636) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1144039664308437092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 104463537258516) (lf 132506789404901) (lf 132506789404901)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 8412679162496524402732) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9150666050922397696102) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 90170020102166) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 112161864065070) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 8855464071760653877294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 16845635616) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 7010510435711887654948) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 136348502523958) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363464596172608782356) (lf 136353133035574) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191327264458147414166) (lf 5903597691702104670220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531562716496056) (lf 999906875724562492) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375530511) (lf 139653010145285) (lf 6375530511) (lf 6375530511)) (node (lf 1564735) (lf 1080981572004216918) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7010591488410552565774) (lf 57731139018789) (lf 57731139018789)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 9150611975841031946284) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1022401787338113038) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 8191210135125922136086) (lf 1859787) (lf 1859787))) (node (node (lf 11745239183) (lf 1116988374160179246) (lf 11745239183) (lf 11745239183)) (node (lf 131404458745999) (lf 1116991671687888948) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579089) (lf 15235072038) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 127554355527716) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1035930177937129530) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796967) (lf 126458870415414) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 6789140486433576091660) (lf 123709622509721) (lf 123709622509721)) (node (lf 1148555360443678910) (lf 114362363281476) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1335331) (lf 1117019160485757030) (lf 1335331) (lf 1335331)) (node (lf 12819308721) (lf 1117019165116268646) (lf 12819308721) (lf 12819308721)) (node (lf 9003074083391570215076) (lf 7674521155976508391444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961))) (node (node (node (lf 598057) (lf 9060139013) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 963865983540707374) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1022435872601735188) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 96767358402586) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 1026919680147488820) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 981902378591240244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 679957) (lf 104460248924220) (lf 679957) (lf 679957)) (node (lf 136355885383860) (lf 122056931524646) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14698111115) (lf 125358016880740) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 123158994042938) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020317460381850) (lf 114358605185036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 127557845188696) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499043) (lf 7896017206044386557996) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 8855473100950141190230) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 792714902304587796) (lf 66527500755045) (lf 66527500755045)) (lf 3162439))) (node (node (node (lf 1646761) (lf 123156846141484) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 119860459061294) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845521) (lf 10067140630) (lf 16040845521) (lf 16040845521)) (node (lf 1958119) (lf 96767761055776) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 117656670355510) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 9371981916323250487348) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1022439174492110918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 1044936275599523896) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813711) (lf 15034171525) (lf 2214813711) (lf 2214813711)) (node (lf 11584834534455803985946) (lf 1117012566838542394) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025179297) (lf 7010456380421731205134) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 56628003266595) (lf 7896044227642150830124) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630687883331) (lf 1117024663613931632) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404873) (lf 108861583835156) (lf 132506789404873) (lf 132506789404873)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p35148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc68e8cad0b3e33ea855c399072e21a27edc0ed0d761b0c38c823f21661c8c36586390e4e02047ed801d00a2174c1b482f3077e42ac85a893f1386238c487888703a60e5c1d28eaca16b347466085c31a09237e85886cb0d8618e435d90b511be181435386a50b6e1c642dc823f01da00fc040801d215708fc1b482f303d9237e85886392156237c11f86110d4d42c636186390d76183c352893b887a1c5a46fd0ab12761c9c67682f911bd24ee85590b50c8a18e439386ab19da237c073828d06d224ec8588aca92770e5c85b48df86d2237c7d88939072e236a46fc93b072e237a85cc0eb010142ae85a86c30d761c64308860f19da42ac1cb90b8a15718e4393893b127242ac85d8080a1731b3c32286bb216e42e419b50bb8d5603ac1e850b9873200ec85c8883010242740da83d0a173191417983d102de0a3285bc8df11b60e64040909d13ca02bc14650b58d9e1b0c39386bb2166181467683710e3633740a8814d066e319418b8acb07a20e6417989e4a1671b0c35d871702a61c62858c39b140942be25a86aaa15b263c4c88080a15724ec49c909ca14f429c3a850a98fea429e41a87e48f1320d43c450a5936a26dc04050a381c20202850c1530101427e29e8520a13b0be417b8080a137092c1cc837ea13319ec16350978e4a1a0c22887450d8e156284ad0750abe192426984d104aa424e128802ca1230c34185902ca06f1c8c3429036a11f1c8c37d867d0e7d42361d28ff6a0e31bcc8384abf957e23ac5675063a0c61cfa845c83d0fe142260a9823f210f03b404047cd8fae1f3255fcabf13d2198c56d5085904e203255fc64b07321d2c1cc87c5157d40361d2900c957f092c55f908386060e8c1bd508190a21f14398907f8d660dea83ecfa3108941ee0b09056a0f305847bb50778dd219bc39750758c7e1b442af507388a21922838c11d069d4066343864891d74064475506f8952125a475c8eb15dd41b62238466a0d710ec04048eb91d6239c818c7271eca0e447b3830b061a40c22e5c5cb00c13d96393864704ba097c7b250698f021efe41a87bea0cf193c34947c38ff61f0a832c5cd0c31418e364838aa0c319ac397505f8cf61aaa82ec6770e79411e32e8451208d416e37e873ca05f1c9c36a830b061a40bc2b050598e4e156c36a83929f371c9c7cd47498e92211a3a5c74b108a1caa82bc72704b20ed41c7505584b21922829c4a70b0d411682287f0a09f198c827505184a6413e059828c82cb1c9c12f81650721413633c86a4a09719dc3a14ff78dda1cca2a6c0611fee0d8a2a4c101025114962a4807d0a99147e29286c70a3d412633986ed075e1cc2823c6790c91411641e8856a087114c227802ca00f11448035041a03640fe374866f0e6140f62c985c8a077165c33f84150dfe176281cc447204540de1dd873ea06b08dc11885b8a03f18fc03f82370462407a819c5970b36084a818c457205f1154016502d889a1124016502ba02a215a814c5990b3600b2813c84710922082812cf6b103d408e3318fe0a04319ac398501f8c66111c22783f10b7540762ca86611fc1406e8028850a033058457750178f3a405641e880aa0270924168829ea02318f431c838a902f205c3154fff8e6e3ffc14f500f81660a3a806c30306f5402e12683030705402626484f8a00f132c2ac500590a62112801c7371ffe0a8a800c8270f3d3ffe3cf882710b13ff6108868104293fee07c81129ff30d840308ff78f82172e40e87528563013c2e582b104250cf601e8231038607c2199c3330d820cf207fc04f04660ab410840fd81fe03f436b405580b2015404380a29feb0c141c54ff38d921b5428e4ff18a02142436b4fef8212155426a4fed8076052c0404fcf8b9a10d47e74feb838607ba7f4c3990f8d3f9e119823105113f9632f865b0c2d3f8e0e482609fc31c9c12986489fbf19fc7eec4470c913f3e0278fce9fb7013c11a80809fb308ac1ae4001800e000411381d49faf155c3244fd5849e198c7e9c44b0c913f4642187a09f9f085401584169f9b014421a80809f973a6c3468e949f930efc73f4fc782d20cea7e2c16f06753f0e1e083c51ddd1e1e42187869f77013c7dd4fbf84623efa7e0c3c11dad3efe02781c304293ef61568fb89f77085400a80809f73013c11982168fbf21043ef4fb78e461bd47d94fb5896e02027d9c68507721cfa7d8c36f06e202027d7c6ed07621cda7d6c43f01013eae31086230d6e0dec7d4c82d107a1f227c3c7250ad23e1a7d3c0750a953e96343849c9f47214c3e24fa186061bb41c18f9f9f061cc27b1cf630ac13dde3938f769f3b0c1419d4f9b88a215727ccc5950b6d3e5e392844b0abd3e563928f749f270da419b4f9188721c5a0d2c11d03493e3e311837a9f1b0fb40164f8b836207940404f898e4a132c2b98f8788a215627bfc725099615cc22885609ef7195c1cd872a8f8f3dfc3a588451ef61f1c3a488551f0b1cd430f872a9f0721547c0c8490f8d3dfe3e2885106fa1acc3994f7d86020dea7bdc37f0c461caa7bcc72707153dde129838e9eeb114426585609ee719cc12487310c56215440bc849102d3dc618183809edf0c2c10a4f6d87ae10bc36c83f49ed7214c4284f698dda0ec43994f678abe1b541c84f658abe3d8e26884d300591856126824b13ad184e309807f0c29) (ReplayFast.packedGroup 6 0x1fd4017870111e624244308897049a0c047be859103a61f1442987ff0f2a1ea42d185a504e20c74191822d084e0b3c09b8ff8900b092c1bd87c510a6376a3dac039007a1ebc87288688f5f0e7c3a5c7ad007200f4872803f0fea219443788811efa194c3a547ada1ea018c0388015042243c401e8039221200fc3fa87b5220e22c43d687af0736224c47788e1075e080474f826d1a8d1ebe01d803d10ca223c4348885075e080474f831b1bb11eb60318071002a084401c803d007e264c63586ed0f5a224c46d88e10ce609241d7859104023b4c74f8d470b3e09a42e39017053d1eb60318071002a08443d688af12ee269a3d6c65703a60bfc376806300e20054108803d102a1eb418e83431d411eb62c887ad0f5e209c3eb88051066169426e86b698d700f446088ef136a442c4e0499390ca223c4428977875e080476648b1807a00e48848909118a225c435865303a609241cd88b104e2225c0318071002a084401e8815052e3a82458c7990fae213c7bd4815807a3ad23dac06300e20054037821121e200f401c9109007e1fd4036801300220e7c1db80c30246443440a86ed0f6a22c41cd889311c219cc124820112ee386c6c98d3d033e09ac7ff4977849219cc133826d1ffe34ac0cf8d20916300440368063018600ec01e886510d222141008ea1062a0c6c6ea8d671b760f040c28dc68f6b00fc3fa8071002a018c01e80392212084487883b7221a0e7c45888af11b622044d3824905fe08047bd86730dda21344258845104e20f4429879f0f6a21441528f75069d22c601f87f500e20054031806f007a00e4884821121e20edc88686ed0026048c1cf865318d622c444988e10ce6080474e8977104e213439549778492164401c803f0f3e203414f85c704d2167c6a448b18dda0e7c01e82ff03a63a7488788b10ce6264c37c8e1d12ed264e3298591213e444c429882910a21adc39b84c70ac615944c9509f8b221afc6ed88531052214435b87370992158c4c9c977213e264a887c2ff0dda0e7c01e866f0402443c37c88a31c3b047470e510f8ca61644888911310a620a442886b70e6e131c2b18565221d444e2c887ff0f52168c18e85db06a21c62888c5910d7e376c429882910a21adc39b84c90ac6443e451909f1155376e32985910ffe1ea42d284e9064531ae32986ed073e43c401e886510d2221433982011d3a1cac17f8591109a212c413883d101a1ed42e485c706960fec2ed859f0632376a621c6530e55205601e803922120edc886801300de018c091801100da030c48488c5112e21ac48686530ce60e6c12481d30dd219e41cf803d220620544298c6b188621447bac19f0e6d20562c8839f2206214c40a88510c561cdc22285630aca192447f890107123dd2886c06300e20054108803d118223bc4da8923111e27041cd910b83a6080474e50f18b2e43c2884c2f304a60a2a883c6f51bf5441608e883d0f6a0d32881c5910ffe1e542d182712203176c16686a6a06f1bd481b4ea99d5238741a38e9ca1ff1eb487ec8270f2d43ee7588df306323c0287cc039007e12ec23850f7807600f462c8ca50632334287ac03b007a1b6c7ce50f38cf212c424d4f7d849a3df2878c5fd0dee3412877c2cd053d43b633c84b10d5542062fe86750d4d40163959005210143ae01d803902f51d2e3a587c4a1d3140c36b430f861e1b5a873c24d07420dea872c2f30521438e01d803d21a5438601d803d1f39437e18e8805104e1eb286ec039007a0b94127828aa1b7080475050d386d20cca860c5c721820dea867c63d0d5542fe80087ca9f533ea435b50b183a63292853c06121a602a26fdc6770e7d376e01d803f1bb637e42e18dfa9fb7214c3e2837a9a0b19d42e94cfb8df214f438b48a58cf60bac35347f58b2a1b6430285b68d871b0c45284a90fe9237e4138804914b1b0c01c803f0c8611ac3fac72512a51b3e33785c48d9720d43a880608947128c85380608d871aec36190b11fb6184431c88a50d56237c85f90cf0bfa167436786cb0c8a1a243808d09193e035c3fa871505f202042a18147029a31940198cfb1a0a107419b82f305d607d486d8fb9039933ee632803301ae105c01583d719f6108c17590db9906011466e813b042633041a382211ff11fd668486bb0d86433c64f80d70e021c6c6898429027a128c3f288350fea14e427690db082e0f5c2718cfaa1b7190c31c8d0509e6320c0a2808101be125a86cc1450101433e85b8fd10e351dc64208770a16b151c0404fd1829e42d2415c84910561ada49fcc83068e3302452c8df1fb642c425a88a491c724fc1cb88e2914b1b0c35d90cf0e361a8c7d88d13199e1b3436186450c720134025804f00a2320c6278cc1058a3414291829909e622923b3c8430ecd1d663ac8fd105bd435e1cb8a02a1ab27ac1cb8a0aa1a742f43a750d18f0206ba867c4b50e2a1a8c308859d09520fe467d90cf010205342748c64a19f18e40258645009e0b140268cdd199e320c6278cc1068e0a6444c50cd828e048a865c417093943262618080a18f20f43da482d907a20b435b50c5906a1fd23b1c8410ec5430e374866f0932125c2b183fb0e6e40ac2e250c1a10a1f2a85fc6430c7242ca85ec8430eb142ee0668ff8a16f054485ac0e9010142ce0258051092d3f6e46f90b10c721a9c3528fdb007a)) (q (ReplayFast.packedGroup 6 0x49c10b85b7183e2d5455590af17c116de345822d018a049c10b85b7122224545a78b2b14ce17a43a98e271db604642514753969e17a4595822d018a170c14c82970bce1c0c52c87510276046470c4751922a244403087510ea620d440e87a30f8227c252cc0dd1b6a15442bf83dc93e30b7c1ae83cf1ef60e6c42288530f8a21447be903f161e0edc5ab45e79c6a368478480dd1d0612340c48f0e8b6f1a2c09382170c3624744f88aa50bce177c2e18e3519022a7c7248355082e29641eb86dd0b6d27c6100829917be04748858d7a923b3b2c38190411db91a2e10b861b0d16299c8868ee092331074251468b842e186c87a45e7823a2a222f2c2170d16342403a812b13e229a45a88919123a2a9c77d85e50bce085c7628ef50b863bcc20b80250052030c0948d9d019a3462553d0cb05aa0b4c14c8aa70d1a17947fc8f0a954f3d6c7888db91ff2030c20e8025082e3d4a4f8c07513e215240a181290052008420b80c3154e39fc72f8e2b82fe3672553d0cb1f963b943468f4b1b66170c14c8aa69a131a2c10b8127010203144f88a6916a2246448e8d091df617942f38d199dce34647164d09824e27c448e891916a2031486582d30532342434685e51e16392c68cc1311ff134260938b2d0a9e3dd24f8c9f1220238aa4f8d0cb22023c441a38e508d17085c84f80750d163dc40a881471cfe38b40c2817d1b3a430472f468b80ea3d5c86589f10d1615240a190b5025127c62f1868d14ca342468382991b66211e061809701321922345c21f008e04ac03a864f1a323d6c7888e510d1603644f8852902a2053474d8e0701e6211c532829902fa36e48608e72908f00cc3718705107e20e44138849101a211c2e2872b083a0c5c030810b0ece1d3a4f8c075221e0b4414c8db91eea030c4f88097011a0a32887ce5114be3dd40c28a6303763f2a84fc2170102427c881c54f1ee1427e7ab90cb213e178c3468a650532442c6d9509f824e440c532909f1651440e881910d853236e4885c0dd07a1440e3718f5b0d16049c7288d1914be440c29485510e0a20fc41b882710a6203442885c509ee3d84830857114d5440e52f8e511eea06147e581bd14c53d5e87a9101024e051c7b8868d1e161c0c7ab5101a2023b1477383471c594406865868d1e160d1c72550f59dc23c441a38e510a92049c0a1812900ea42d685a8e9aa1b7397473b817f1b31432e770868d1db5430604a80c2a16b00840618ee59b7205fc7394ec38402178c7704e2b9d863b941a38e2aa15f080408e8e26a13f0a647ba90418aa23e460de83d09eeb39447af8db909e213cc7b0848d1ea5388608e82011c413dc677d8ef70e063b9a1eec49b09320f7420b4ed3882e16641ef86d69d3f190412f825d0dae387626684cf0059386e0bd8175011e02d26ecc66f0b8d375612780e101ce0b147df828a9b8f1af436287169b77012c02782c49b271b6430287169acf19540e982709a93014428f4d478ce20c8e374873685eb0bd41914d3d9b560a6476b4d2b8db23e442db4d218df2148435f871a98d7009422990ca8e43094c0b5828c8e3f1c7c35c87208e231c443878154932721a42c74977899e2052458c43308720f8a434c545216920562a18522900b19e422384988f5f150c28f47a980d200740f8438b8cf212a435543238cf242ba031c6c300e200f4031803b064622942fe838b0f5e434c3d447af807600f486986c300e2018c19188a50bfa0e2c7db803f0fea201432b87af127224244d389b504960e9443447af80da01c403788a50bfa01cc7dd806305d619ec355838b1f6e22c416182470c8e25dc4c98815118a0e943d748158b22195c0e98301102a440c1d28853121a1f1441486e907021adc0ab84c70abe24024c9c5910cae248c47789c105fe1bc40e9910310a61f144148f710d6e055c263855f131522c632b88a50bfa0bac33d86ab1f6e0e7c4588977896224d249ecf6b0ffd1ebe32b87af1163092c40a88ef11c221a63379004902b092c0e983011fb6440a3d7c03d0f5e2322402c6c300e2018c19188a50bfa0e2c86e803f0fea221444086531f6e223c437872b075641021c5c2eb0cf609641da82c31ede0e2a191c03b007a434c19147cb90d621941d0886e8f5b164c33886f110d11d2e442886b10ca21bc2c986710de2080412690c086471b0c3d6803f0fea1ea419191070e96224c46d88c911de194c3dac24d0f291d2e3618323220e1eb43d4803f0fea1d2c32b87b5115e24e44da82490f2b0ea43ca47b58d861eb43d483230e96074c88387b5113623041d588148f6b1b0c88387b5074e0ecc4a447b5807a1ebe0e98eb48e9700e401e88b10f5a1d2c1d387b486471b0c3d687a9007e1fd4031801500e20e7c191821121e21ebc44988db119223842c8824d06061f2c1bd47af80c601c400a86c30f5a1ea4191821121e20e7c01f87f50f5e20144578939134e09247be85930f97080437886710f96209c3cf880d0cf20a7c88085c6900b1b0c3d687a906461ebc17f839f03a624f4402889a927b1b0c3d687a906461ebc0e980150cae018c0388211073e092449e8f7d0f8a214c33c9102927b074c878803d21b624f2458d0e510c921a610085c68f6b00e401e90e510dd1ea601c803d21ca42ac464839b10dd0c8e3d687b5064623123cac67320090c8e32b839f007e) (q (ReplayFast.packedGroup 6 0x17662cb85d8824b01340924129809a04a2093c04d024d030e02580c2816b00e405a41138076044a091c04d024516e62ca85b88b7b16542de45d78b2e175a2eac5970ba9174e2cb85d28ba3165c2e841ed807a07b20fac03d03e907c601e81f083e700f40f943f3807e0fca1f8c03f07e10fde01f83f687eb00fc1fa43f9807e0fe21c6c72707190e3e393838e87231c9c1c845bb8b2a16ea2dfc5950b7d1e7e01e87a88f2f19643fa468b8cba43722f3c72520e9172602790328a6700fc7b64089969e022431685330b92176c16787968b9314cc2f385c90c6618b42f28b408b9301dc2e4861b1df5179e318862d13e117962b883dd0bca124a2e4c0770d1514ce3168b4f1656299c0938b5707661f1429985c90bce1e5e5aa85df16921d4e32f8b1c8bcf2d3c2e182230bb62cac5338b570f8a215c41e87f10aca1bbc48a89110e021c7c294875309fe3b9c77a8ef91de60464215848d1555172642c8827101a1e7c319862d0dde19c42c985c907f6125c05b82a5049227e43318b1c8a672d3c5338b570f8a2164413880d10a2214c41b86ef0ce2164c48a89110b8a37640fd85e716aa1c1429984f30f2d179e4888915169e1bbc533867116ae1f1442c8827101a164c2e283fd076637640fd870117be18cc31690c310a2214c3ff864b19b6179a48ec26b04ce350a2f3c9130102030c306808d169216841f28469163902265a78b2b0dde299c09380890bce1a0c5ab83b30aca40fc42b883d0fe229642ed871f0a5240240938b4f1656179c3418a5914ce2d5c1d9903f10b2209c3cf87010ce2245448884210b8624747738e2d054608bc08c8aa6923b049c5a78b2b0bce1a0c52c85c308421c0448a8911045a247403b821717c23b2a48ec127169e2cac2f3868314b208b42e1842107f6299c5ab83b3207e2164413879f0e0218ec33889130102247405b84950bb61c7c2a5857f07a124765ab856514ce0ecc152824913f218f448a8911123a3f9c06c8eda94b3299c5ab83b3207e2164413880d0aca1c0437786710b26245448885c51bb20ff40fd8a591dce38b477c811909222aae6ce8aa781723fe252cc911122a1c045338b570766164c81f8859104e20343778dd903f619c42e283fd17be15944898299052a20645a4860d0102031448ecd09092236845558d7a8bcf2d3c59586ef14ce19c42c989151222049c5aa868316ae0ecc81f885110b2214c4138837101a179c2e287050e0e376409f84f303f61e5e7258a591c59179e5a78a6716ae0ecc81f8857107a1fc44288853108a2cac2b28b551226049c2f38797042e2474040479796aa1e5c59545e796aa2d3c2ef8b490bb62cac377891303ee170c88182990b6e02042f38703201116de12281e903ce307a044cb4f16561bbc53386710b2624544888127011216dc3808aa716ae0ecc81f8859104e20346ec85c503f60ff468c8ee71dea333c7168ccd02323fe406280cd108e367268cc12712222454595870114ce2d5c1d985930dde40fc42c8827101a37640fd86710b8a0ff45ef8913052a20645a4860d19b60202684ce4f15563c3a66dcf911681307e4fc8f7b1579206681f8859104e206442888530ffe164c32985a10c560f94222846716392f7e7ad8f111df62f7c7284aa78e4627c637a873d101715c45a047c5876615946a34747848e092414489f88b6f02245a78b2b0dde299c33885931226049c5aa85b700ee086c3e28613046e16543a389f10b8e3304713880b108e20f46cc8857033a40fc5538b568e8f2d3c2c98a671656245448881271dea333c7168847023236741ee819d01722d043a3891916ae3bcc24290c293e32d545a78b2b0dde299c3388593024e0a5c14c89f1154e2d5c2b28d4710a221644298827106e203438284f30b892a9e3a38b408f8b1bbc33885931a3a346c77d8e51108e36e414c8ee10b8e0864403802b10a6105c41b8f5309e61c123a3c7230ae21cf41ee86c5108d022648980890f8a1d1c7628ccf199a085c7df821903923a9c0158649203e111c5a483f30b3e3bc23a3c701165624544888127045a1d1c03b80c5042e3b6c7658e2708562aaa3a3c22d0e02176c5a78b2b0dde299c3388593122a24440938aa7059e2d5c1d985651a8e2164413880d0b920fec2108be10432008c0618747092d2f8676d8e2717bf0364555c1191ff12a9e66e8ecb19b608640e486490e8f114459b400f8e8e003a52cc0d912311f160448b2b12262d542db87978a9e2d3c2ef8b490b2a244c3cb87031dba3efc10c90351d76009c36e8113157a0c6470147978a5a3c32044c5db16562d3c48a8911024e088c2e180890e021d4c1678b570aca3be47738ef51c5a3bcc098842b091a42ec6ce47538bb61c7c2948b4f0b862cac3778a67052e0b3c5ab85651a8e215c41e87f120110b3e38f87230dea1cf42b8854a81132d3c53381ff0b86088c0fb85db0ce2164c5958913122a24440938b550b6e440c2ef85e900ee091414c8295052e2d240e781e903ce2af44fc839b0cae0b3c4f887531ef604c408d884d108a018441388530e9a1e5c40c87c510a2210413b862b1efa40fc3a38089161e2d5c00783b707a6105c79a49f19af6320464188468ea31d4406a80d91d291d4e6d08f090bcb030c01284168b6f186c2f28217024e02042db8753183e2d545558e2117c11d4e30d91028b6f) (ReplayFast.packedGroup 6 0x1bd43a8c6830ae21cf208acd91030e35ea007c00f022a179637e85791bb116de11c81f486b7090430b429585e20bb404041ff8996158436b8527020e3b6a08ac00f022a158c0fdccdb166d06a60808122822b003c5a781ff022a3ee468e8b5514ce2d5c1d98d4710ae200c42c9085035207ec2b68b4083f7299c5ab83b31a8e2164800867112ee3d9c76f850f0b863d420d4cb570dd2299c1d9867112223c447ad85c70b8a3cf438281fb078604fc74d80d712310456007875316822d3c0ff8b5514ce2d5c1d986e91a8e21648428857100621543a4800f022a06a45a482950bd217ac2db86dd157a3dec1ad856d1ecd0d6e48889150a521c241ad856d1df23d6406c82df8eaa1e9c16f45b794ce2d5c1d98b4f1a8e21543a48917122616e47df85b71f22020214ac671122e244c7888f5b0b8e17143828efb045610740fb813f05321d442db8db901ba02020d4c6e90ce2177c40c85c7052a3bea08acb5507662d3c6a3885b0ef6215c4018859210a1ba433885db0b8e171438283fb0a522d041d9856d0a3e3be42c68115053206b40d443dd8a3e1474267812283ff003c3a981ff07ba1be412085e50c2d1d4e3198b3716821d1e2b384cb0ab107fe0ff83dd87ba1c7a0ffc6f903fe179636c871b07bb14f45a041ff8bb6299c5ab83b3169e19c45a48617103208f43a340898db2185a007c089001e2cac48b85630aca2d5c5a08b370d060f7422880df0bc9003e044800f1a3a2d545a781ff1eea177c5a48753169e2d542ef8b491a3a202c7dc8b4f1bb23b7c35c85c31f323d8c7a84f7590163d827b7c24d070507fe7dc8b4f16561bbc0938a670ce22d5c1d98d4710b2215c0ff9001210a200c4bb8f750bbe170c5a48f6f0916105c2428f6300561d4c2ca8f990b761aec36e82390c9209e40f64f6f94ce2d5c1d98f351c923dbc1e18db1030a3a4a7bac6ef0b8a1c142798e509a3b090430d497794ce2d5c1d98f3b1c9e3dbc1e18db7030a3a62007cb2b001e158c1ffc56516ae0b3e37a8dd8801f0224007862d07fe0b3c1208fe516390ffe00780891f722d3c59586ef024e299c5ab83b31a8e216442b9001210a422c1ff85db0e3e14a40ff85c320110ffe5338b57076618cc31686ef0ce217141fd8f6f092d003e00780bb8dea202c6ec400f8e0202245a78b2b024e299c3388b570766351c42c9001001e02ec2ed8fb30e3d07fe1d982cd1dae25dc71383c3030a39da05dca6716ae0ecc48889151e1e3cec7ac8e4f045e0f0c21581191ede3a647fc80c91b6d003e5338b5707662d3c6a38859210a022459586ef0ce2164c48b89130b8e17140ff81fb07f60ff41ff8f75001e02ec04082411a3a346c7d088470af6114486140bb96ae164c06f90c308a23e842bd400f9656049c5338911122a12447e48e511eb636e408c811b019a02ec0074fc9922e244c120808101d23ecc2c78b409f67152c7d0c569166d3dd65338b5707662d3c6a38859200219c448b8f6f1ee30f7424ac63b09293dbe1668917122602dc06f82a10102092417689f88113245c0444f6d9dba170c7a74f679e1e1c0c7ae4f6387ae105a6ecc6830e79003e007874c8f9714b4382474b8f961d2a48cc0491231375601890a69a571c9484a48478096211a171c2e31ba931ae00c8c6a92ef19cc80148538e4a3d8a424c5951a55210e391906290831c9c7b3483d874a3e8241dc5931bb120d609089768d9f164c36748338cba4392418c65d221120be11f8fd0902b1be440a48278cda404a412c663201d20761d0900a900f14047f7480187823f222d0c5910b41042e019810a8b8b164c2e241d7806a075a0ecc03503b1075601a81d487cf00dc1f340a78062029a051c0310145029601880a4815300c4054411f808a047a05ec043017908160238204840f011c1034203808e080a0edc03503b50826023820888070124201440580921012200c0490801171e2c985c68ffb2124400475790a61d5a3f6c853100d1f9e42987ec8f63214c3d847db903a1f6a3c8c81d0f211e2e40e878a8ebb20743ae47a5903a1e923f0c81d0fcd1f6641a87d88eeb20d43ba4769906a1da23ebc8350fc11ee63eb87b88f331f5c3cc47f38ffa1fca3bdc7fd0ef5204e4138824900720f441d47ab907a1eaa3f5c83d0fd51f7641e88028fab1f543ee47f98faa1fe23f4c7d50fd11fee3fd88128f4f1fec3d347938ff61e4a3c6c7fb0f191f3e42187ce801f2104007478f90821e3a35bc8330d6d20a641886b6903720bc35b475790521ada315c81b0c5501863ab80608eab1d54030474f8e9e01823a6c74d00c13d5e0e785a48b4716442d145a58b22169217ac65d05e922c62cc88b09db701348664e218e46441a6fdc7231bf534162cb8d04900b12a4402438b8cb60e2a68cc66320a1342632d90f899b71c948034c1f8e46412a5f0c72320b92f7e2bb909695571c8c82d42b184660ac2553c04f1ff929662ca903493e300ec7fd4549809a1522428c7271fe920361188fea8feb08dc7e747f18e463eca108c04f0421084e0278212842b013c10a4219809e086220bc051082d1d0639187408e7f1c8c39f47438e461d0a39ec7230e791d163918744842f013c10b41ef807a07ba3d4c04f1edd1576392855c8ab71c942ad43938e4e0e4a2b0c7250ac1156639285588abf1c942af41cd8b3607321f1c59907c5)))) (q (q (ReplayFast.packedGroup 6 0x453e331914ea37f05442a851bd8d1a3d828ddc7150c3546e621086caa36f18cc3238288a36b0d941e351b388b6118c32451b1828246be07c8122a35b089c01a80450262172a8d5c44708d946a61fc83f10a96153c00f860d10d1469e842881aa323036c8c851a58b620fd28d1c26303dd041e08386d6a343071c0f8478d8b62187202fc05d00b6017c0ea878d0eda1d7c8cfc10b000a028a8cec78d0ebd466e3ad80a2a3330414094519787ae3d8c2fc83f4817b021405e46b18d621ad48cac7311f060dea8c9c23903e141ae01f906a894710a406b84a2a323023405a518f888e41728c6c8030e0d462e7d48f7ca3131d5c41b51878196032473e518581ae03346c35183806600dc01a8dd0a30319cc1269004997733f465d85c31a1945fe32b872aa2fb3874290517b849a0a827b1c42f1ec545e64018856a2ef07040ea517584fe07ba8b9c6f90e4e0c1436d83910c821b5a8b8c143024d1dce08587670ee545be3398736a2db06446c5516b8452172a8b4c3b722cd44ae264912aa2cf0e341c786c90c7a1cfa86ec3bb21b945960808124a2c70bfc1a651619ed2003a7ffc6731ffd457e33f86ff082a17428aec4410c39456e17f882ca2b30ecc3995155876645528abc3971ef945563398734a2a71b8c4165151849e0a328a7c24f0c91453606780a8a297194c32b8a3ca29307ac19d5147860a3a7c42850718d061d0a3dcc20120e11ade3dc86b6a28b406c399514383720da41e883cb05c20ef28a0ce9f072144fe2538447212f19fc84b513d8cbe44ee36e8f98a0971b6482551398dee176289bc66f2242215c7d7500b8db2402a89ac3b5222944ce1da82e1079944c637c9126a25f0bfc890512d8dea449a895c11d225314b427d51278db60da438d5125860a0e42891c1eb0b71351e6a3902ba0561eb2890c5930de220b288fc657223b074c2d1511b860a0e321a0c3411059446612f838ea22f176c2e9511584b2214271ec11d1c79444e1258399210544464018708a21f02cc331824f05c20a32886c07f00f6154a885c2011dad442637a91078d061cfa881c7f309f53e4e36d8f92a203191c14650f9828e049a87ac3ad074629da872c235042d404635c86c120221cfa86ec68504b2210a866c0750989430e1828336a183050c09150bb83d6427e33085be9ff7197c1fa4fa18896417268bc1611f2d2d5629483510e112cae1298f78963b0c1436b41ff84a62142007c00f1f422cdc35f90af1639003e0078fa120ea2d5c84f8ffb16aa2cdc0078fa11a2e2d0433f845103fe2cac2968f5d163a129c85384930366102c2a74ffb801e1bdc5a08b4f1f42245c4898ffaa16b053c04050af8896156284fc565166e2cac39281fe9ff73fec0078913122e3e845a0909f163a429e253858aa13f1bdc5a781bd1fd621a43018718a0971bdc8254ffb9ff61c6a84bc415092507fe37f84510b2e132c20a81ff0a3942561ed83f0a0eb1bec33e873ca0c70ed44bb505d8cc602cc236505b86d21c62828d04509f513e638284f90bb60fec2e8504b8bf220a62e885d70c5a1a0452c8829042141062ed90358a521c12819d01b0e55407e34085d0a027071c0f6500f82c240c2805c6f70bf21c5c38c852906de13e41fd85d10bae18b45538829838616e23f9c7f310513f2622085d09ea308dc30e4b4f8a8a180438b47a78246148a204c2370421003e0078fa116822cdc2288b4f08122cac2b287a716ad102603e8f95081214ec0d4851e969f2d0459b8451001e12b47d0807f169e3f24595900b16aa14b47ae843308823d442498f610d0e170c10b8edea0172d0400784ad1f4215142c247d58faa0182804c847092d401e3f688369ee30da438f49159d2e3a4c2798e189093182c42448198372163a1f7c65f07de3e621ffc82b10a907ee1a8833481770254061400f9f42245405d8b411f42003c0fd8b2b1032053c0a281531d32393c7ae858d030a13cc6db847d1ea1069e0a9854e81772d047d083ff1f9202ec5ab8b4f20ee216c3bd885716561bbc68b8593122e2cdc22884c9105a15642ae82fd0d7e1b1c0ab8ed3163a129c0b0858b1ee22c3c0d680b70756069a1ffcfa1200e0ffc595500796823e8400786f90a7a2cdc2658f950a42400e0808ffd828a048a7fdcfb11fd63fd6259858c9fdf14b43844feb837a3ec27e8c2430c2d3f3e2ef87069eeb094c1c84f678486186a007cfa1001e24560fd8b2b0aca2cdc5ab891188a21e9e6ec86c70ab1171674d8e970e063a0a007cfa1001e04ac03a807b169e244448a8f0f0b8a2d5430d8f611ece08bc2f48151028e3a64727817d030a061c7388db71e76025406182b305263be406a82dd8eaa1e9c16e45c5969e003c5a08fa11eea2cac3778547059e1c7c7ae8b570bb619bc83b8859210a17142798e4f028616227bac07b011214fc5aa861b1ece3d824bbc2591ef1202e08f87710e99022637c807b0a861c7c044871a801f2d3c0078b411f4225dc5ab8fc91656159440c90770d0e2cdc22884c91eea0fec40584929f933e840fd49778d0a1cf436389769f433e845a04fb3894e111c2494f758dde21647ba88569f230ba417380809eeb421484586cf09f2176c294871e9eb71a145554cdb87722af6342874294cf1bf43f84977966e2466228855890332cac5aa854f0a5a3d72007c00f1682202e2538b1c8ea7) (ReplayFast.packedGroup 6 0x21a2967c67f0ba5024e2538524812302440498648a59b142c96651a588764692935c23124d5100e1ea85c308054b360a39164a59700e40718080a53711dc2418648891f125422384932382121e343929a856f121c247864885570aac15b8648a33b039c22d80930169029e053919d22ed4b2603d807d0b9a186a3c6c43b0f194b1e3aa87c306b94b1602384210b861d543c98206a5870fd40148112a58300ac01383f500fa044a95fc02b03e14af6289810502494aee0808eda9f4f01e47d352b988a2157a95bc213256b008c06152b3843a07040ec52b18cb611ba957c0ed1f594ab601b84250b954aae2798c7ca553025481452a58c824a92953d2911946334418d8c569893032462452a5851e4a4c14652a381a602a2950c317026e042a5dfc43d0aa52ef62cb8bbd178617745df4bbd8bda177c5de40098012075294fc31b22ed4a7606d929b811a030a94cc03d00720a3a94bc5cb0e061f041b15295810e028a949c5950b36464a948d29118b20c546295291862e0c646524c35819e035c61a528f8d961d3c3ad919f8ece467a665c32b251532be6578ccb043e32f2657c22d044632ba93ec43324f94a363518fd0a3d719348f5528b8b2a166c67f5289a50e30142f68c0ca50f177c2f18c06a50b035416f52838b2a166c940c23d03e149fe2ca859907e91fee3fd8754a4fb165c2cc8507082d49ee2ee8d1a85df0bbc12186a6a3af00ec8eb5279886e0fd293bc43701ce118426252758b2a165c03580690c2d49ce30786a492771b1435e843f127533fe11d81f098f733fc68584f318f549c617286a6a3af03ec0479028a24716542cb807d00f6185a832c15f02b600b24d8c66b0dc21cc24bac6dd2245145602285151af51fd63aa87c31fb1173e3308f988b6b10d430c45ad8866153a28ac515009236c42e7850f1b6a1fd44ba8d6d136236bc29983d711d21b742d685b51b7126c64ba8d6d009236c42e7850f09ce36d24bac7f5009236c42e7850f1b6a14540238d9913e20cc419786db0dba36546d088e91b5e25d46dc823720c925d6381859f136123a61eb83f48feb01246d885cf0a1e36d421784e31b5d173e2e7807d024d173e2e78db5009236c40238d990fea36e40948515005203e46b689750b6a1b741fa88dc8b6b14540238d9923ae368438188e909ce0c646d78d950b6a0fd24bac0491b6214cc46ec4e71b5d173e0248db1008e36643fa8db90a2a051c21981250a9e03e436d85330e261b646b68daf1b420cf46ca83190b3e237228ac0471b3201246d88c4f189a14540a3850f0866049401491e30b9e105a28dc451093114560238d99009236c46278c4d12ea145428d86d723c6072c938821500f6048a938c049082a36c24bac0471b3201246d889750b9e313462791e3025125d66da80471b3201246d88f631b5e49c47df87f51b2a16f46dc859f12ea14b44d852718fea49c40a2871ea4e304943fa80270e3e49be11a8214a4db17342e7871693e305044f8526b838607b2934c2330482175a933c30b04ba3de2932c5d908121742931c5bf047a3e62930c65f07da16fa92fc663051d497637a9238a4b703ac07683cc9d5f356475782691dd5496607280ed08d5495e06e80baa4ab1a8434d8648a4a7112c2ae502f8daa40ba928c64704ba097c4294c1f876e307a927c58d037606f4925860f249b1ab41e2871ea4973ec404086110e3d492617986a6a48f1bb43985097888e12a484b51478dfe451a922c02703e1490e33a85fd0d494906819872e8d5f4274356c6af0c5a1ab291fc65b09761a9291ec19d1b1148ee0a181249ecb1b542aa8f65072548e61db873ea46f10548af92330a4e176476d8237004e084291ac145024d40be2b08457205d48ce20a86ff0a39434636590d0a4631984146522f8bda1c127efc5971fbd48b642b88030e0948ae2b38f94a453159c85747a181a20b6c05190bd0f4148069008704a44f0c2407e833aa44b1cc4313837aa4471eac401882d063e136c38452218e0e200c411521f8dfe174290ec5f70cea1a9290dc677155548662b89074a12b42541f883d70a391cf62b5873ca42f08f40fa521588760fe2909c2ff0ead3ade2728eb6a42317e438e520f84960dea906c5db059a1a42905c1c3042147ae33586e10bda47ac398506d894e41b20d2c3b1034907ee42c885711be200c2d18707039e07ea904c6c9066947e68fc8858a40f07ac33082888ffb1ff4410518da31a215a902c5ed0b46480438352038bda1682900c7fd107147fe184810f066d47f61d28f1aa3f717742d051f990261a428fbc6c70e3947d61cb872aa3e7409439751f1913e22848078a7e9eaf0f947ab51ef82c247b62658f96a247198489151478e4e451a8f5d0250d1d47a630880630101479e26280e1093945f6387870b0dad04860138021024245f28f2c31903a9478e08281030dad10063ad87d70801478601390c0a3bf185c89c861c88e311c43198468a3bb0c2c12e8390a3b7042c1ae87c30ed908162e18204a3b319842dc51d7828a08d41b94fdd87ea0fc432f8fdca3ab1e3c1018293018516a62d4845f07e5474e31a864708d9474621f84c50d2f1a7434b8648a39f0cac089449b8dba16fa24ac4950935473630d91cb80f615428e4c0ed0989471e03a85509edb3db47af51c5a36613128e1c00904054706316863b08d9)) (q (ReplayFast.packedGroup 6 0x4f7e0a68112a7bb17b49ea441380a2104c01653db80fe153a7e4c54f0b5a3f229ecc49f08e11fb63f6881ea7af1a1c16150098c7a19043239008a7474e8c2ac53d58bc630629e9c681041e073490b85d287c30f8426a5059a0b2191c2ae53d19fe64f3e76d8526a79b186c2dc53cba4c601fc21d81ed0b71401e37186690bc6171c8038706a79311c4236803f20594f1e01284d4a78b078c7c652638b7e498c0f653c385e64f0632e86aaa77f093418182010f6f0d2c14f90010f6d4ef675a826d1ab9482635c9208a6fb47e49be938ea777237c40985a304ce1a429dcc681058648342e953b782fe369a9dad235024e050419b53b38ade3d6a9d8c6530b454ebe9d690650ab61574269845700594eb626884550ab14eae22580b32753198c23753a7805a01449ba53a580560f7c9ba53a38da219229d0c3051ee93ed625e8fb4a73f115422b9065005a4e760878174a7334e6436a8558a7370ccc8db828702da157a9cad1f913620b4c16a8859272a4004023804305494e662ae85590d7e134419a81df20c94e5e395907d21054e564d8885911be480c42b880323f217b4370938f0e0a04fc95687c11fb14e4e33c856909314e461298288a71f17b48c6d18d136147e6335864d136217b48fc538d8bbe1eb27edd033108a189c7ed538b849e19743245389894e463a9c3c72b20363da29c2c5ed26f548a62659228a327198c92f9193051948869108690a2f30ebc9bd917913614e0e1cd824905a23dec6b387998f32213a819d0330e61432626090c8a703193c37089b10bda216442b885511be200c3a485a30e0e0c54395537fa3ea41f48ab520f8bba1eb21cac301072a483a9bec2cd06a20f229bdc3550dce1c1a404c5931011471607391c4a3d3183c8f451a9887246a28a0c72722810276321809ca6e3193c9b8530b885e4c2a053c21d014d4b1611192c4865f052c19751db826e476a251c13d09453a7e3938e9e9da701447694f9f8dda3e7a090c06f0241473622091cc8d631894358512b8de644aa044c07d01114dde1819376a6eb19f49ba52478cd6491a9a8c24126a14d1601e9344a67b10dc99e50b9809a42e28e3c23f238d100e2138402a53f087494f42ef8cba0bba102c2230409479611391e4a377090c8dd51978876465a5a7c6f7169d4de62b490a69f9f1b8c7e75349847a4d222d4c43f0b514cc621f93308b6710dc2d952d982a24b62969c23b25a54b760a092dc8f1b08f43c652f1846e4bc28bbc21d22ed480e3269202a54b18bc95251cf8296473a90ec659243902f606380bca2eb08e48ba5187819a461a8c2c0d92309452e327914a90771ba441d48358df220d2367c6e90d9d201e1ed8806890f036c243520b8462482a28ac0430a2923a621788e8a17710e493f46c38dba42ea318c6310d85203601e880c9f3f0e947cf900ca6ef092c1d2837aa6eb1bec932409d820e02740b3532d86124cb29b9d02d212205641c85371a066491a8a7d14f08ba0a2a849c0b30b2a112c695846f0c92056c0af83ed21254dbe0ab8d2aa6db0b948a8536b8dea2f828cac60707dd095636e81eb104a498412a8251005a0c24087833a8c3f187c3119194a6d311042a950a1847e42829b3c6810ba94d961f9802501694d8e11c81eca6c310fc351935f848218729aec82b0f660d2a97fc3f125fe0fd29adc43d0a9d4d6603f807904fe45d401180b4a6af1bfc2eb5355808a04cc365513b83da44ec0f753538db216e29a8c69f05020bea9a7c63309314d3629e851ea6971a1c24b53498b6207c29a3c13f0d954d16406926b0dba0fba9a1c0df01754d0631e864709394cfe316863d05114cf601f80e708c2020400f83f2a6771e943c1533982a203ac835530981ce4c22957c241255d4cde04e809b0c9111ce2398648a66b03b412086a305f54cce07584c4a6631a8c68e532f9c7206346b9532d860e00b22d9c45f0b660fca995c679088e196c32450b9828642e2994c6fd1bf52c763938b1c9fc33dd47f0932782ba056481453258cb6111c402932385564c8606f8846a63f1afc363871aa38f08ec14342c980f2471a160c2c90c7a0b0298ec66d05414c6e1828f92a63317f438f41a58aca069298bc1e103993fee7fd846c88d311a4236865f11d147ee32691fa90b7132c2ba8558834b3da40d2877b8ef6216a84cc2eb21314c5632d82410d4641ac23353138c9e47d2988c24d10791fde2e587f70a714c3e24a8f6325d6111c33f8498a61b0fc497583d909254c2e1eb8fdca613118405a530788c20fc2982d2cf082d041e0848106a603021498053038df2154a980c0c701494bfe32f85b884fb09f432452fd806e108c2e5528788660202606d28718194bee386871301f91d863b087e98fd2128297cc10102e14bde21981510a0e15fc2a5469d887e198434e861ca5eb0c641b152f38eda1f0c1b1429188824bca143c2870c6a0a42979c15125954bc62e68214a5df10ec1fa45cf83da173c0f852ed82a61c54220854ea5d70f5c21783f0a5d310e42a552e781a60292972c08701494b8e37e85790e814b861218080a5bf181432c86a6a5bb03e409252db847a3f3296cc43d0b0615428dcc04923714b5e009801b01010cb6008801901010c9619683250dad467e85e919ea5ab0f641f948099056202481e52d3864a07c2197c113064e0cbc36b52d18966) (q (ReplayFast.packedGroup 6 0x3d5a8fec907120a40fc42c885511be1d24a7889f5016609544198b3d039e177c9d84fad96ee3eb4a988b310dce2fbca9791fd17d60e5ca918ae89f5b54c49018b31130225fc513952b0cba0bcca83867707921a9c35581b1036a0bbc7d655338e021494a7f8b6caa632ddc1818b30aa5f54845bb9203144e54b68c78ba4aa5754843738b7717d6193ca958ae906aa0e5c8fa8cdf99be531aa95d52317d551562f69454aa47480c513897f13022e94a9182552a4a2f9ca94c4d72a4f1374900520384960e64a78907d06f548062f6920124055496327897f1302206c416882b11be212c41c94f1144e09545f385ed28e9548e4bf89810b22337c5f3839904aa289aa90c30316ed547e186838caa3b3e0c1c15017a576149a152d0170549546e11b8216a8930804a2455198dc24182a40c4c92901545e2cb86131a3554561d98730aa2723a4233551187560e5282fc2eb20bd1ad61d586b5072a18947d446b58756159435a88550e6d543e3f084a0952f28cc8878a96aa1b17b42c886e110b2215c46f880328aa20b2a85cfa30ffd54260c68da2aa0f0bcc1e6550585d60b02a81c63d0519540632c8f98a9ff14b479c456182be115c2b05041a2be410491954fd8cba0a32a7dc63d209d1e561cc824b0cae1e527abcf5710653f6e1d583970602187c7ed91f4a9f317b460254f78896216a27cc6e50a5a1324845880309f153d657094eb150d53ce40186e30bc6454c26b8704a9e30e648bf54ef82220cca9e6c17502f6023c0b353cb83da4f2c9e654ed96ee2a2c57494eb874e4dfaa74c23305f5539e35e8595101a0cd2a72c1611ee93fde42b8ff6a933216c31d9498a9c715d490d54e18dfa1b5aa6fc24b272d537683e909aa9b726944d0802ca9b310dc24954d78c8e157aa6ac1611efd534e01e803b067553462bb8740a99f51443e454cd882a1bfc33f9264a99719cc81954c98d921d12a63d451109553162b28bc8a07b080481e5097a12e2cfa35acf810d69530e3398730a9833dac4d854bf9d2e39340be8e6ea97b25c44b9900f179152ee335864f206552e62f6920309c61c12912c7c910ae4892358c6290d61415633d9054a96f3cac79084e71be54e2e33d938aa96b10e42a954b3886a147aa58c6bf0a4d52be0598176a95b02c42365325a64a0e2aa55c65b295300fc01c948ea94f4cdc0b354a58e461a1482a54a382c2446aa50c6fd0aea1d02a4fc5771bb15276911884aa93714b450e54998aea2aaaa4bcf2d1b4e067c71d46b58d6a20aaa4ac9f5120e24148498b3ca92752442bb941d1009096e2258f970bce1344269825b0c91524632d84a92355523e254844708d55236172948b849e413a8c7c4a9231d3f8618282531fc220940ef9372a91310dc1fc548788264992521ca3d0bbe290aa42d3f708dd0eee1dd8976a4271b9c90954838cfa1742a40c6e523121f2aa3fc03f007a16faa3ec195069951ee2698f96a25313248945479889611b2a3bc16104b24492a3ac70509c616828a9c59322a51fde21687f6a8e71be436d83051d3e4492a38c67f0ba151be99686d6a8571324a1546b58c521ad41bd455d88a21572a36c59f07cd51ae01c803b02e551a69858492a8cf1b6493151f78d7e47daa32c42b0d95518e2d586648ebf1f0c3af546194821774523545f8822517637b85d08547011c02182a2a8b71b04364871ca8b3197c9a9545789ae1c22a1fc4c9287d515638284d92405514e02780510bb1500e3349402a8a31b9c17f9222a89f05849d0544d8402209aa25c1c30425512633485e30dc6171aa23c16124551f9607a810a8fb31f943ec83e6a88b1b748a0542b8b2650aaa21c157288311442b4855c861f00a4015830e84b7096c12b802ca87f1bcc416543d88ae1154996802d03be0cd28cac6dd232950ee32a85a0a873043c19954378166474c827543589961b5aa19c02b07da498aa18c68708a215a49d78257274541ce3439072a85f1a1c24947cb8dca1f2aa16c07d00f6187234ac5ed0e0a20fc46f881324061a541f2849f08cd1ff690187fd0d1d50ae377882ca22f4004409829f0d2207dc88b542381663c1ca1154298cfa1bec2e9542781f6044aa12c43907e13c1e0d98111280d37967838de4a847198c31e91c124be4a640f28fb4a84315c43a053f78c66191c147514f849e4fdc331824f0b2a1b0c0f5914ea7ef165433086c327ee506a9e3d3c702cd507e01e8039050d507605880ad018550661ed9418a2531b9489453eba65a4faaa0dc6c312ea506621d83f0a82f129c8d554158052059aa09c10702cd452636e91489fa7196c7e9515b8dce456aa08c0e50169503e0b6828ea81b077c147540b82da0cac14354099b12384c0cf8e869e0f13942748f06a65f4cbc0c481851b49379e0f283329bcb37942718de6a80f02cc0bd54058ba607dc41350078402401aa01c5e30d214946928902f07214f1636e93c49beb13a46fa54018d8e158222ec45d08ca19229aec5930de208049ae53ff90261a4a902c64d24094ff632685ed24064fee3fe8690a7f33ff40918111066d4fde1ec8648a7eb18b49f9c63b08cd4fc61ec83f6a7df10e41fa53ed8cda1a429f5c1e306694fa62fc93e78dee174a9f2c17b01ca386a9e2c65f1f324f142dc53e388521fa63f48060a7c31b642fc904b0b7216f421783d70cbe0fc27f7c6e51fdd) (ReplayFast.packedGroup 6 0x31de18181570a92207463b8fa899bf09dc1cf87010a4a2db4296811d0b6a1d06726868b82521524a3d44fd8dce09dc1cf868b0606480c50e84fd14691a2e3738b6d170e13f61778565208a418212dc68b0e02096c32e82f309fa14943a086770d4e176c66f8b99099214b43e58d0f106e484c56b4cdf85e602cc82793ab1066210e12893488e8309dc1de948d17721c845af44fda9c6096c179865d0d1609dc1de824f291a0a240e78b5f06061c8427e8afb10960d541cb87ab06391c8637387208d630e5c35847219fb62b5a12dc277073e16d413b839f0e421d04a55825b07791a2e34582770e02210c32e82f319be14948c78bb916be2e6433b83030a5a1a9c68785db2901337e66f94e31771337e225948d10b60ef2421c277073e16d434a87418772524a34acb8b077628e2345c2770e5a0ef417582770e5a0ef433d87250dce1a54127914f0cba523434582891b762ec45af81cf03be16443298303275e158c7b4885910ae237c41684dd0b491a5613b872d077a0e7c2da865b0e4252a412dc65b0cf61c9434a825a8e4324dc1dd887e8d2b057c0ad865b089619ec39290291fa60aec12b90650952119c1eb934a8b6b2d7c50883bb8606480a13bc277292a2cc213bc72104ee0eec59586c90e8209dc3909267077607fc59586c90da60c347bb8dfb108605742da869519bd38f6033811299bf2fa45748a8b244a2faa34ac67d26ea1214208902312b24e9a2dac3bb221e210c5d243bb90862e941dd88430d2a2ba45138a8b06aa3dec1cd83ad19bd0eee42185b50d2a09dc93387210e020eec82b86c10d920c340ae8e3d17d61b9c5138ae917ce0d540e99204908709dc3908161071a1b24a6845b58d2a09dc93387210cee4ca48b4908f21ba404442181610c6a191c2da92631ec62e94899c38b09524d0c24b469584ee528c5d2869504ee528c88d938122660c140ac885104be191c31a913524ce1b9ca698981144e2fac545864f005a4f14168866d07da176c910835108de05b419b469584ee528c9c09133174a09dc42886470c6a44d434a5433847e3fb234ac6e717d61a54545513384ee0c14a698851294644d439385b5174a18f431a838b0952465417c91332797014480445b584ee1c8484787270e022e9431e8635071612a417b82f90d4a16d4804538184ee214489a87210dce1ae436e8dfb15162e945f586470c6a1a563368a2717ce452c16893fd09c61a5284ac07505f5405e975901721294df61798d18a26741541e483cb0362427282ac36706ca427404084bf0d5538f6887865f286638f4a3f868128a600b27c6c40f07c5058e1868163071938f632f947f279650cc034802c8e431b9c13b92671c7a52545f7898112fe415457483550e422a2c1d7938b1e3633cc42b839b1006456c513870909b22cac7bb8f33174a0c340ae8f8c8e43415c1d88f1b0736289c17091330cc21c8282ac97f13021b9c13b9135060a446c42886dd151605740ac938b10b2215c842908b05de2f245d28e9f278a1bfc2ed87ad17d138f613b94a117de2f9c71e937d20aa0c145f58ae907624e02a50c27702c23dfc71e549b8aa6148a71ec7010a4a09dca4a8bef17ce2f2466385910a5a38f45748355242620dc7f74e3d979244d488d8a8b0a920ebc71e549584ee0584848c38d0daa42429c5c3af2985415613b94d520aa196c5d2505584ee0c1417e86e717ce2ba42c8835520aa194c5f485df1f9e20fc41c88df105613742d0505584ee499c82a8ba4a1230584a6b838ea0ab1b2433a9453061a1b5436987271a2e25fc84890550c92499412f8412a6fb499c37389771ef20e3431e825f02c205645f7897f17ce2a2c1d886730e622164842938d17d21bfca43522586aa401a414cf9925d620a2358c355074a0c0c37092250d6251428fec3a5060615642af856302ae54743994f57aa1a26c279cc2010f92431c1a54cc789922f225efc8570e6d0bbe2b2912a84ef0bbc7ab827716620bbc1d18f5684ef2f7c13b49a38b263ce213bc27723f9267ea7889f5221e2c6213bc70126fa14943738303074a2f6c264852d04ee3054687864f105a520442585db0bda53c48fa8c0b147225d457d4277874a0e8454e82eb04ee13f6a788a39221e2ee213bc6890a5a13241d289a3133e0e8418186e7109a212c87e908b100620b47f787cb0b2218a43108cc7068a0d641ab83550bb6302c27e8afb12ea196421086dd14720b742dc839901a2073c13b537da9420e8c8fec3ab16893d5e7ab8bdf16ed3eb61d88b0a9eaf2c2c17783b117153ce62f1948097ab1f2440e42ef85de54cc7c48fac967f0e6c81942ef9f5a2f7c59f87250e023e242928f570dce0bbc6798f390a5a2f5c5ed924710ae264626b882c85df2f5433a937d0cba0bcca8393c30792507c35381b1036a10fc17785db0bee02044c889730b2252025eacf5726fa0bcc1e487010a4a33d479c91fd0a5a2a1c872910b17a94df638085252406526c79c51fd8cf64e2c12791b71f7e0b0a59fc6b306060c044828907157247f4a508b451e360e644fa8b3f16824df459e825516312cfe18191fd29422cfc5a251fd86063d5e380852529fe2c9259fc30306022ae448389050d661c9458c91fd167e165c33a8fd31eae1ccc39885630ce64ebc12b8a629eaf196c392885910aa237c3a494f113ea52549d580b30ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x16d442b839b0372200c5008b5d0e1202cca0384d702ee03ec089915b029633621f7c3ef16fa2d740dc856d242525be0dc83d087df0ec4327866b125e24c437389b110b2215c0dc88df1026200c5ae896f2972176c5bc86dd0cbe0fbc2dc81e9243e0f448ff82cd278a1a4c24f9162a43f0d9c1958081016205ea3d8c3d101fe0f2a2adc27706060e943d886b1240627844b6855b15d936ee07d93de92db0bcc32e90ec8f6325b43d8487b8cea48fa3d8c277243e09dc6dd81b906060e94901872d0dce47f41de835106ce0d9474683cd2a0e1ec4166887b10ea21dc43c89d10e124324339824d0a6a14dc79b87b701ae07e48684dbb83720c0c1d292030dce19ec17583d106a20d9c1b287b10e0e176c45286ad0c6a197426084c31b7621dc04047b1874a20dc7b587310c4e1ec290fc1b906060e949018a2d243e2a44339824d107a055ca578baaa43f443c5d551a78b26469c3d645ff8bb64324356440d8bfe1bfc33a840d0ba1484e25d858a8f630e941818839106e3e047b587b1070651f484651fd87a20f2c50dc2eb077925b61d2830304ee3d5c901896d074a193c37381b912de176c1d283031eae286c4ba8a2ba7122e9a50dc3a50606480c5158a0e92df26c442c88130cd646343488351059a0f424b6c25b12da25bc5e58a1b04aa2e5a2adc3a5060626c442a8f8124061ac44f08ad50372443c0598a550ab605da515c3a51362215c18194f3240644fc51551ef82ae4652841c3a50d62420a268c66b141a2e6ca0d897509a211542ed91fd0d22091c1669206a32b19cc988518f8c66191c94c863b05c246dc6dd81df273d44fe2b6913ea2d32dac12dc3b104b5458e056844d08d9453e32282c690a7197c81688530059425e1299230a107096c572505582c251024cfc367029a0cda42dc6dd23fe197c2368467015a0fb49f5802c90a70fb42334277802e2cc400b8b190896005c13b899f076e2c2c48389050e02216c2928b250a5a1b94795839707322ae44fa885304aa4eac5a08b3d07ca48024cfc0171662005c4838905201e005c13b87011616267c2928b250a5a3cac1cc89f51632405e88783bc933f005c5858b4504ee0e7c80b8b41136221543a4899f0779408e2259398a02f005c5a286e104ee2c645858b45073e0ef44cf88451ed61ccc81f8563212d40361aa91629ee7200c2c88f728c470d5431586230c42533c8414ff78c3e40ca7edc8450c4e3e8c8064f73a8aa20b2139c24905a209ca7b3c681243d25fe33a86ff0bee17423a0c6792649005e7ed8277002e0edc7b983b50dce0e7c3a0897f13022fbc5458beb248e16d442c885711be4214845880328920bbc5f48bc90dfe52e45f3865f1ece3fdc574839b144e34640599011878605da7fbc30528893d9e39383891fbd1d0600b8277076a0edc37381611a2e47bc8ee86d509a613447b3816529b64e2c42b874129793dce7b98fdb974a005c4ad8959201d3dce13b8ff7002e09dc1cf83b70dce0ed47b98fdb077e0e2a7fbc3c307153ea60b0946b20623ea40bb801900ca4e8405a4fdba6fa196c7ed897f13022f9c5f78a8b144e19cc32b903307362ba418291950dba47fc19b8335022207a40f18081205a12fca564fdb8cb61c9c0b0844b295621040bb9031095202c49e54fa982c251ac0ba90311c7b006c71e4f73802e09dc1da83b70dce0e7c9be8f7306223ea45f78a8b144e194c1cd94ca9f53058468b84d3295605d471e90309f170584a3581772062019405a4f73802e09dc1db8f73134a26848078bee9ee7196c00b937d0b2209dc1da87270dce0e7c7b3938b10b2215c842908b271a0bbca5e91ef12fe2ba45138be90ca63dcc2cb86750dfe1114324825f04ba0e249ce94869ecf22b4455900f1515214e33b88529bf70bcc827863d10a531de2bb84512802527a543c10302511ff61cb8a568d871974353469589ba20b200bc6c30ffa0c0c13b86950772005c3738beb0c9e53b45d28277073e480c513898112fe09545f385912a525492429c65d05e61a9c9e1843f016612fc82a88331f160f423fec01716ed1d0684582ee8d2b1a5400b8277077a443c5d246c3802e54b434ac0172a4209dc1cf8b772406289a2adc157103913f635c949e84b70bbc2b2908b1fed005e12d82770e0213f434a83b91bf60c0c3a08017176a193c2ad87fd12ea07aca0d86c3087600ac26883d726ea3d9c68e939a8ab72ec42c885ed29022e6200bc4cb0dfa15d42b08bb50c9e156c00b87fd95ae18ae1aa839723ea4e5c425862928a1005e265897528361b0c21d8017003e00ac22a901710a5156e5408bb10cda093432785750996164442d855b088a055c31587cd10391d0613b83b918ee193c380844b10b6149413b83b90ffa1d04a7a47fd8e02112c42d852527560f9401f905d093e09dc1dc874112e62a1c12a866d17a617b43fe4c778e02112c42d8525275600fc33186e704ee2a644cc8bd7099214b408e8c7724a61cec6954dfb8d2a2d7c380844b10b614945b687418a5a04743a04cdfa9f6424a34ac4fd04b609dc1de910f05c22ee413b8b5f077a093c34a47218aca2f5a34ac3030e42481c5da8277073e491ca868bb08b6b19ac9b844fd84ee0e7c12d86e70e023e2429284fd0d2a0ee466f83032406274c50e8a35099214b408e864f29d6278c63b85b51f2e1afc36a93b51c99) (ReplayFast.packedGroup 6 0x4de2970c49325a710cc20b528585e6413a844c2f329f9212632c860525be364c42486a521121c62903d3372825480604a8166a37710fc97051b59b6e0614727518984ae0c8288ec2ff10550a9e11981c9054e0842875c12702461be48f150df9dee378c2738ef0a14f3a4474b84e71b9d420e1868392944b28949148a30a03312a42334fdb84b24062310c65b0c410b9612782e5240d3f562ca95169fa71b4ca734f39884e51b2687c7251fa933663928fd295c712c49c9412180ce048256ec65b291d2b6622091ba838f071c96945e986ca17a2529c2e107a121ce17088728cab195488e81d321bd29462ef8c1a94870c0c79c90e693470f441798e1a91a315ac468497d87a21aac1b28a4291a351443638dd8919b06e40598663280e05dc07d94a68c571beca414623897611b423891c108924bbc91f462189761aaa2f5c1b909763f6c841858e8bd308f41994017802e0c0c373862b09a2188c2f58355037217a22f5c52d09921c044be45e98c46132431084d10c560fbc373870106062b7456a88d1119a15ac83a8cdb244a2b64528807b025650ac4d191a7074209343388201042e1e742f485eb24060a7c9428e768c4718ac26886210c462b4a310c621002d25f67f788391056336468787f382a64f6c1b946218c4206e43f9897c8c431884268862b0c461b9c1818adf037215ac83a8cdb215e484c5718a53098e4e6c5724ae78ad642ba310c01715ce13243738303214e0d547f788390e9220ac31091f4a14f06e426883ef26f22bc2573c4d10c560fbc5738623872e188a268c01709a218ac38090a721d6158c2b58b9712fb14b4264862b0dce0c0c4be50eb83721624912938100de01d40a683d102f60ccc13f8e1aa14f1c0431584d10ae206e466d858b244a4e0490984bd00f63c1c3ffc2fb07a11fce2b190a689a3005c31583ef0dce1c0418183750ffe13442b187f317461324296897d823a51f23f9c3ef0c561ffc0dc90eb0fe606e4181837512fa0e8c9018a2527563e848878f07086e3ed41de8295236933a608e8e408fff18ac1f786e7060650045e8852d0ffe480460047ff931626345d787ff231233a45fb8399273d51f689587ef1056343c87c8c7e89a306e4268899fa7020f423f9c11d0e0206e4264862b0dce0c0c4cf868b0ac631fc3f9912aa8f715dc48c545783920862a2ac41124c951462b58918a88b08e41e8517b82fe45ea1c1c3a30705506e18183a302fa0e0aa00c4c917a118ae7c4862a9fb706c47ed4cdfa83e1c9466f53f38bee16ea9f5c4e31bf90a9610082a527194626a939188a79702cc143462b8bca18aa9cdc5e3234d18ae00b862b24030fbc0dc830306ea0e8c9018a312a0e0ef4a468bae8c570fbc600864f131a262c900859117ee2ebc9cd88451f4618aa900c3ef1802193c4c6898b0dce0c0c5d787ff09ae13749008bf72736212c42288031f461c241aa8af122264e7a9cdc98d131647d4a78939a8fff2ebc327898d131620ac3ab88390ffe2114a5c91f529e24e6c5fb539f84aa28c2315d1130c564e6e518825515e1439e18190e687033e8c1c050538ada414a8c4c591231248ba90dc56f24350dee126837a8d631bfc358538b83ee4c921f9c3d707e549c632e867b24e14dbe33c8496a46319ac347520d88fe19228fec44708dd41ce0a4811286431c9483941d783ae0c828c7c975241a481a2ffc35106ca0d9c2ff508d8c7a4dbc8ca458d896216321f7c37507dd420e2a790678cb612ec220843927e648fa7fbc4b10c513f6e1b391fc94870d9c8644873849e0a2242dc4bb24611ac620a85268c5315a42c5461f86060e9430f872b1fb63fda268d381244a267c1e5806f00ce4e6c1de918f27310fbe1f782771f120c0c1d292030d621cb438081b909a2216c841938b07a24e042b1908d10ae200c314485b83721cb4373866b0c9e26c442c88571026200c31482cd0d26127c2c785290e120d441e583bd05c2096c4ef462983720f441e683511fde277c80b8ad289a306e439686e70e0213448fe835106ce0d949c0856321d6423442b88031fde1c24294858f0976253c86444d183720e9418186e70e0221cc268835127020efc2b18cf3211a215c40194571059134643982cd0e0206e418183a524061cb437383cb077a0b8417382ad05520ad4268844b133e158c875908d10b2215c42a881310063e0431490670b1e14a42a785ad0e0a01ac220885b26ce290c7ab94f31475419e24f8fb5111619ac833462988961c94033811102f605d4047815702b640a41c186490c52119441684df09ba37f2268c701273648942b1908d10b2204c12d84d0a73701bc08893e490e71c040dc8303074a480c39686e707a20f341a8836706ca4e041de856321d6423442c88571026200c7f787090a52163c268910f10e63ed2268c303074a480c3738b9f0c9e3d5c268538b85ee0bcc8fe837300de054c0a5858f09764f929c0d22502a616229a4c4890c914ca6319863b0d4d4c9637f86810ba54c4603b807506e5267e85792250b121afc36a899ea4c706e41e5525383720f32918c65b20bd48962c4935b0b1545a613c82810c91379e0b48de70101456e195817a940306e41de83cc8bff17fc383455b877a0f221f7c2770ab645a41f783b1158e487c500915b12da2df290fc35507363dec67494c6a2b72b1c1aa86e71362)) (q (ReplayFast.packedGroup 6 0x13445db497d837224f636e86db0d7e1af435d86b90cba0bcca0f83d1064a0d941b38b51267e432426086a728a6186240bca69074a29e2268c6db0d7e3e1c5d6437f82ae092c1d5837e888b21543a486db088a26744cd8bed176e403c4db8b8929e228da222c855097a194c0b185910db606e42688989130e2eb46fd865b0976216c9098a2f1526158c1248673102e111449e846689a306e442a874902c61b6c35f86bd0d761ae45fd896712ca3ea45b394f1142e0bcc268897c97f713f40b186db0d7e345c2f5d2290bd5189e39a87330c4e41fa27ed4010db613f45f6497d8cba0bcc4be4bcb8976163a49ec4a9088e19e432d84bd0dba1af435d83e511d2125c99086a90bb6455449e943a971f12a42238679100a124ca0e88e915b92d4632e933f0d551dce079812d0ee52a0e35e86bb2655147635f86b9279e14720b2c1b90b15058e54186db02ca2f2c36d81651506058c5f68565179e2ffc25e8bad0cd6194c9c4913f145e2fec2ee86e9207e40cc9dd885882cb058c2b186bf215e1b6ca368bb682c73e2c6f384bd0db61afc0b18c43133a266c5db8f9702c22e241cc89b7146d058e5418b8f0cd61b6c4228f6b0e5e1bb43758b2d15062e3c33588451ed61cbc37687351f160e7c83b86db0d821ae41d58fe902ca44d40b18f7924ce2d4448d863d290d3fa636d8b109f17379c36d8bec9bcf1b6ca368bad0db651b45418b8f0cd612f43268de7179e1bac397924110b221543a486db097a40044c38989150619ac32686b9119a2f2c51794f127762dfc2ed85dd226a2fec33f94051525379e36d946d130e26245418b8f0cd612f43268de70e6a216442a87491886233451793bb0bba44fc5fd48cd8d7a1aec4ae88cc9bcf1b6ca368a8317970e7c1d983ab152644545bf4bbb87563fa25c7cb8f0db62f0c36d940717fd2e3e36d8c1296f719ac39a4b4b84920b4498e4aa18ea22a825a3c24b07324e5a54fc303023a1bcc8814a8395061b6c35c8a9f1543527c5f64a9fa8022a0e36d8a2b98061b6c5158b950d7e345c36d8bc6936f02cc35f86bd0d761ae49d58f97136e3e82515c6db1396272435f86bd0d761ae46018a2b14962f1c9d58f971f4202cc4dbc331086e0c941b389b694571b6c5158aaf18061afc5e383a71f2e055c5f94a2b8db62f1c36d8b591456443c5254a2b86061b6c25e85910d7e444c3e48c03215e305c2b3943f17c913464b78325267d12f625e86db0dba2d2c36d86dd097a2fd436d84bd0dba28ac5c786bf150630742688aa1232a055c7cb8bba89a31b7425e86db14562e3c1818a83183a0e949018a3f0d7a1342541c6db097a1b7435f8577215e2eea515c4bd0dba1b6c5fa86bf1a2e2eea4d9c6ed0c3d13464d98c0917762dec5fa433181663e849d5843709a205ec1988111136f0a5414344d1836206d46f344bd84ee26dc37084bd108a3dac268895f8ce65452268c4bd108a3dac26889b70dba28ac1cf895f14ea528c5464a2b837226c454f84b10c522a324afc3ab136d242e35f9040897b1afc7c3890a896f3e849d58f07096e12f401f88e907ea007ca1180810bb208dc2e8490b92161b744af8b7929e228a24afc6dd145525763318a8292171b744db84d10dc2242c35f895d174e2a3433983b30e62215c4af913f1795257e845856522562cca4aecd1702c2257c4ae903089a344d448586810dba1ae42688563168e212c27c856d1f152d1e26886dd290615a45bc44d18dba1afc5a390af09a12d1e5a3947e9fc310d411e861c9f172dbc00b8b2697ef19fc91b4bf3a9ba53c25f8c69f0c912a0ea118fe09217520436e8a831212242c8078b32950726dc54186730dc2524c1cf873110b24214a4086dd17e20804a248bf717e626b44d5900e97e326a44d3900f17e12fde4db8a830ce61b84a49839f0e62216480094810dba2fdc1318249053e09dc1668f8b07162e9a7c5c6c10d7e05940dc8d171f152fdea4086dd0d821afc5fb94e51a2e284a5fbcba726fa28a24dbd48f0dba26dc5fb549582d20f424dbd48f0dba52044db89b5201d524ea40948f15060a4c36e9267292a0864a498b4d04020eb476b549395060a4ca40926704325254a4994810dba528c59954a1881e149aa4ad4810dba528c5f8548184ee51b4a405493875e442aa40c6dd29012336a1188cca91f1ae43a88276a9032ccc00b8b78968f005c59946238166198c3114a838dba09dc5418b471546500635c8750968f2d1c54186dd280244549fe54018d721a16342873e968f2a0c36e913507724ff2541c2771506520489a839f0dba1afc5a3903f10aa523c5b0940116f1523e3a49483a9e2005c36e84d1221e27da5a3cb85002e2d1aa40ca8304ee5204a4186dd222a2de45b0922916de096c58654838dba520c42a874929e21b74a478ba7221e28a2a47c8550e9253c400b86dd0d7a2c6c4858b7b13ed520e37086bf207e1ccc5f885631231520654182770dba1afc1d58f8728ff44d45bc4a838dba1afc13b8a8d28022a0aa3ec0dd018551b635f8f86a8a3216442b88df10064e7aa09c64d0bda2122268cb6109a22c6aa03c6bf280315a485753fd969a005c5c853db8f161f4a424c69127fa208c2718803245d1fee36c86770dea21222fac7fb0be94e7e37094b8a7371bd4a4f4b8596c62e12687c68309252deea118d0e96c72d8c5bd93938372) (q (ReplayFast.packedGroup 6 0xe4a4dbcda31d0a061471b497d9c7606146d3494d87622d0a49ec99d1336403c5f6490b811e00b243dc6ed1685216e3929434909313245ec8f8917d91f760b1803d00760ce236ec163060a534c8a346db83c620342e9c5d91fc2174a1bdd07d06f51aa66f784e91e39188e7f382168a77368471a81851d05058e35481628a6f198ca4244f991be4ec225ec47907c50cc600b839913f50b6632e936c82c714dc19882d902c612f435f82770dba188c00b86db09f214ec5b444f9a45213e468b8b7489f313e43e546db8dce09dc5d7898d13162e044ae8a310db644d454a462385b2188c59d46dd85b2058c35f8bc50dba300229bc16304ee51b429b82d9175d14de25485368c43071413045378c420f9454186470a6d18860b182770c4212ec914833105b2058c25e86bf0ca616843ee88df109620fc62187cb1a2e3e845ba83991449188654186470c7a196c19882d902c612f44c686531092168446f883f0f9609dc5e884bb247e11b431080b1262a14fc0d98bca90932a0c323865b02c60f9413b84bb08cd1f9e22585378cb6119a198c331097a058c2ef82d90a6e2f022ffc65d249114de19885fe8683191c233433182c614dc1a084bd0bbe176c16c8bfd002e2e0489a8331152914de1a082d916750cc6198915f17a10d060b184bd0bbe17b416c86bf068230843f38d170a6d1f9e25e81630bbe0b6460883418d72176ca388163097a17b416c86bf06821b7668b84b79726005c5ab43418dba23a4228865b20310cc619884b7097a058c37282d90fce26344c5827712ba28c436d834118011f9e16c8b80866312dc14983308db7194c2f6866d05a22122198c1630dca14b416c84bd0d7e13e43e58fef245e176c1a882d90d7e1af435c8d171f2e057c4a5894917260cc433a8d051fc6336227cc44b106e1f9c2ac85632252047458989271246403a25bc2d902c61b7435c8017167613e441c874929e227ec25b827689f3058c372852d05b212f43e5922f0bb62d5c25484f88bff0b640b185ff0d522da400b8b208d53523c0b145ff85b21afc35c853b0cfa48e229dca2b175d0b660b185ff05b114761d5839920650b6628e82d90ac6058c37084bd0d7e1ae4329853b0d522fec2b2895f1646216442b8bf711be200c59a85df28e91aa625e86530a3a0b642b181630dc21afc35c856507621aa45428bf7151e177c571903e8d53058c16c82770aca12f42b186e10dba412442c8857210a200c9c69451136e242c5cb8b8f179914ee25e86530a3a058c18883ef14c20ecc339824d23024e5413b8399166e06e449e89f28a3b44d414982d90ac6058c25e853b17f615941d8827716d614745b1903f28a2216a29dc4bd0ca60b642b181630dc20fbc29d8565075609dc59190330a3a19bc59a453b873227cc8878b168a3b1a1c36e86db0d7e1ae4a299233082a457c29d853f0bb2147411b801325ae187486480bf092917ae33c849289f3196c35e86b90cea341466c82a70d510d0625d865b0dba1af435d932b282e111c8368259283a23a49b742d982c612f416c86530dc2177c571907685b3058c2f582770d7e0b645a882d909f20a4c25e81630dc2297c399865310b2237c42b880328ea176ca2885eb04ee1cb435f834110f62c1c51583bc90f71afc35c897d0cea21eca298b5b129a403a4beca2b16e10d060b186e10e66215c401908b097a51442f585910d720d0216cc1630dc209dc52f84bd0ca61ccca28885910ae200c27c89b711be51d42ed86b9037225f45d5895712a6341449e82d903ee283c16682491ffd25f60b186e104ee17ac52f84bd0ca61ccca28885910ae200c4db88df28ea176c35c887b14ca25f45e649b797f226dc5d444f982c6297c2f582770d7e13e45b18a2b226a2a3a27cc4bd02c61b84399865310b2237c42b880328ea176c84594510bd609dc39685910d7237ec6f3834189da13248948fef068213e26fdc85b226a2a4443d91f090b729c45ae885b16f9379e35c8dfb1bce48a42b387470c76514c2e98f8b226a083c49493ae9f1747c41de4de79bce19d491f8a7d28ee2d6a6fdcb071bce19d491f94a316b5379e544913516e12c1e2b38f3a94cb13b412d84f894bf058c37085eb04ee1afc52f88570e5e19cc1d88f8717f5297e0b185eb04ee12f435c8a5f28a20ecc5328b0707622fec914922b02c22c125fdcb09226a2982583c3b109f3003c33a945309f22c8c58388ff201d297e40181630dc217ac13b86b90e5e199c3398a6509f20ec44be8b07226a297a532cb63226a0ec45324b5194562d8a571c85910ae237c401947494570584a6b912492fb15b448545eb8bd6058c37084bd0756451462148cd827606bc834835c8feb114457147358f4a0b6a2f5c3ab02c609dc2f5897d0bd6058c37084bd0e66514413b8623175626144c188cc8c47058c2ffd46d04ed17ae0b186e10e6612f4a28839904ee1afc2f58f87145917aea3689b7141d14de36d85ea89fb14d429b84fc85b317fc4b742d785b20b5c96344fd845603643fa44d1a2be2e12222d01b0e69058e36d84fd14561b6c268862302c628dc5a186ed088a44d45c489898732187a222c6db088a13444c4816382c626de42d84bb0cb61b7435e86bb26560e2c17c900911d241b2311c4d1136e058c36e8622936f1b6c4cd899d09a237ec0b14989953641245a144d18db6) (ReplayFast.packedGroup 6 0x30845ab8b9312971bc433883a1277d224611f8c1d02a60dcc3698641077e3de4166862f0c320d4431b85950d4a0bcc17c8063087a4274852889118ce252a4e5c23f183a054c30c86370da6165431785970d7a0da4a698a510d4a0be421e909d139642925fdc7b7183a054c30c86370da618bc35e8bfb047e306c1b494d314a21a9445282f9087a230c0404c1b8da619041df8f79047e0b3460e815306a216541b98cf518362ab45c98b0105c20e5c6b38a4899eb18bc60e86190c6e1a9445282f900c610f44618fb097f71edc31786190c6e19042ca859b0d4e2944556836f06d244ac0f88b0117260a241cb906919491ede31792410c6e19042ca859b0d1241fc1b7836903e2440c5fd925122561edc1618289073e484c84647b785c21eda5fdd07f06d2440c2cd859506de07c432086d30b2e33d41df8f7919d60e5c5fd8b9099eb19043178289211a49d41cd8cc2999b32fc6668cf4a4eb0b4484652518b2a165c5548aad0bba2a8a60ec6190d8a1af438b8c1d24a1308e6118b5904022aba895c6d320c530762cd85950c3218bc31b86a705ee0bcc0f786d30c820efc7bc86bd0d4a1b1438b8cab1a3644ac675826d187630746428367267a1952928ca511a3549262ee8ce694a341fc2ca8597151e2944610523fa47e346a920c5970b3649ba60ed3fd183948fe65f85c31a0532d649389c30402230a32acd1b19f2167c65546198caa18641b492830b2a165c65a8fd124ea19043178289247e1eda834cc1b20d22c0291fc0732253190436991288cab32d430c85950b2e3f4421f86550e2a48e61e2858ea46f2b041cb8b12996b18643178cb5247242cc1b882f923d142ce31b863f216532d632a862f21d9195691b8637196a19042cb859b048608541618b450b2a302c30c85db06a21b4c1b482e115f63de451c82ff190a195291cc5950b2e10fc9464cb58c32165c2cd8243042a48dc1b492831969333614b8ccc996b1b4c2ca85971822302c54e8b4515f6080465a8ca10742074c5c58b2b147148de30c85db06a219042ca862f06d20efc941828918162d1457d8a3905fe0e6c32a47b7990a33aa198ca4b0662282a30cc5970b2a184c1218f1d0c3211041a886370c821b4c31793c30d56417c16683c5077e3de42c782e5147230445c58a9d168a1b8c181824b0ce208041d087b6a45f447ca858394929723c46b3894aa45711041208730a25716542cb912b148143562ca859b20dd321686a8c6787360e6456848c19182230c9934c3f98ce30fc0c28c84a42716547bd839b108a32947d181d3072a2e428c0c6c50d7a1c6a8aac6a307a1451e2cb85990a1e105a8a2c7031ff144ae52585df148d272e4e185df139544a6993839094571b4c3ee86410b2a18bc2cd86bd066a47fc515902901560a32881c5950b2e440a88cc035044e43425c4c23d171211048ef50a38b36166485151158cda19a4554510395fa177457f50ff995633341348c3aa17f01e403b8616a0ff165c83f50a3a0ca179a846c5950b2e518283fd07f0bda1774611507f8b2a165c9ea8c1ca0e71a34666506f847207ba834c1d3149141060e98caa9acf0c0412581d31ace43fc18e501b851a3ffe8ff80ab20513fa62ef8fd49fcf165c2ca86130d8a1af41e88fe38e3611041ad4fe182024aa27d4c4410c2d3e2e17f834a9e3b10fc3984dfb8c6a18f43534def887a43242a94de7887a428a6d1c27705c93416316934e982f19842fc9352982710ec9864bed8c1e1844040492b926e2fb4028804b1256129c24a4c0f899642ba4e3c6fd0996271a4cec45113392fb65f68936981301ac033854a97ff19e4028804b088e41ba5fdc5dd17092fe633e86fb28a52fb62b4893097b33b9474d4bd18cf218cc23a86a4978710cc21e8492957b0ee42b88abc976f17f4a2e4b89807a4b6a591c23504211c865db94d50e41271e02680510a4d271617f835524451c865c48bb7138a1c8482a8bb6938b158c4e389c516452f0636493d0976f2e245c98f890aca2dc25c7d3e90cc217e4905935297132e244688b8697130edc2b1907096d70aac423447b875645647c18f6e88e711ec2394b6380a24a1a5a8c12329352d1e0bb907302f12d0e223846107ae125a59ac3b1076629a2591c16124a12c860a29164951f0b945478bfe960f0edc57cc57120e11b6e0ef86da95c719c452f4aa1847e0bea54dc657167d2a3e2b48bc3094e059251bc0c3017644624cec683093925362188416927b3e0c84d445782c61c9431f845728dd0b961728bed28f61b1c550487b8602480a424c657168d1cc62cb85950c31192e0578286877741a40d742e585ca195c51b865318122edc3258849182626741798cdf17d90b9660b884918260b945a1893d17120e6451b8bed176e197449e8b89133a266ca4692850896423454d42e5982e253449e8b8905ca1cc451b83bb16851cc660b866f181e165c3398a9b1092304c32e824f06422fb2172c8491826305c49e8b89200a0b944228f6b10f61cc2172c93d1712092c51b824d153647d41724849982e2d0c335893d17120c0c1d286ed0e62215c42a8f810e924c4c57c8a85146e2a3c6048591109220b2547c99d133609545db4a8587324dda541c3a5248d2996327872a85cb2be41728c4318111cde37585650e6d297e1d090e7040242fc14f4a2b847a07ba512c30b04ba)))) (q (q (ReplayFast.packedGroup 6 0x306e2ca85971835308620f9346983b10dc93f4c1b8d460d6a60cc5950b324bba5fecd1b20e6341a278cc7b17fa13bc2788c7297fb33f427b8c7897f7050c8b2490b809a04044854b918c7e18dc24c47618ec24c025abc6c50da22d4e02680510a452bf631f862f15f92b2e56582e495fb05bc2378ba4959716542cb9288955303e481447b78c7e18bc80c479182620d1c3db83610f221f024a6c5970b322532551c2770a71242e2cd85990072242a2e4c233055e172252fc08701a2028a523c085014528ae15980ba93970c6c085400d840a170c0068404938315f42a548f1808e088c3a748ed800e028a452c6d30d7a0cdc949489184da45da3dbc221068e080a3d1c0c901aa311230cc5df0bba2a3a2f0c6d30bc20ec430c90630b2a2b2c2cb8b850c5e229493d8acc8c3349042ca880d19c20af495391b118e2311c0c88185191a05a464d43538f6e05f40bf8c3c858b0d4c47689c1058a0e7c320862f07460eb453d88910c320b84144461986a60e7c16289c111da0eb41d18a7b11222b442ca89cb0c32282c0e987a311e1272e1d18b9093830d4c1cf86410da63de2493c04b009e0b2a448c6370c82165c7df929305850b164e585970b3608641a988ed11220d0c1a28c6d009a249c1628cb2924f23b41d683529123291c0e7864106a60e7c42885970b36272c10c861911da32c4448892713824352493c9cb0b2e19041a9839f10a223b42cd82190c3232c444886370c5e28ac49386a724a128ae2cb89cb0b36086430c8cb1196a28aa523c6190da61af419a49cb86a60e7c30c86370c821b4c2cb86bd13960b0c7df833493970d4c1cf861905c2272a4fdc691204e29924e5c6370c821b4c35e8fd3066a4354161492799ae0d0c65e48f1994632a41a185e1194123b64788353073e165c2cd88ed0432333453548ed8c320d4c1cf86c50c6e190431786bd0586178438c86a711d90d4e1a989cb148e1b1435e86190e321c6c22089270b2a2d3432086d30c5e165c1e8815114a227ec30b4a518c6e18bc35580eb23d1291e4e5859506a62d3430c86370c821b4c31786bd11da1a9c3558f1d13f708f4144833513f6410456049cb86a623c649189270c321b1436985950b361af447887190e36230c120860f05e60be404081ef029a0cd49538ac091e31af42ca86190da6166c67588ed05e60bdc4fd81ef07360cd456048ed8b2e2d4c2ca8b4d1fd22d62461c6c50b2a165c35e8fe30e3123062cb859b046608523dbcc69032231023d1c6190d8a18bc35e85db114a1c6452845e18b2e166c2adc23704290d4e2ad87b71182338430c8cd111860d4c2f090f72251178630c85e119a2230c47791288bc31b4c66885970d7a0cd419b8fbf148d0d4e30c86d30d7a1784638835323620cda1a9c3530bc231c452d88ed19861e8c06a8c9b028645c4091810115511e8e30c8cd106a6296c2f08c7111da330c115859515fa194c56888f10f46537c16d48f18c32334452d88ed198608ac8d88c59026e1efc00b836291db165457e861907860bac7f39249160117861a9861919a21b4c2ca85970b361af40228347026232cc10a8219057a3ef47df821b046e311c661833519ce032c4768afd2206178416e43538c32334446185970b360d4c4788cb3042a086415e8fbd1f7e01ec6238cc3194a4a9c8d78c71032232348eb8c3104d202143d048f18c3233441aa83110b2a166c1a38c7111e2048c03d814103e24a42478c3110c32334436285950b2e166c2cc86bd01f20404948928303e2339c03f85c319c6105c8a38f7f0e3a300a461c04d009e272a460c6190b2a230c460801b00ce1e7c4788113254d2306461855b0c821b4c317859b0b32297c94c92a51182418c5518b5720ca2bc25abc63f0da2157c5784aa99efe2bc2551c0b3072e2da2460c6410da6296c1cb88c114f5297e32086d3190a418c460c8c10721230e2ad86190da61af419a88c3058b1af430c86d3066a297c86a8aa30b2e1af430c86d3066a3efc3ee86370c8244a48ff8a7b205203041624aa394be186436987dd0732428c5184a5f8d7a18643698335039e190431789c1051a1b4c3ee86bd1ffd27062ca8597059a0b841798aa3155a494432991151381230e2cb8fbf0c6e19042ca859b00d2012c46181ef13870b8416249c1a7f64ec23dbc5970ab62aa430c86d30d7a1edc66889c113860cdc7e98a47a362272a4e1c597148e165460c859b03e642c457f49c18b2e186466886d31382270c31b86410b2a18bc2cd85990d7a0b84144828d1f7e32cc1628347011a31c401691b102020cdc0f8807b17fa3dfc09347b78b2e1b4c8318b851382270c30c86410c5e1af41cc8397148e2bfc170901a8ab7165c2cd8293043232fc2ad82010b2e27041498cb52251156e2ad85970b360a4c10c87b7197d272e63883471965156e30c83750526156c35e86c50c32272c38c871b08822d5c12683750b2e1b4c2ca82cd06b60bcc86a833517f619c46428a5e97f716542cb8c19148e48bc57f49cb8526165c4e585970b360a4c10c8cbe96af165c2cd8293043232fc36286bd0c32176c38c82930b2e272e00b8c2291230e843dbcb85040229ea30cc6191a36490430c86370c82165431785970f6e2fec44886a714a230845ab836904024a2c650828920d122465fd87b706a219043698597059a0efc7bc89cb1122) (ReplayFast.packedGroup 6 0x1b8401d803d226a0ccc1a884d9128219ac90282672825136630f838107de00e401f8add12510cfe01d803d067e0d44199861f07021b8401785911886212c19f84d9109a237c7b98c2505ae0fbc13188c911ca242c12c867b076a0bac16185e119b2233a26cc61f06a200bc1c086e1184a164416b83ef05fa1f7483188c8867f187c01783811886212c40186e1184a164416b87071f9e1c247f785db067e20b417e84d90fba23848af88d289b301bc038837302c6534a19fc03b007e136c26c8dec85af3dec1cd835505fe5272017cc250702187c370806f007e01c441d884b100600bc1b982d71212236c1aa839b063e1c2216bc02f107621147d18c250702187c16b83ef2a22231216bc02f107621147b583810c3e00f401f833f0b7a16ec36086590e0a0b5c46247059076212c40183810c3e1b843d3870906aa1c123d3cc25073601c4037802f06e620ec42583810c3e1b8401f831f0e0b418c479431f8f560d5417f9223063e139c669433f9076212c40183810c3e1b842ed87050a5a20ec42588030c3e0e0437085db0e0a14a438388451ed62134409833f184a195c03780150f4e0d54479890d11fe09641da85f70dfe244c33595192772158c97883dc8f4f20ec30f8381005e21147b5833f118a23842fb82d791ca0ec44d8402f9076212c401884d1026309432b83810c3e1b8401e803f00e201cc1888163226a264424d85bd0cb2176c30d87070e0a0d4429487dd0d921b54017852d0f4e24b2017c13f005e0fbc43089130a6a19ac16b86909323242400b89389077309432b803d007e3dec39583991356309c61286571ef62aa4367d05709df058446a433f984a195c1c0861f0dc200ec01e859309de216442b8855210a200c3a48f7b0e560e644d586cf10761c1c38283510666231419f899089df309432b8381007a00fc81f84ef1ef61cac1cc89ab138a309e89a849b0cbe24a24e2c381184a3dec1d888c49357236c89a893889df0e0430f903f073e01b4038806f00e617047dd8c250dc2212c27785e30d9e26ac484867b05d6005c161825912711b3e2c9803d007e176c2f185bb0b7a19640b1891311ca0e6c4e244ef9096200c42690850702187c81f90770ac601bc37080130e0e1c14367883b0a520fec277834311fe048c28f4c25984a1d1482b816110ed309630f83810e8a21bc1f7886a8c3f187c3a2888c8c3f0e04612891b0dda187c4a2907b130d30961cd839911ce44d44a24bdd807600f401f8eb71ba12aa67bd872b073223224e5c2c7154e0b02405c04510151e9e0378013082a1e9a4dac5911059262e1358ea4929306640c88e168fc7363c0ca8d708f2739548b68e1487031e4c7db83808f0b1d4449a43818fc623bc3c98785139626d44c589a1070206e4a35438183a60e6c0ab816112920c0412583811bb5272e3c28263002a00fca33865f12d11f8e87187938fc61e4c3f189cb05ca261c2b58cda939701bc03982772766153c554801713952aa60378013024a00ec01f88f3125a14b408e8dc109d2390a4e5c03b007e23fc29689c99e82248e2748e028fc743743f1490b920223541aa89868fc7248c4e4913511de0d54038806f06e600ec01c803f00e637940bd81b90aa51e8e0dc817a8f27248c4e4801712911e16447874585c2507a2e4c04f0096191c31d82ca885f037ca7443f3885e0fca16dc29905b51476346842b05b911f632b851c88071bc48d342c595960b142748c5e872718fc317846e858b138c56542059f122e9202cc0cf0192016461a8c25040a309c2408189186d081606780590f4630d460d8c39019230942e48c2d08fa30cc2e1820500963f841624205959616542cb803d040a269a162c059019e03246128c35185212040c18c36840b167c61540598f46035c06282051892012c04685c919ca32e402c82c5192631bc0c08cee858b166c2ca9175194e2b2c1f2863f0c5e475c62e929f04c6119c05a405981ae08142cd87a30b2a45d46538c490b9232e40e0804b0072023481480f100ae016406287850f161dac1c98c7523aa0b141a38cef077e33521c9cce500722aa44e58c5c858b0164062834923a908160648c4d08fa1e8c1028acb0096475c36884811216172460d859b0b2a45d406486c50b2e149c162839318a231846298c5518b6167c2e184f717b90e4e2748aca858b31f40c48c4a840b02343d18c1b090230bc1028183192d08162cd87a30b2a45d4046848108fa30bc06281830b922b2c36286370c821b4c2cb8c89190e324420181c118de170c3f187450726323c5c28793058a0ea41024c6f8566030a617c7a3018a30bc64a4c1b887e306a617c18101860acc67847a381aa30bc3d180d7198a31bc0c48481199131be637890b0902322c0c18cc89897312c2408d1498e303540d74c6d883a172a634c4210b952b2e67c90bb159528ae06f8a2a9833490460c4c678b2a165c2f685e313512aa60268aa8959733e42ca859925de2b2a60ec1af26760b6a565ccf9183a2b2a617c0d5019e30ba60cc049008e32da565cc19035a18dc317858f1595312606b8c4898b334349558d009833327467c90bb19f2306462c81b90c5e18dc565c6a51b8e2b2c68d4c59983a33e2623c21f04d60a643d04c4581e631061a391da987b1d740514c318d8a16542cb86bd0976160c3098fd10e35308e31b863f092d)) (q (ReplayFast.packedGroup 6 0xcea037c143035101b612c82c2807f004404090a104821c6201ec01101da4abc8508718807749ac9f040398022013486c402f804a11348b1927908dd0056316863d051d004600884db10e100468718010802736e479e829d1dc100460b98011134205cc0088039007e25a42538470802300bc0088013093622f2009c0110076084c166807305a2193c009868309c20b5a009c64f0d06004ca75894480274974a0f888c802300f40398213059a00bc037801300220edca0f92e310ca0494451839b1ef6212c3d580730e0200bc037803900e20dcc44b82ff06aa047418e82691a59004601d8011005e01b4061803d04260b3416883b7283e1c04039802f00de0054038821106e621ac1aa83ad0e090c7e32794ea807b00ec327807304260b3401785bb007a226c1cb9397283e20c201ec64f0b760b3401c803d05a20c7c143886e8b7700bc44b94eb11e50c7e1d0937e807716ec01d831f151e00bc45b821300e601bc0368011002a01c4061821112260dcc17f83550dce1c141db8941072e455c52187c9220a1e8a382cd9f05323b222ddc03b005e22dc1d68912863f00ec3a98996842701cc01d802f04260c7c45b83b7122625041cb886113721bec3a88996863f01cc109831f0936193c270c39f26fe1bd41db878489371d4c01788aa863f193c1098073005e0c7c24d83b7112e005c44d449b8c9e0e7c9bf866d005e005403883b7042223cc1aa86e7200e48845c285db28510c7e1cf802f117a4dfc1db894484271a0c10985710e85084e10986f510e1084ea68942125c625c40378013024a00bc453821312010b5e37a873e84270eb4674407391ae01cc0b9875111dd01ce01d88e5005e224c0b988ef002a01c403986fb0dea084c47088e70c363b0c462406388f241d201dc03b00c6196c46780630c5a00e401e883305ae05cc18f839b10de497444742d780c6196c47c82ff00e200bc00a821121e2018c316803f0f2e00e401e88330d1205cc24d888f10ca0b5c440925d04021d2c74e859f1d9d126e038802f002a0844031862d007e1e5c0b9806f00da00e401e8073093642943a288af24ba080449c8d451d3a09a4430403b807200f4419802f00de004c00a807110ee239c446839b04220dcc48d82ff007626bc0e981231d5100ee01788bd007600f401f86590e0a16ec4de85db0de208048d38ecf09c2375a43bc4db04ed21c613b899a90c309345714831805e0934125886489df3a9c2778d528d9f3a8c1368d4c89df09b4776449b83a600f4758417382e613bc24d88310f2a0b4436788f29063126c277802f1136178444b449b906200bc01f849b10ca4eac453449b89de20c40b9864f007a00fc43088f310d60ea49bf8663118a126c0b194d321c6242417e8f57123521860b9866b007200f41d786cf26e20b34143886f07de0c7c44646cf906205cc327866b007200fc824885910264f6434944ef82e620c4430864f0cd600bc367887109de225c44986ed07360ec481944ef82e61a24418886110e20b44036802f00e20bec01d803f09de377c2748ee889df20c443086cf10e200e4009839b09de2d1a438c4db10f9218601c803d04a6497a418c4db12b11f763708708870319d45db433f873240120b9c173067e0e02382c6590fb90cfe01c803f067d0e06489817382e61c1218fc03b007a434c8554173805e1bb40b98381117a0fbc44d802f117a01bc01c803d007e01c441888650d9e0dcc4498f7b07360d54425831f222120ee0b18f9c8fbb00f401f93f2870300bc031865b113d05ce1c087dd02e6018c32d90e3119d05ce1c087dd007200fc0b98add119d05ce01d803d02c605cc2f08da31a123e7449447dda09221543a486ed00de00fc03883111ef620ec1b987dd12ca4eac446483ba09221543a48f7b00c6196c32e88708fbb215c401803b007e0d5438485291bc90e060178039007a0e044c187dd114e23544c3904907de2154497874910623dec43b47dd80c6196c4a947a3805e00544bc94cd13711d1601f879721e2269a367c16321c10e06871838107de261a1c0c163007600f47ce892e82e7058c01d8039007a05cc1f78f9d10de20cc4a04173807200f45478833111900be01790e302e60e043a2887687031b3c1c086e90dda1bac3d188ff120a44fc48646cf8f461b3c0b989830cae1f741cd8173070219ac81983b112011f760b988d48f4f0bfc4da47a382e6254a367c6cf005d05ce83d8745005e438c1c08173125221c43d388ce82e705cc2748745005e438c0378039007e01cc225847108de197c7c484a70a96235c43e898f03a62f72382c99709b700ec01c87a282e71c1401790e30e8a41ec0b9886f1192074c49c86d909b624a20b9c7dd037200ec01c817302ae00bc1c0806f007600e4009803f1a5237f46e784e3019e380c29e81251b8604bc0d7877f217a02a41d58bf28fbb41ec3a2802f21c60e0449a887d11ae1e9e1d5887a8e0b00f401d8dd28d9f196c031461f82c6416a2f0c6ed1311136e01e803f0cbe16fa26cc66b0d210cfe56e88f885af22248788884805f00bc61283810c3e0b5c19f88f329e2213442588df100623e4a55939f12250cfe16b802f184a187c01c803f226a23147bd884d11be23e488f85ed15ba244a16bc02f0b2230941c0861f0dc20fbc16b833f0d9e232219fc33f0c3e0e041f7802f184a) (q (ReplayFast.packedGroup 6 0x2a72520ca4114e60ebc5854a4187520e945314a3f875a0e9c1d98b12947b29ec1d88a5c946749ac0fa82e705850d2e376834a9453176c6184a1f9c1e06146c04a0580fe01ec2a549f7961a080453a49e5857611dc32449d58766273a441c3b3149d06f60de8a288f6f1edc3a041bd837a281444189a08d5f0e5c4d941bd946606f40dc8ff7145106f64ea8a41037a28fc1f789f6837b06f41cf8a3d183e21542d189e5229627545208ca7143e1bac42c88130cd60da44b782cd0d22176c38f84c90d5e27da653cca91451307e4ea8a410cd606f41cf87371961284e1d587c68d5f14a461741bd93ee275452081bd0d5e28144d98c1f1465265e18381ee8d5f28cc51489f713aa290444183b10d5e3cec4c98567143e04745098e410a923e5a357c9d5196629020deca3313ee27545208a3f07de2814514825b194d06ee0de81bb132e2f742a285830d5d265e0de81bb132e2f74260924c983f0e5c4f28a3b86d2498a4eaca290aee27dc4ea82cf147d27564ea8c1f002e28124eac70119b6275483a8a3b040228f430985e328923b8484290e50432203441f81cb26f605cc4f244578456434222ac45508ad32ce2b28cb1945228cc50f8ca9a452284a653d447143d3296338903c99470d54373870899434ffc42c4c9b80fa433264bd453137d32561289316992710ec648c3db07e9323e0b983070421323607992a0991700c406885ca991304cc20f84f31545168e1cb85a2990f165436c86d698fb19849a9451d845a147263dc14d25d131e61d4916e98eb0f24639c23902e531be12c83b5058d31b637b85f918c31b6438c43238cde0c8a62fc13f258d3176118944a98b7024405a4c55a742094c18291490cc207aca074c539ec6125a628c2d127d9312e05993f720b9112622483e298930edc7104c43836a06c45ee42738ca209ca2d2c6530b4930e637a871a986f0c3449c4c2f8aca04748288c2e986b039417d4c3381fa4f7a4bcc6d90a7a1be438b871b0c1618341b88c3300a225e44974c338df214f41ee497992f23fd2618c3510e3d30be2b28fae985b1c541e84c2b86d225ba139c031006a09ca614d29f06361e2c613c76b1125309610f834718430c5c8ed40118022379a5fbc01121452fb60088dee97bb00445f644578022115a5b1c01116c51fee00887fa8d5f0044357495d802225724d1c0111345214e0088852978300448114bb7802251ca5a3c0112879104e0088412963b00449e24ae380224f9256ec0111f692aa6008943094bf00449d74a4380224e9a4e3c011219127160089398937b004485c49b980224dca12ac01104a926d6008932c935f004485049ab8022424a4d3c01125a12686008900e933b0044832499b8022493a4ccc011255d265e008924a932700447b24991802240ba4c7c011235126260089140930f004470e498380223e424bcc0111fd525c60088e9e92d3004470d429580220a524b2c011132521a6008886892b3004485b482f802220ba4a9c0111a552516008909c9283004481849398022410a49ac011205924be0088fcc805b004401640818022020216fc03104d60b7a3afc75f06c524b66ad82691d61205e40b83af07522c42494c72329c1246e2c8911c888b11145324913802210f48434115822a06740c58e18854b19c415248d7888e235a3e2c0490f891ee61d687b885b7032c16d490d809230823c8c2210f21231636a8bc08c8b19144624705a1761c12485c7271fb5242621f8c30920b058c7e34893825a224a07ac0f525412406182817291ff037c637442f855e10ba47cc4cd1f1923ce2bb899c91df058c86148e782c62c72472c16323fd0cee0b1833a866f058c19b46df82c61b7a470c575138d236e0a5814d0e3d07ee0b181fa91af19e489948d582c64fe2469c64d2775233e32f8cde9193095c9e948c58c6a402245ec163276922de93f8fdc915f1bfc5fb48ab82c63f12453c7252745228e370918c913f1b849c7409d8c7e027244dc163244d225e0088441048242da449c0f302152106008827f22ea023c42994108f8b035c63646678cce3a3474c81a31b21199e3338f3b031636da333c18f031a36aa2d1c7491f020c047c791f488fb012c0288495111e15ec22884970cf226644d2888f00a2012c24a857b08a2125c33f86670c7a4d2c033806500d201ac4b988ad132a1bac3e2885910aa237c40987490c9e1cac23e90ad0bba168c26c93bb039e0b3499f887e88fb193c420893708fa53ac43f918f11b121060b08840911f3e244c0488d8c5a18cc24b48898d721afc291488587620eac47a4881827a04ec384487d8316061c6bc487b894e3ecc24a848723811ede56583e50f6d21de24893488673058c19c48718a1643e20a2c1450246049c28c91e290df1244990486b8cb643c42cb86312102490c153844724a921961358a5e90c300447d84831802246ea3d1c0df0176111c15547858062034c3aa45df83824acc2ef82068e9708ec1959245239d1d1601880c70e991d0e0a6811302c6473c21c854f25da1c3497f83db065d1c160a684390aa6152c389870d0e2a4bec19791cf099a4bfa2ddc1510afe154c2a5870d25f6140419744e18062136e365849b8eb64c0219ac0cf01ae357a18ec07900ee186a16bc0110d8e1c5c98f82432169084e13680a682e7058c19a4073806a45aa038c1630612) (ReplayFast.packedGroup 6 0x38ac77d435386a630fa68fc0d51a3d41a6331828ca00b04bc09d8e349eaf3944716868d1c9538ae76285c31de534263468f3c819734240654cf986920d1c782498f9c82389c1a18e34807f3b9439186890dea3edc83b857f0afa15142a3817502ee4a744c78e2b19f20394034823f05da41a401f88c30e761b647ab498f8dea1c5438783d1079600fc072873b0032263c8024cf99f6e4a743448e2b01ca0bec434827f1c7a33e483dc36902e541de2bb8ba4a0e71c6407e832ea00b03941df8fe7007e401438c806900a2477a834c3cd079603944d7504187720bea01fc0e5007d3f4e7e58ca702fa39547e9868d1ca1358e6a98d630d1a357a700ce011bc52dae2448b6a9dcb15c42924e2b9f964104715868d1dc9419664d85509c03381c3468e00a0b7378c2748ef0a0833f2c653817f1b6538ae7158ca69f1f41047c75051887a1312821c6890b2e16547d48bfca08341046c181851c2141060bf817d1af540fe06f803e9fa73f4c72f503d8c0602027e5cfcb1cfd35ce0c3818b1ae540c624682af0bb130960798c249a1f1a0c3918417108e030c319802517864b4c687502f811e02d27fdd0bb132d11362388025089a3fea669c44d013d0ce67df8cd306712ca62f18ba8932f18bc31f84668dcb0cdc4cb83328dc726d419b46d38dca1b9c3718b2884fb0cdc19986d304f935de0228d76a05b0c1c19c502b80f201d42a750298882186c03d854e87b710e41ed92fea04f054c1b9502380fe472a80fc2411999343e3418d0e984749f4611501b888e4ea22a6c13b0a990a3e3178641051d406613d82830c91403e31991009dfb18b4a814ec7838a07ca196d2d7065a059a717c939092d0a167178efd06923b1a13ec28504f940261cb8a089a1f479c6875007a57605d26cbc049008e010c6cb4ff780463fda6a7c23519a534e66a78d389aef01246bb4d4f81aa353a69ccd4f01b2034469c4d15804a505220bc4950866105a3c9cd150f254016a088e1b213d3ffe1308ff7804e059a7fad1b709310d0631a8340861f16641874e538326394a7f5c18d1add38960e5802c882f1a0c24c8495089e105a704c0d7085643426cdc03701ae3faa6bec0451c49342606a8d9a8f271e4c6848d7d033a3822065c0cb1b35307606a8c1c8197036406545cf8b9e00ac0e193049fd7108c86847459f3e1d1255dc5c31575389602480471c493fa68ea87ba9fcf013c11980809fc712347794fe19f261b248934fdd9b3a397c0c88e2c9fb739fc6ce81851c593f4e73f817d1c593f3e08a8dab1d1a06147204fcd8c6a095c127913a9f8f034c0638db29d5f08bc7574dcb9b960b927e2c6370e7d3eee2e4934a9f6b0a04a314ec381ae3b0a523cd5f148e36ca666c04b19993ec602780808ecb1d947cfc763017935960c88d649a2b342468a818b030e35ba7cec3a314d53e660f2836506650d7e1a3835e9f2308e411f83329cfb058c1b5871c9a9f39f406780d71a9d39f669a80d31cf9361e49c8fa4836f06dc6c380c71a690036210800c9f1f39646c881911c313e366d981851c953b0e0648db29b37461c8c28d9a9b97178ca7c4d23886e372a0dbc0cf0192348a0d9c1b3036e02024fdc64f13f5372e0738ec29b7f47f42624cfd809612242468cfc9ad7372c6df81851ad53dce1a392c681df02fc0774f658262370a736c68128a539567368e9502fa392a6c6c3d102a23952521c7230cfa4cdc52140cb819636327abc66518b53d3620e8f4c9e83334c7df833a9e3b08946ea4d77808635da68fc0cb01a2347a774c02101693b3e079811e9d9339440c28db89d870cb49844c69809231a275bc2bd24153abe21692969d4b039c2624ea38a2e04a274fc8e502453a7636c8f989caf05449744e55836a020263ac36518e9387639187250af50ca60b183290dad386e13f94109bdf3b2c10f8ee69bdb070c07f4de7a36602d26efc6490aae481a6ebc5132331370609d91189b3f051c5b14d67845e51926a8cb630882407a6a6c22725e9351613f93629a830abc696c233042134ae2648d218dd630ba61bc30d1189242e1da90631216499c61b4d159c1a39540c28d7e9a1334240cb8181032635c2684c79302fe05f46ba49498fc625240be81831af11f8e68489490fc534266be8e09033e395a67ec3e3136924b6113822b1d4d24762748e4689df13bc48e892c99f31b24360905a99eb182c306808099e30da41e54cef80964644046893507c600b2673c24f19cb16543308648867f092c19f4ce384960e647cf4ce1a0564122008c04b0021337e21b91c88fbf008406142c7812a026c16347d980664a3a006c78f0fbe003221dc4230fb21282158c1c30562013c21d85b1101a45a449a92d499b305442a5494982fe252266bc07b21293356013802104c1334e0e5821499a31bb437486eb1651333606f8080999353145f74cc5888e19fc24b49798ada25e2661c04f046e0202201c2ff08050fce1f994d907f132de65b8d20997b07d490b836f0e3d32e625984ad010132de37c851f183e1c5c20a8fd093173abc4c5826704da35424c5c98b1a8132d61178cb382760eee1dd836298630eac6184cb1876227aa2cfc26d0b3e06f2654c07900fe0bea653ce5f1cda1a347394c31968a0e8c5c54c1f8df252cc38b49278c6a18b44934a7587620ecc5264a5d94822e2c527cb450742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dd4597801717c93abe09f8eaea22f039c81751159d4a05ea84cc259076a4262888c43708620f8a0eec1dd02e511560b992090daa11542af40918c92024431049d5895e12d443091550e3d220e1d58883073627521ffca35143a06f44fa8b7b09921bac2c8830307fd37ae3a494f086db3c542728dea86d70db41b55105a8b605ca25fcbdd0e2d12e625f84b90101440e0e282392275440611685caa08f1c9482350f781ce316a70bc9b317b5363e6c7819d1c2d43c6319863b0d55438e56583e5195632fc95386552565430e33c84a921860e2a870c677278143660738de6a1ab392472885c31c4d434e6bd82991c4d43360a694b4a193110421e86ac9ff710e47fd4d019596109c20d8d00a1874c8c24b4f838096014424a436b86d6020263ccf8318f126a691f89a8a07f012c81f50bb881e00b27f5c3451bd1384615a82ad0bb134f615482b50c910a6e1d183af14790a5e69e82970536366250fca1f1c22064c0cb8d7a9c23360c0ce8e10943f36ac72081911cd5252649c942e8fc725243f18a1f03123faa85ccc9902fa320a849c2d11415267e4cf9092a16f34cc69881931ab9267e4cf91b4a16b2fdc5d244458cd61112017c0ad005d1d0e85d87428ec310743b04fb5a65e50227adcf5b21f125260ab89489a9b04dc6a64c518d3e3ed2611c65118a10b6e10f82da9723308c5c84ecf825a3b3a629c437260d23e63068c52889f113c47c44e1818e1382858c66d222d00f621e803c935719844d545df8446177a3b0c0d30ec1147606c851c968f058c5a34aa98e4a2aa24dcc647137142b673b8e27030a3662855c3b3075628f2852ca2705a22a2a684cd091e6d121e2438492a1472604430509f8c72190c24e509d89560202832c6d90c1a1c627a2c23d03993cfe37c8f3f0e3218346498f44a08b1ae4a584f4591d2149a79fc6f90d7e14cc2934ef19e8a3cfc778502b81662e92814c44727ea124a812c4410e16153a7accf59237a3be272cca3905a22a7240bc42b0be50e8640b8e59172a0e845ac4e59902e2aba15fc3e515960afc15d845c9c4b0fbc5994d0fa042409426c42c38c5a18d41614cdb941e0b4453f4cd182c215ea27fc6eb0e5e411427f4093998a024a635c239082d314e0f38c7c8823014496784111c4930fe3358cd108a747cc34944178dca07d2049c4472382314c238403f8d1200fc83a8093029a4b7416790710d061494815902926b6153c2d6841717863ecc229845101860acc15e922502d230fc65343e187c2396470c81951d310f861f0817d0306393a61fccdb187e31aa66dcf61032a394261fc68d187e2ea2635ce4b032a3d625fec16d1f1d13561b483d0813b13bc94a4093a1f2427401f809d2146027484f809301ca427401f90750e461a246ec90710d062ff435c86c50b1610f49988c6b050609ec13f90770c92476496a84d5212531ae8c88c6b01692ff66ec86c520ea419466d8d0e89ab13544cfc18d031235ea049c09d17fa024c344809d133e2ff601f909f013a427483a86890b1647345fe8cdb2539428e049858b0a49135684984d509d23812850c1e10b7d427601f8cdb013a41d484e509f807e41d404e8cdb213a05ea4cfd065007e41d466d909d133d343e1648d0ea13b1a0c96c841701ba030c012845325c142560dc8524a127386474c819f1b2141de4f28846a0cb10f4832503781a2034c77a4d1f844e08847504c61a7de469463041b79a3e06da772c135027637a21f0ce11031239c204ec2cf007f00fc04e816d07c202740a68ee50a9e4d6c83b4ee587c200fc04e80fb029a044c7728c7b0a963fee21e84709dcb1bd42b5857d0a8a11c42268ffb100e239c0b343e19dca00fc04e80fb07c202542bb857124023e9c81b80c287c3027401f80fb029a044c0b186f50e461a2434185770ae228147d3854b20a22d8c2208c23092e0f84839497d92fa3a22843c9b5067541de21c84709d933b2474d409d8ae214942b8809c97fb3f2c7648fdb0d1a3e3204ec09d087a2ff4821c1530a952ff601f809d17fa05ac344843d0d06039c3918fb707a228148214ed38192033c6934bfd813a10f483b47ff862a029a26acdaf030a391a04ec689013a110438a8a051f4e336426a8fb70ffd135604e803f0e461a24220854b22463364843871517fa1cec26a83d10aae406226ac73b0dea1c3c3918107011e11040b39037070e135494e917d1da60f8424b5087813a110483bccd902f541062aa93c697fb1c541e544d58dea1c3c3918107206e0e1c8be93a509a9027683b91091f4e28146048bfd0aee111c1db873b1f6e4a7437a803f0e461a2404e849720ba1c4c21990411b192ff6843817a813b1c6404e815316c6125c515920117fa041a7c6cf8d1d29421e01f816b210e41da846c3c10e3100fe2b8803e9fa73a0c70c83471ced3cfe3468f3e807f1c8c3448525140a3e9c01f843d0a96336434181531fa63edc1e8904391860bec13d91c49fa700fc21e854b029a33640b8446b8392084201fc5251f6e11ac01f929d21f23e3c2238fa7140a054472b8b6327ea125a235c5251f6e1bd47d38a05007e1a2488384471fa60f0c17d866302e231ec2354fd3807e1a0c29286f5140a43e47db8fa70e4642348218f8f1fa6123406188470882008c9328fe4a11b00fc843ce5708e141fe09681371c6938ae223934a987f) (ReplayFast.packedGroup 6 0x289c03a80c303563ed20e4cda91c7e0614745415b81de05b4048826302b63ca47438d59027a033c0d7877f217a45320adc0ef02da00bc129908913421c9c0ad8d190cc60b348d58fdf093e1ca45f78c3f17d5056e01789a1174903be04881c902b603bc79441c982f600bc048913511de4a74590899e82b700bc4d0815b144e06ae1cd8ae882b705ec01789a1205500be048802f02b61574664415b8122056c743802f1cca05d496e817d1c71056e048802f035615740ad41ab812200bc2ae81aa81270bcc26a402f812633240488f2d005e024c0adca2707322dda077c4e51be100be0498d151fee03bc5d280b30cc609540bd802f01f600b2077c0931fee33240488da305c62e94059910f0cc605ec07d81672792026c24f904f059a0afc1de81c91e2d024e04893ad088603bc0ad8da306d211442ac86d523ee3e4c0b991a508a2156436a8173047a297c0b6811103c60714049866508e210fc84e409388a2229c8c4867f077a42fc049415b888603bc048815b1b4611949d68a5f06da0d6c32f9189090e05b423494b6890f024422180ef02b6297c1b684651b460d6c32f918902f651e496e84ab01763ed2234cc53253a4c3a1adca5f08a215649d68469296e134c36386d508a2044c0b6807d00f6052c23791f706b63f941e688c9077911a647483f500f21294247436d86da2ee20adcda308ca4eb47948e87097a139409e8df102b605b496e81131ab238e403e814b019e0fc40d790af0f0247dc862919719123c8a077c0911b4603bc1b4815b168e27121b6c565173103be04884510ab21afc6d18a5f04a203bc0f0836d18fa2094a0c40ef84a211442ac84d30d8e1afc3928469263e03bc38b836f06e205ec05791d1125e121c24a44bd9e3e138c794446981664eac960817a8887024422184510ab2134c33c87251b46275428d874101de46440bd42e38cba0bcca8383d121020dc41de92710cf6417c1718bdc8887411c1288a5e887717b40fd43ff947227d41d28a0287a71c7c38d86d924290db633090a0835740ac0bb4091812215ec95c84d31b4603bc0ba412b9d0a38dc0be8e6281df1b1c98f912706e2044a065c43f1d49024e17d83c6812315ec048817b01f633441b681570ac6155c0af92dd01260c4408880cb1b460da409580ef078e0b341e982bf04ee06ac1ff8b8316da2e2c5858b870ca61bac08e81a51a1e38c469780cf19690f4e58e865f133211b2077ccd102f6032c6d1836902220ef40778a2b1f3a0ba489f871e81df33441cf856302ae032c07781ab83562e2c2228b8683572fcc3e38a3881df3344392817b25ba032c1de8687073e158c0ab8da306d204440af80fb07a611c48e980ef08864c2c1ff8e2b16da2e2c5858b87016e06aa1e9c56302ae120423c84ab094a06dc6bb808104360f4c1ff8b6d171624cc5858b8709921bac33581a5185e14bc29590d087ff0e641ff8a3887a7183458e412b82560afe6188fad171504ae5088bf316bd032e0658cf11b45032e6d183bd05d61352049c09102f64b7407d8cd106da158c232811302560f4ca48809301963a1478a8d57136e033c0d784810f063c4c3f084290941032e67a8c311716032c585409399a205ec07d81132922368c03d807d0aae1c941de8687057e28ac1568d3d0126236c32f847923bd024e234809287f3117c90643d382ae0fe21b6c09106da0b845ba83d086db02440bd836d0222459466883d326860ef47e743d3877a44aa1b6c57b012205ec66881570ac64b7415f82cd05c20bcc9a183f91f42127c4be81c98e520724520911f09790afe0bd80fb0226052c1e8427d823a3d5a0d5c66b023a3ebc3bd81aa83932e2c1cb8afa81970ec422240918af607240b6808f02b609f40488da306d23e4c73e83330dca1b8c2a4830728b616741e98853108216c48c880cb1b7a390c6d684e9087635aa048c27d0392155c0b68cd102ae158c6d183f908ca52dc048868708ca29741de836c812302c4392845d057e024432244658d520e6c86b42bf81621c942329189133a2d0c1f487a3057e21841e346a995920e644f14091a32e1194474809126a50fe61fc888284fb155c392816d19a21aa413e86871b460da419983bd04fe0f1a13ec27d06d2368a354c0b319a2055c2b186a911072ee45098b5e8d5302cc66883f995ae0e5c5af43f787f20fdc03f92be897b2e1c57b937f153107262bd80e7090205b404787250aae155423f8479229249dc25e83e31246445c6f381c50392421c6cb86a91b46138c27291291ad237446fc8dc91bca032420f8dc08d531aa412b8cd1190a220c1de8df51e61248e8a49277090205b40598c9b22ca248c6dec4e309ca35a46e481851b79248e4918e439b9a13a47474923924636b672181851b5945264ea8da2a28f09fc6355141845e46e2719c13b025e38ca89fc241125e38ac17d51338d420bcc87b4fed895e12d47f64e7d9f2617a43648e7ca2570f1c5bac17b01f62dd2419c2f30cba20cc14691c704a207c2894c4ab094a2182891c43708dd12de25b8a8ea23f19ac6508b7aa2331a1c6734f9d93321c7a7a3ca0707362b3267acf9d17260e8c007444399ea44140f181e9133a02041f584070885324e2108f4686b71b1c36a8c9306b64eac4648cd69f3b0ec400744bd88a2297c4ce855509792dd60bd91cf050d28f67ce8a3c965f)) (q (ReplayFast.packedGroup 6 0x53a146c14f05162b2c1f2828d12b60e4c1a9c16b0bce2602146c28b0d7a1b1438b814f16ae0144026828d0b0224241a9428d8516053c028804b058a05bc146435389e2253a0a7c14f051615340a8835301d610f42c1862f15960f9436286bd007a1c645288dbf02de36f22a6d181029f0a2c1a980eb029e10f4430414f8516053c1a980eb1062371a1a9c54d06a5166e2718d108a9b06e4145428f844e1532146cd071a0630ec3b08c4c85170a2c36286bd051a1c6460d828f127616660258b90851f0a2c36286bd051a1c6460d828f06a72b2c1f2899721690a3e14586c50d7a0a3438c893b0882230c2a38944851b0a2c49d86c50d7a054c38a823f051a332c14780ed248200f45b18acb07ca16542cb865513510a3e1b4828d051e2b2c1f289971c7a42d2147c93b0e2a0a3466586bd02a60a2c362853d0a8a40fc96e828f02da0d4a147c28f0b310a361b4862f12760a2c11f815315960f9431f828d24b2265c21e8011007300e41df8fce851b0a2c571828b25261af449d823f02a61b1414780e5051a10f401e80110072256c2be899e8b332b2c2ca8ceb1a3630ec2cf8caa851b24ec14582e125260a3c94e8b9085170f441b4893b05162b2c1f28997087a0e4c073828d1c7a2182146c93b05162b2c1f289970726039c21e828d20863e24851428d92761c549208caf0b2e166429e92d31832340464e8d6b18c50a2e49d86c50c6e18bc35e859b185a1a9c38c8ccb0c820a3421e8ea5051519062cd86c50d7a30b438c893b159600dc2cb85990a7a4b4c6808c19248232bc64e805921a204bc96e8c808b3718bc49d8637051a10f461686a7222a24ec36286bd185a1c640a9862f051a18fc320853d0afa05d40bd9117051220cc11d8010851b30b436286bd0e3218bc3208dc9051a166c1454dc9927630b436286bd0e3237241b4928a9b9318bc320828923222e42616cc2d127536f656584e918c535ae565803700b204d48684c57826a04ec62b428b8c8218bc1458acb07ca16546b5493ba3020b140a58dc9058a36f436285950b2e1af438b893b04863f447f6804d00960d4a6e6c36908c936f66de8acb07ca265c4ad90b49b97145c093459b95960f94317859b047644ea6e4c369284d36f636286bd0e36163c36285950c5e165c35e87171276306c8768fd09b5b08f47d44da9847a05ca6cbd0c90aa135e6292802e943327f450b8a189aef10b49aa4d6b8caa43fc0de473180d601a439842699aba3ad41348eee97e31a645f84d699caa10a4a5f4d59931e0d146064d57826204ec70c4d3da1ea003a310c65920dd11de17c863d0c6a251423b86a5086e5402130c621205a0982685c7251fad181e3038dee9a13370c0c28d6c99a303a417d41f19dfa0a1c807901d03e104ae0958cd11ca6384a67cced719f23902678c07d00fe0dca668c1870302382a5a1d3ef1685322621584291e99307e811902690870a1c421828c92531bf47e289288a433bf4807849685af1be428f85cd0a42014460f82d698fb2d8c2904a4194822e02634c22318d131e683f8f6498a700cc01b8dfc981b0d247654285981a0a1471b83471d99311e769852f1a7530fe51782d1152530c68498a7a985f19cc1504297852e3bbc762829d1b39305e31a90ce981b0a141a283431c45202601689872941173635c86bf0a41143628690e88a572024577431d8a56173418e4bf5a67e3fd25f9c9dd13d2005c4ed4bdf826e04ec6e645398c024f9a250c429094242a429c4bd18a86150404046018c0240f25bacafb15720fbc5644b4391d2148a591c41326ad2c8611e81ec8a7310a429c4ac788624cca404cac7002e2ada337c94507910ebe10083af0cde164c17f86eb164220ac40487b309ee0d3a509c6eb14252c8633983af05fe44845ef4a5fa66a1c7a509c6ed142529066018017167527162c889c484eb1944168824904e9285e50b83ef13dd180e70284e91e85102e33f840b0c025172106c20d0c064f9a514c01716290fce9f883f294271b8459649d59c4a2fd24e2c3012315264e37094c2929b2e841f78b14924707ac60b48db875e343a3f6c7ed2805232633f93e6914f1b2438d488394524d72432c6f70db24842233c7e108cd2106379830310590ea61d48c791ef91d160218744906718dc4a6849c8fc318cc31d86a48f8f058c19b87a38d921c623bdc68d1ea51d6635f86c70e311d065e8936e8e530b946e58c0c8d533424777467b96461ec2304c085188d181e110822b1d8914be76980c71b2114ae21a92c91985027e12f809e864b264c2af4109821241020fac417064a07d2269c22b045a3bfa04dc09b1ffd12f64778d150dc5110e221835b032635e2247c22b0f41121e11e841688ef18243038080838b0714837408b810e022c693446988ee1a8434d93228887065c1ad436d84d61d64432435b9b5239a40c88e3e85c73bf496f883283570acc1de413985d64d0a085c1390215056e34d913281df039480c8c5a81233cec0c38e4e805f02440178acb199215ec2718d0a81232fdc017c02f012226846644091805e0244077905702ea05dc96e929d0fc503be01789a101de056c0b68ba5012244d496e815d0e4e111c0d584712382474ca3441ab8956030c4cf415b805e03bc0ac872702b60ed483186c90daa0cbc1e5415b812200bc4d080ef25ba056c0ae81590226) (q (ReplayFast.packedGroup 6 0x58c0b888a504c224ea433c23318751fb63f694488fcb15240ba467b9f1e0bcc83a87231fee026c9ba867b28521214519479b81be030c246802324c91e660be8e5c8b8f0ee41db83c3009a012c0278bf90b8e2e1444e861911e9171e1df83b9076e0f0c1cf87990b8e1e6c1cb8399118e21b48968acb129a245a3cdcbf90b8e247c487804b009a01ac1cc886d1596245c68e85e31d91171e5fc82cd0b8e1f943cd8017117d1f9600b89be8f37093418186f1040219c44c9879d0f36431c7c0834f1ede013c025941b032236122e3c3970732171c44a8867225a2b2c45d803f11c222a22e3c399072e1bd438083030096093444386f11296080433889930f3a1e6c86390151f020d3c2e38f6f0262176c11783630e321ef40b187671c7a1f940be8d64910f2fe44718887225a2b2c4a689ba8f3301341e1804b12f9195e621908c84e3195c8bf879904e1264e1e583d1073e43ba4a7c04d1a911f9e0dc82e48f6f12a432d844b24861edc4f287e70ae63d8a4a6c5e5007d18b601f912c88770e7c884435f98b22d6c514809317461d4c5cc41fb8dc210ec4d84093962a07ec5ad8303129a31345cf83b11732253c3578ad3240628340dd809283f731345cf8b1507621bb45cc894f18ae07ec16682eb05f20bdc53e84b106be45644c98563174221a44cd435f973231345cf8b15141a09241d88859200230bc05b87f5172d07ee6268b9f173212c41af8a7d0ce631345cf8c5b0cb22e6c62b8a0d0cae2c541d886ed0d5a176c3168ba1132640cc1cd8ad3060a07ea316c5db173231345cf8b150762253c0dd85fd0b162e742b18d4686bf31345cf8c5b0cb218b462b8a0d162a0ec489a83b521320d7c8c8826898b72e6462690ed173d315e5cc8c4d12da2e7a626cb15129e313456986af18ae2d6a626cc4d16b631664a78c5793422e5a626cb150b3621547c0872d17320dd44a6911322862832514ca29174119be2a085430cdd30ee9058c8e9867058c37c8369224e1c642a18bdc88b3117c22c8648985b0e641984c1b846a4f5a575c3cb14560f421f0caeb07c12fde5fb8c0098333fdc0b84bf78aca2f325f8cf3b1d1a06247204a3d947e28f25efc4c10c8223bc4b7811112892efe267820f0a5d16661d98598966f2df45478017166d2ef65358aae91070ed482b906324ce05640ae90bb186d100e17f888308052e46373900c96f3051438d4b6b8df2261c4194affa0762bfa31bc6f30c6d297e52f83d089a3176c2f184d0942f285c4fe4a7b86a2228a535ca7b002e29aa5abc11d21a92bf66fd8390903f530440f4aeb8176267a565c2f307a127564ea8b7894c304040d48ffd011129461df8f7894871a1c036405980b2342a34bc0590d2d28ce02c8bf08a1b016428640ef80b203ba0fac05903e911a602c84688653016419443f980b20fe20adc05902b5279602c90c2935b016480c49ab80b243da4d4c059208d265e02c90d892f7016483b496180b22daa4adc05920e5252602c8a4292170164485493b80b2377a484c05913c90ac602c82b091e3016462d48e780b230ca0a2c059028921be02c886e88bb016422e487780b221da461c05922d116ee02c85ba91830164991447380b211ca42dc05910b522f602c90ea914f016481c48a580b24cda44dc05929490c8602c8320908f0164995483380b2239a155c0590555041e02c8106856f016415b482180b24a6a197c059065d1d8602c92fa8e83016492a473180b2478a36bc05911351b4602c91c48d8b01648be46bd80b246ca35bc059108d03f602c80fc8d5701647f8464980b21922352c0590dad1a0632792308cab2084349464186ca0d9c4e3463f86ca0d9c65c46378b261adc3dc462f81b24f8a2cbc597151d186610090ac8bcf18d431e86a48b3f04741008e228b370ec492344f989f221622ccc3b114c1165e6008b3707de2df22cacab704022baa2c0c72d2155156636088a68a9b1d0424a444382ae110a192c32520b114be7c1894889e32a1c45e44e18e4a26aa213c35118f10286050852e87070c0c1c142c580fa0b120a7c131029d104609f8bde87b704f471942798d7e0f6a106c6810419071613c81c48087010c27043938b9a32da1afcec714650d4e3648410867f19fc81842c580fe3542145c657067d053e110835e80b3053c02c806b00ce0d4c2a9839280b30a2c02c82c502a20d4c0a78bbe858b0b145fb835300b22b2c1f28afc86db03441b643538372016602c814f1b450166278805906a618dc028863f009615f424e435386a612ec2134353829e1cc4028804f15961b1431b83530a9a319c2718cbb192d153656584e31a1913c68598058884f01440a7873116ae253c027859712ce25842968cba80b313c41458393084e18bc31b86a7051a10f44a2814d114a230402c442795960f94317906d0afa18fc3688559029e109a278c14f0b2e1654309862f072648ac876428b851618dc31786a515960f944cb814f17ee109e2138fd485170e4c0a7922b0515109e0a78595177a2e9a1c9c59b15950d4e5ab814f0e62014402685950b2e25ec4d689bb0c32316202ccacb006e327468d8cbf21c6016462b84270f0e23c2146c0ed087a26ba145c14f0c6e165431785970d56184a0a7c63f029e2b2c1f283930c5e0a34145858306a611bc4ad4353851a0a2c1c9858306a6053a1c9c28d0b32) (ReplayFast.packedGroup 6 0x3be42408ef5057618ec30881af2a1e1e0a15dc41d1fc5049e0938ef9031a060c6ce8e5f035a04047fe8aea824f049c0d681819ffa0f42093c62b0c2200a401080f90202397c0bf81811b3a3bbc31d849109023bd42508127199e01f403a80c3057622dc86f44a19dee13b42b68277094118ae438862a8c77035c2408ef48c57051c77c81830352397a308c12f026a38b48d88de28bd323c432c936487eb3f1c9518a4687db229c31d83ed04a620940f0802b20ba02cc25283f520350fb605986630bb2094c8c989b90bd2057401683ed08dd17a668c80b320223dda2ecc30d02b23dd22c6c24905a242c2235c67f2076192452c846a89871a8c2c744c18a7a1be42c68cfb0d7e2d4c38f85d90d5a130426188608bb314f42c6871f047e1be467d86bf16a60dc44e385d88b1b15b430785e90c2206cc29e858c8bd314f42b6894e8bb348e438f455b8ab649bc38e45c78a06132c280853d0926111c5d245a788e247048e988b68b3f3efc0e18aa728b9164e22085e9010109866cc83471af5026e13086f5293e026a2b7c563059d026e1dc826101361d4c54545558a7a155204dc5c700c6026c13085e50ade14a401f8753059e2f245f58563198e2a7c3fd859117cd15be1cf8063013609841df85e50dea44b438d86d90ea62f245748be7198e1bcc1cb89c48aab15bc2c44551823a2e42130c261078615448d894990fc9154613083bf0786154463b8aeb133d15462bb82618136018c2a883990aaa09841e184031b45155604d806305e6005c51745518bca0ee41e18e890aa228ac733817d1c76037c06180210251154674493b71cce15244be44f1872e0e644e64261802e2a3a04dc4350786098404d8b3084c309846d1800f0786100a23ac7311db5098621a85c7077e0ee41e18261001e100c598426185e60be417b8261166110d62bb8910880717942b8838080c70edc1e180631616026c5878b090ad61624a4c803e870300fc2c4409b896215c42c540638702026c03183bf07720edc1cf87530bca1bd45c3803f0e361c7c36c85db007e2db4379811d099229cc5648b830c9e0bfc2c884031236206c5c287ef11be41d42d0856309c613ea1c0c09b00c61bd42e383bf076e058c896871904820e041788bd110d200fc5c3438180c61d4c03183bf0dea058c38c809b0772090417d912d0bca3e9a04dc0630dea171c1df83b907860bcc17c82f70ff6098404d8163225a1b9438c814d17b909864348a5f12c9026e17985c700c61fec2db83b707860ee41df809b170a3ef417b82f9070210d48d885e504c110d617c80630b8e0efc38f8bdd0dea1c6c1e18711078617943f2438197a243e4130cac904c20e6c17f86f10b26273c4ff87b9099244743d942619d5209840e989cf0b3e27fa130c9f716de0474711409ba6d60bdc17c82f30cee17f49f3838126321ec45b1814d004621ac05a85771831018e1df83b9076e0f0c39180630cee0bcc1308b8520ea1bec3cd84352852176423a84850aee28cc04d8f8f19aa04a223ac6fb0cee176483a879b29c6145c33d44358f62179401390750df619dc3cd81290aee19ea1edc1110dc9098603182f907720f0c130921b0ae20f8487c858884c30b942f285c11f7a018c17983bf07720edc1e18a73040219c473b8ecb06aa098412489930f3a40543d687031dba43e48568e2714561e62130c9ff13ba04742788e26814f15241f04063877e0ee41db83c3059a018c7de8b85014e0984378831d040229e453b85e30c9e19a434888230b12200c81a431d9cee3b7c0c1818d1cba2bac6cc4261859a2e1c1728a730c9e1fb2053c5e5076e0f0c1dc83bf00c63ef40538ca90ae2335c09385511fa60f6c1308a2b253a12042468ccd1ad20cd46be821b12664342130c2611709029e2b883c3076e0ee41df80631f7a1ce41788b850e4617940538a2b018621bc24680210cc204a43098fd321aa04740be8a6f04023972053cb8504c221c40938549025201f40148d1d260a029c7b64261a15a080453940a7a1b62f642e182011e121c0c53c406387860edc1dc83bf20ea19f437d879b00c618aca1487b1004e3a8c7c7949f1fed018e1e183b707720efc05386fb0cfa41d43cd80631952335c130831d0f620a9c01381231f1e01647fb431d8df619f483a85d91b9615c4232897c84c34d7c37d867d20ea197c2d38c5104c217646e586da84c31bec83a87230f62072c01386a502463e3c2aa8ff680c709041dc86fb0cfa41d43cd82f100c6198434e942d125e2232031c3c3076e0ee41df80a70df619f483a879b0e46018c130831d086a4d7c23a86d710da12144d6486da0ea1b6c8d892f91d451b6e4be853b215a0d1c70f831515851b5e3918557890a230a23ac0b308e211b42d893f684c30ee403186fb0cfa41d49ba85d90772482c12887230c92009c1db83c3189609849ef858f16bd09869e6855702e9018e33e90750e46018c9ba825108ea1922053c6fb0cfa41d43cd872302c6219ca1485d9086a4d7c13083330dae05cc8d88307014e198436d40a784c20ccc8d886fb10ce50a433e8241062241d43cd8c3512fa14ec85683471af6387c698826d010a029a36dc5bf07ae21b2130c86728521bec33e85d9086a4d7c12090750f3607ac36d85ab186a1bec33e90750e4609840b186fb0e460ca407e91b1274a21b64a48f8e84c3)))) (q (q (ReplayFast.packedGroup 6 0x457c220903b046e1bfc33f94530a7a3ecc29f915d197202042498495182618cc05f88af24161afc2df45a781ce02d2250c447094113de427931286d7058c4da86a483bb008c4da836b03b9139e20a904a8943198c3244475a36205e21fac39913b50f9e1f382e511a22bba1f3c2e515de1c944758acf157e2c0c1d583e7151e19ac14589e927122b6a1f8c3030dda11ea1f3c4510fea19e446090ec86f704ec06a845686131a1c637421d9d0639840c18f0e8427160451e41d9812e21da09ac4750a2243e2054c37b0e550286182907a811718c43db857a80730c2419b401f8b1e162c35592ec803b369c00f8d91003a05ac0508da1009a0f0450f401d803e364400e81691b06022c69380a11b42013c6cc803906220cac1098d94807338f400ecd27003e36440508da1009e36640268d7b003a01a46b6812d007236540ec80a903da1e7c131821d026902a60268d7b009e36646b680391b2a007c6c880a11b420074034831111261dac3ae83e703de098c054821d81a208721f3cd6d009a35ec18888930ed6013c6cc80391b2a02846d0812d003e36440288db10a2a16c46dc82230842322c10ec3c500a900e61368c28803f06b401c801f1c7a05ea09ac0511b62013c6cc85150b6236e411184211ba9007e01c81351b2a01a400e81ed0166139c0ec801f00d60fc209ac039009a35ec09780511b62013c6cc806700d200d410e81351b5e0f9c71e8d6d18521284131876b1a461f146d943e7809e366401c804d1af6349c1368c2909cd04d62748d6d1c7a00e60278d99009a35ec0338069026a35b401c8ed301aa3b0c02a83f51b2a30a413183e687eb019c034827f07cf348c0ecc4e91b5d00e6188804d1af604d46b688930ed61f6c3ae8767006604bc0d680511b62013c6cc801f0a2a31a46dc81d91b2a13dc3a791a51b5e0f5401c859d07cd00e60278d99043e01540508da100a236c400e806903de45d41318d2707ea00e49b087151b6913de0288db1003e106c30841d9862201346bd81351ada224c3b5878b006604bc0288db1009e366403380690a2a08740e0889103b21f142e58d270b3a36cc20d933d1b5d04d618880a11b42013c6cc832b1b2a04d427b8d2704da22443c4875b015113de02681ad17f904d60d68ed302da042e0268f8e8143013c0268d7b04c213dc31580a1021635b2050c04d1af602840b7816d1b2205f46c140a19a4e00c427b80511b62007c2d380a10c76108420d8db91b5e46949778d950b3a04d231dc62b009e01341308d99044235ec0988515258d169e31584f7009e01341308d7b026205a46c180f7023e1de43e18fd90b4d18ae3158d6d062e369a315c3111c79169e0c98055078636aa27bc04d1af601446d8806700d613b427984f71b6a36dc4e0804d1af601446d884f31b6a13b402782611b320884098806700d6169c3e0854f0e020d82308d1a51b5d169e0288db11b66013c026826110be35ec27b8db709e636d46cc822102621f146c8857f120d139e71e8d6c826b013c6cc821d009a35ec0988261026a35b471e831125661e1c3de835c826b0c64085c7731d9d00e610d810b043e368402a843f01da00e2085c41f1b2204d405080310a2a08842e5874f0ed642f42738daf0b4e365418c810b000a02922d3c23d0b62469401591a31ba915ce11083471015128618d8892857710a409f8754824f19e493b4055824e39fc31d8e2d008a15cc72f8fdd032606547778ef907823b9c098805502de354c01884811dea40dc25082bb0eb61b2c6b38607125a3bec15e81c3081112862b98e5f024e39fc02a816f1aa6021c2504055824e39fc31d85731fba38b472f81931dde0f0477380f71bc601546a9929d1dda0af418b8ec50c0e310202acde3024e39fc31d85731c5a397c0c98eef07823b9c07b8eed062e32343b585a7036201548ed45a7824e39fc31d85731fba38b472f81931dde0f0477381951df20d1c76282bd0902482c77a90371d4e0aec8d640559bc6049c73f863b0ae63f747168e5f03263bbc1e08ee71dda32343b5875d01ba012c10d8607125a08bc02a8081057a3bec13192b70bf6121a2b9c1271cfe18ec71685731df2067c6ce862b1bc618440d08eef0782012c272905b1dee054421c86910aa63cfc6c64573824e39fc0b58d531dda18ec71681691bc615cc2408d9d033a02140638fc31dce32343b5875d014915ce0938e7f0362184433d8ef702d2416c21c85530d2206d40b58d530c7638b46f1812d0d3a3bcc6678ef5083a15cc6ce819d00863f0c10d8fb10c0d15ce025925710c215cc1e48ba50b4e0ed468a467b824e39fc0b4867a8d3b049c73f81691bc6139477b85070d23049c73f86111cae416a33ec31725e6323233dc4e51bc518ee31d91b11bc606b44008ee71dda01bc72f80f522e219ec2858ef70ede1fe428b8ef3083e13b43088137154519ee02691b10c76050c6f181ad10023b9c776806f1cbe03d43b687c3024600a401086e322e20c5c09b86111df206646ce80dd0186299c15e88830c0e2dd41b1463b87923bbc776806f1cbe050c308812322e2040c082838d0c7624a415f463b8286048c01391711dde0ddc8d88de302c618ec753831b15620ec49718ad08c77058c11d8cff0db20dca308c1b90c2118ae0ca81691cbd18460938e7e894340dc0524127835a049c7ed8e2d0312) (ReplayFast.packedGroup 6 0x3f408940e181c225ea412c3ab0515173e36c86f7169e31b467d93e120960dbc97585ce904706ec356858f05f20bdc0b3424b8732092c138481b8372100a404c4af009d1c7638e83ec900315b400847fb8dc22a6a008c41500211fd6214842d1e910dae17c872e8027004c1b541dd802607722c9c0130b25195e009865687db004c1f6466f802619ba3f7c01318651fb60098b6a8c83004c320463f802618fa3f1c01311051f6e0098bde851b004c1464477802611da3dcc0131c5d1ede0098d788a73004c29c4601802618023d7c01317a11eb60098808864b004c19244bd802612f23cfc013286512fe00984be805f004c01744b9802612e222ac01308a91e6e00993c88f33004c48547798026361a0d9c01303651dce0098d8c8377004c0dd47718026310a3b7c01312251cfe0098896807b004c01e4739802620c2398c01317d91cbe0098bdc8dbb004c36e471d80262572388c0130ff51bee00988ce8de3004c42946e380262f0236dc013176d1b5e0098b468d63004c58e469d80262b72341c013155119ee00994228c87004c4e3462b80264ce212ac01304a9184600989b48bfb004c4d744e1802613822e4c0132595171e00989a68523004c148458d802626822b9c01313391366009899888fb004c4c84453802641aa21dc01313110e0e0098986865b004c4c14323802625c214ac01305290a66009896482cf004c434409380262562040c013105d01ae009895280d3004c4a2406780262502032c013127101460098934805b004c016404f80260202026c01310c1012e328858c803b067470740198312362a009c167002601a403381b90032013c025804d00a21844160879312860b840ab83ab1116426c3e6885d0039014600980690032024c375806500ce06e41cf806b1286245c08e83ef06062a3c2e389bb0646215c42a90c71f020d34542835114a6222a00ec01901261bac03287328027012c00e8069009e004c24f801900ca024c375864f04460b3416083b500a219ac3978859102648c42ed9367045a21543a4829300ce06e4026899f0afa245414c8185183a4354a788b84844719ac229416780d2014402583b502ce17247d240698446055c03381b900d1088e1c1864f0026127c00c866b00ca024c375906110b2204c3498067065a415411188a88707019c00984a70962258a196c0190e5a0ef4033862b0ad2019403381b90032012c026888503910a66097813d1c99088e025801d01260194033801300a2013c02690d305323b7c76c857d09e63b72049c09300ce004c253835e82cf004c027804b076a096423f82ca80d7004c258806680cb00642b2856300ca019e4c089070032024c4b985651b46019c4ca845102ce058449b83ab064621547c0815700d6013c02583f1070622b412386871385059e00c809312e615946d18067132a30242648907226e0bfc46c8369263e157a085c1cf0b49024e02680930096223c0dc899e812715b4447406b932a21fc49e832280d3012c08540678cfe0144027913880cb004c253801912ae17f4049401b82da53f200cc06500ce06e4028801b0032012c026857115f223cc1db81670fc5019e4b58013094e01964d28051009623cc4c04041826215ca009c6430082004c7c185691309004e009847c8083004c23e8013009601340dc899f008215a44c64041809601340dc8f8f133e3f3c00d801900820ed42b481668083190c026804b03723e34032805100d201049c48cc505f6163c02a83d115b21a347644041809a012c0dc804f215a0074020829911410106025804d03723f3c3278115133e158c5bd885910263e3402790ad00aa13641df82230856012c00e80cd009e0104026886311fa1fa48028fd28027190c028804b092a1ac4009806700ca012c026806900d615dc2bc832d143e026c1dc8055009e012c0268973120e22b408e90d280271ac41db869d0dae004c5fc899480270edc009843b009e442a009c3b7122e2fe4034806b0d3a2264341873f0dea186c009443b8cf610ec1d68916887719ec1cf8bf900d201ac21d861b075a004e5fc804f0096247c009890e8cf70e7c33d869d0daf3e0c2bb88a88d3b1724493889a8cf72fe4028804f00960134034806b0cf61b5c380861b0d3a22cc00e819d21a91a760348bf900d61b5c380861b0cf61a7236bc67b073e1b5c88488be8daf0e9c1cf9109128d1a7634e83a712851a761cf83a70d391ac62b88f828d3b2fe4027804b113a2e14009c5e300251a4616880548cf70e7c028804b1f7519263b8878f2386047a321cbff00a2012c9b7845112ad18ee1cb83e68c5724c4481919511511846027804b2a0917f6028804d269a511c914892b12ce0fbc47e45c78dee39b22dfd03b0af514fe1da83c324ae3bf4807849889571bc4652449389961c9437c8c8688d705dc6dd817a85731b8491689b080231bfc33f903b22be514c11b8441002214fc2df8cb9010243cc24980df21e1004615c86b1028e457c9b4867f22be40ec11b82b90d62051c387846b0022427c09a446b8926190c45e42b9a2be110481d82370dfe19fca2982b926d202042fe85050b8e12ac0089333133d0ae628284cf0d9a40ec37f867f28a601d40a981510572124c24a86331272083c35b42b98f5e457c8aa86cd0d7e457c81d867f285a326c223865f093a192415c846a8b7f)) (q (ReplayFast.packedGroup 6 0x43140528e3b1e5604cc00f81b91b462a8c27180731e41004e0148013033100a60098f21005210cc79283d5087a3c9c20c801f02d2399c276816f1ab6021c20092e68053007c0b48e6700263c8401b84ed014a38ec0228ced02de356c0ca8f2d0b76050c1878f01013a4b940988eb10eb61b2c049822b00a9004e00f80a51c7601840b48e67002615fc410401399da007c030843902d205240528e3b219a1c1444a889d02de1404009802907b24f7c2af81630652256c39f828709de289a009c16f08724fbca128c610db2419497f88e70c5611340094061814a0184193cf2d003e226c71d428382d2007a13cc1691ccd018600f81691cce053c6ad80a51c763cac27681910326369c78d856d003e09e401880a51c7604cc0228aa307860f043fc8481206e0ac403042798852136a0a7c16f003d050e212841b1e56141c792401f9d12007c73380a502fa38ea039cf2b014a38ec27684f302863c9200fc01f1e5613340528e3b1d1204bc02280fb02da356c01880cf030e25f478d848114563c9c02a842906f63c048e78eb109de3c7200fce89014a38ec288801f1e4210e426682790afa3c9c74480f9029a029471d812f008a33b40b680fb100e356c235803106220a0c3a1854f1e020ac43808073204a225c9048f2f1f7e10ac76887550f86053a039c439029a153c0b180a51c7633b44ad8329232e3ac4792841d00e50a0e26680fb014a14242b38833240225f200fce89014a38ec29384cd04f215f47938423006e3a2407c80a51c7604bc0228ced1ab605dc23580fb02c6061c4be8f1b145601541bd8f01064e007c8e78f2f09de08b46ea42799b46053426680a51c763a24097804519da14cc79380d704f21afc36385010a9631ec20c843308823c847928f2f0e3200dc1ea82831d6208a43ea8f3884f3368c67682791e021d84386832e84f33a242998f2701ae368c0a680a51c7604bc0228279112a1c2c20c84391e5e3c8411780370fd109e62998f27029a029471d8e89025e011413c854b18f610cc2208f211e4a3cbc01b822f113109e674485331e4e035c6d1814d099a029471d812f008a33b4283854102fa3c94733841d02da356c235803102c6115c4ad82791dd914ce6d18277029a13340528e3b1d1204bc676843d0a96225428085331e021f7c9ef80fb0a211f7e0a6831102c60ca401e8055125a03541dd45338ec20cba293c16d0a2305f473344cd814a38ec74481891e5907763d786f9208a149c47384cd03ba0e0a141c761239d066679584e31e41029645e80a51e5503e606b80f91e4d050e7b18533232e49b446440a5a3624aec05240f981aa033c0648eed1ab6369c2538282814b05d445f81b9028633b405285110a0a4304014810301f206646f984e91e411ae678d83c91e4a08fc39f8f911fce024c9348f011e5e3b4487d83431575066621c93ef190e154a052c0a52475041611e90fa814b2fec73380a51e5a04140cc80dd0fbe3d6c285c919199106660cc8da6814b21c4052850b061e356a285c8a902de22ca26dc4811e4d029679588a9014a356c0b788ba814b142c79580a51e4a145c45792dd00623c04795813f296e221c24682b109b6369a052c6b91cce021c018850b1e023cac45b890d0eb6029245bc50b23620ac4a5b46b980de22a2285c8a922e222a42858f2b19da051435c8143257a13946f980f9065d22a645b9235118e3c9424688c71e4a233c79588af1d1222dc454851525ba2302467c8c71e4a4b347338e8902fe12346d348c790e222dc96e8f2b083e3a2402488b7115248d4460cdf300663a24795813d296e4344158cf01044e0ac245fcf2b117b46c445dc4e51be50ac61588eb0916722cc6f948b7a36237cc28588b389ca3caa457c42908f23c9a410c1951e590a0e8c88ced04f709ec1418820914f120479648a1868e3adc76842b19e0233b4110822b045e3b4477682b11e5d221e024851501ef1234792409d826201141138035039e05a40b78e671ab603dc18780410e9e3b4485e888701390c3e06980c7114d0a3e0968045039e020402a816b044a356c27780d11ba901ce01a843911423a244548ced008a01cc0a6854f0e0205f473380fb0e86044c7808311051d09e680f897c80e737cc21c88a11d1204bc02281cf115233b4456815325da153c79782790e1a1c4c03992ff0d4a1dac0c3817d11263c6c7338311070e0c3a456cdf3039e3c0487d91ad184d22a606b80c9114f3c9c452c4811b4d22862bf8cd8913b3cb444dc169032a399a44cc0d7083a1fa2408c365288a05ca2f4d0bd1021024e11c80928b0710f42c18cd8824f118421b80e7024e17a493b42b1a34a00a415848978dee1bfc2a74895a606152a447c08d11fd222e1208452910f08cc0494885855e4d0a441d1b102de1e4a1adc35b0cdf19bc0cc81951ae919be6bf819f1c19173e2e783b1075a2a722e7ca6307662d1218cc6f902c60da4337871a80bf31b42fc83690b9d001e022822706321f64449805f0ed6001c61e487f9a62349c0c28d3a90ef12ec356486d802e2b02435c301072e376a434c56d100248ca025c67f0095218e16888da90c3097c0ae838e870b0e1419145618996158400940638ae241c403190ec90bf29cc53681b926f229c2128c2512819214e33f94548b9b173423c8888906315ec28b936e905f17fc21f93c281fb) (q (ReplayFast.packedGroup 6 0x6c40048013000e06e41e283c305c2031c069800907862cac364910681a7423c7dc8b0b072e29341d38f0501a63b5c09191b1044203c48ed8df6818f00240dc83c502c604646d140098012031c1e181b901d241e407ac3ed174903a600480c70073004c00381b9007203a2063c3c5018e052447740e9800e06e455c4039873627d2004c0090026001c0dc83c5078600e407482e116160e644fa40e98622004c433821301a703a47828e411dae0114098822106ba1ef43e187670f0e32346fb814902de05a46ae88911d6a08e4069804f05f6106425787851e6d00e60048013000e06e407483c5078648dc01c816f02d211941708581216e3c14069ce6b010e390467b8263032a287c79d80c310de008c1408d2d1d6a1ffc76b4039800e004c91b81b9078a0f0c06982e100723c146fb831701c30fd455840d3a46e16047828df7062e2ae2063c163078a0f0c933913503fe21441828c7502e6334423b906e80730eac4f6839b156100260dc80130012001c1e28b0b00720e5c55c409d8cc60144891905c80130f0c0394007800e46c40b480e9078a0f0c0048a1f055e4ad46a0408189b21dbc38f40099ab233e2003c0d3078a0f0c070800911de499c03980131e0a41fc7208cf9054e34b415780db071e36ac75a816b1aba4ef4063800680e701bc04e400981ea00240d8832d05ce038406980e9078a0f0c0098f05026e0c5c07b807307ce00e47208081191a0ce43b685fb0f863cf4117836280e73c1467b860b0db201cc09a843916c602042cf85bc81ef0f14009800905ce0b840dc86e508c903d60dc8276801303841e283c31e0a004c07080d303720f141e1800901f20c5c564400981a60c5c09b800901c206e41e180f7020603d49058d2d1d6a009c0df822721823904646876b0eda1e2c3e191e506c6098c1f78c8481eb0c5c09b8ed701020884100806f22e239ac07a876d0f860d8c1f78afe8207423c7dc8ed704022bd207bc0e1078a0f0c07c400981c2034c1e283c301ee004c00480f990ce00e4040400990be0f141e1801707320c5c07c8eb5044e35343de87670f0e002495040f9a4163b5c1a3898f00de45c47bf8a5481ef03841e283c31e09038607483c50786038407b80f9002604cc03790c10042040c061838d1d9639846d08377053a217a099c3c3078a038407b80f90265046637a8119187104ce6068e3481f334b47dc9267211e0a6c51e40f7802603841e280f7007203e207bc2e101c2034c1e280f706363aac06d93631d96009c1a490c11c69046639f871881ef0f1407b80f99c6a0d2476582af033a3682070c0d3078a0f0c1a280e105c2004c18b80f701f223bc933905721ba4d8c0b58cb1020b387c1368d3081f30f1407080d300260c5c0dc80f90fe21b2419b83a3159103e60dc82be81ef01bc8b8803920ae299c1d883a315a1038606980e1062e004a070c343068a0f141e180e111de499c53a8d2d075a296c8b3806f1c4d03861d183ad10bd034e06980e1078a0d0c6f440d39bba0f0c6fb801301a601bc6e2837707860a9c1c783ad032e217c1578d6c81c30f0c6fb40dba4160b8493540d3878637dc6e183c51fd502961d983ad16b102060408e40813b0e3418690c081271b543648c7d118900e68d88039218102061a38ed680e7182c38f406181660a1c6258537086e0a52021c48301c100a62208cc2802700a47958013117500a600f80291d1203e40528e3b002637cc0968033008a25f40be81871cce3c6c5158055008643440148e89014a38ec0308f2703123cb44be841d01ed010e10f82251da23adc75840298372007e00f8f27014a004c014897d0086036c0bd4043814a38ec74481871e3625f40be8e67145601540c48f2d002637cc09680330176123415e8f251da2087c3e2878318e100a60a8801f1e4e004c6f984e91e4210e466c8553008600a406980d9019a356c7768da7065a4a72021c43902a20294a4b80dd009e013479f4029802637cc2748f210872336427681510aa6007c79380a51c7603cc096803325ee3c9420e80431d9e202c3bb80290561010e00f8f2725ee3c9420e80131be613a4790843902a222542a980a51c7601cc0b58d5b00863ac414788ac8087107421c80a51c76004c6f9812d00660114049805500863c6c1d683450a3a3c0438a8f2e80870f040528e3b002637cc0968f01056222840218da680e7007c7938f25083a054400980a51c76399c0bc819101c6172402686b91b4e3c0445688a11d6100a60528e3b002637cc0968033008a020438a80551e5e03642159100803f007c0148e66803f01840398f2102d6356c00f820508be10f40758151009e086c0528e3b002637cc0968033013a369ca4b80c7033a4c042838f1b0eb63c941e087692372224c0828f2e813b029471d8ced0902495c2418f2d1212068478d4073802613a46f940619d12029471d897d0312229a00fc01f0b061204052897c803f3cb40528e3b0b0606247444013803e09e40098f270053029471d8195032222947964013803e004c06e8da70506399c05281911c75004e01482831cce127c009801f00c215fc0b78c7b1ab63c84238808701a6108c973835f217a007c0b78d5b006205240528e3b008a04640c9874f1e36086c1e183c1009e015422084d280c302941934029829e3cac2148d5b01a60a0c73392e50eb6) (ReplayFast.packedGroup 6 0x65e158880881f70ac418281630c8e097c129825d0706065c076821f08ee013c0f7911102e60cec01683bf01f6446a0cbc2b10c6a18f415e829d060a0ac431a863d04ba0af412f807706ca05cc472819700590af621f86a6847705a4482823b066d065e02781e9032e113a158c367022223ba00dc43d060a006c19b8153067608ec14ec4b5009d006e182814d053a006c3988305029a0a741588dfb048636a2158c305072205a4408429d843e1dba00dc01b060a1c2c6fd82b10721006e0a68163007a0c1414e8f7504a6006a14ec2bd053a0ac4892429d860a10f40b1825f07120c8c14e85830976169c0bb42bda2360ac60b48142853b05342a986db0a95087e11f8c7283e31cbc356419b845a087c77040e98cde06840d1819b1add038e93381f0812708445538c6e802300441298093019605ac1c7839107821562065c1b91b45024e00880cb02a2038c12985d9037205ac76d8391221a024c29240cb8022094c065816b0721032e00880cb078205ac7bb40cb83721b0400883050d92094c0b59057071e4a7432b871907da0a44065823d17e90046158801108d6094c1439097057a00440a882b1067a53f477e80e9036a2e22074c039002203a414e81b504a653f48349051024a14fc1c8429d856200440dc846a838f05847cd401184a6425c1438011038e0a7484b828700221d2c0bd4011858a00442c242c581d2094c8348559072206ce0b08ba4802303a4008871f050e425c12981b3057b071c14ec3c11ef106ce07480110e3e03a414e825329fa425c14381c704a60e448018589072600ba008d097050e08f421f825329fa185c14e9069201e0ac48d08f79002206cc99940118b12004401742b181d21354074931b02d24e820efc22b04423b020e1caf116760d5460140e984a603a43648f7920c60e4415894fd20d2403c77e83d124ae06e429f8ac7093906563908bf6820f38147278f0f184a3b7a074c25329fa425c1438efd020e0cf42e9861301d20af48d881c31ec239440ca8e7283870af41589494820f0af414e81df050d03a612994fd1dfa425c14387270bb60b142e985d1067a070c0b193a11066041c1ef80e883bf4e840ef8833022205a40ae8383244a1eda162c25329fa425c16242bd84a653f484b82871dfa0ac4477833d0ba6184c15e85d905c643040098e5100aa3c447708c251c0d0b8e14390971dfa094ca7e82b111de0cf42e982c5857a06e439442bd87a20ac6143909704a6471c0e38f7907220ac41e0817a8563502c0a58372853b3bf41db829c855f01bc8d8817a853b5324595429b8296509a147c65b087211042334069829a01a422082f70ede0be45b1854c850715941af41bb846206ec04083d0846306ec260837106de08c432192ed0b1d09e69a1817684c313949f5423186e2190c411421b9a4a34bc0c28d36840b03640688d5e833317746874197895252220c8c3970025061e2c8830109921d5c43541558cf21ada0a7c4f50955050e04084d481af035c3b880d7037638841e080810e3e43242f28cd881af1bd45f085771892035c0a18b5c81af053c04083d101ae31240aa86ad0e2a163c6e6415581020f441b8836f0286190c5d240d786e219dc04080d6829f050c3888fb7174a155458b8a7f174e0d7c87380e78b22132442087c881af438436180d701ce1ce20a1c38b0103020404d8e20827b03cc61041338092011c76c41258d821e8a090c39f00710276059809c82331c942b040d786d2035a086c44707f1031e24880c681ef00ac42940f18462167a070c41f0fe901e603c82c48023457c81d8237082a004433f849d057a084437f83dd00ea4ad201cc0390791035e17982e2818f037c4b040a78daa33f2045c2611b41020600382f905ee035c07080c701e2020423580f702ea0bac4d1808b014d040e0ac83bc81ef0be4179814d27be03dc774408181ae001c17c82f701e20384063863105e6058c081814d18f601a41b5808116c603dc3cb875912b61f84904935902ee2bac9b741038dca18143e340f98eb2157a07bc65b05ee01a4040843927ea49ca078c00701ae0be417b80e1018e00ba070c16709861c7a06bc2f705f2001c06b829901c103a60ae802c81c3035c17c804d06e20efc06382f3000e03a407080f1205e02d48c88021024a1e4a078c60f0bce18c442340e986e20da431881130ec200ba070c00702f5035e17c84af0099031e31882f705e60be400387ef0df21ebc063804d06e212fc06b86a10d3612e421889ab111227c40bd40d78df20be417b87af018e0dc425f86c105d601342068fb90c1e0efc6c982f30fde32f426084ed000e179c7bc870114ba37347898e851e2a3ab47668f19027a035c01a8229008e1fda063c00707960be417b87af0e3e1cbc98c82eb2a361a7c35186990ab21be46c982f30fde32f431880c702421adc07486470931031e17b82f90f5e4c64175871f2a361cbc2ac86f91b260bcc3f78cbd0c62031c41a8a1b01c20e24074ca33039a0192070c2f905ee1ebc38f872f263e031c40a8a1b106a1a7c318869905d61adc35185590df213041c891dd0c8e097c418802d07c6345c1e940c785ee0be43d7871f0c620bac39786f91b26001c28b815511d2121422783bd1466097412f810d005900e61e58007818e001c01c40d381c20e6c1cb89ec801327d41cd8ab8800f))))) (q (q (q (ReplayFast.packedGroup 6 0xe8431f84148743104c17687e705ca163c1d0841591ca0ca41af43a1951e00fc5f282f105c20efc2fe81ff165a284c21c8b730742491c1818cf31e661a5442b441385ca25bc31f943706bd0dae51182f306d60b94320896e86d7288c179836a8327329c0c98f56881b001c02a43f3a006420c7fe40e383fe471c07143c58daa0c34224802c81c332241e280e11ea90a961db82a486af3dd41c8817904be02d2152caf905490b1678292351c810a9637a8da2846f0f3492b829683bb02bc8444063960a2d7c0318b6906ae08dc5c282a516c21774670885f0d0e07747c48b5c846f0d5c34482a50cfe07742b6841522be200481d8197087e147c11b8f51096626f416241dd80c62da41ab866b054a0d7c5ae85691f0e0fcc26391990aca047469084e31c89065e0ee819686af018c5b48b650cf20a945b0835705d62d7c25893c30d5a01544fe85db0826159420644138ca64e1c7b4826709f10d5e0318b6907620d5c5b382a516c21bb442f83bd2092216442b908510064e345c2803906a21c1c2ed915f06be48d4674435796ca06ec5af42a5854a2d9c1ab8b650cf2100604092de86af0a945b38b5f12f21004264835e854b1c04152413f8dda0ae445183771a1e0d5c09f862e881b2d747c4835e854b2d747c4835f00c62da412d8b6680c7104c5828b5f081a2d9c031857124322be455e84b10cb219746828b85073e217c5b089fd016e0924152441396ca206c5af440da7362d72200c753081a14f4200835e881b2d740dc85690b1110065b48b5d0ad219ac0dc85890a52348458243f9a2c61bc2107c5db041d05260438039029215040264149810e05a47ca816f219a11c45d24087836a06e4292816f010e052401c804d06d21c3438980fd0e4a0fd2043c14902de05a4043806707ea152a07cc0070ee2049457e4087800e052404380f907f2035c6cb43f982de31ec1fc858308e10fe601f8baa81f310d4043c1690782021c2928cd908a2110407c4087877a0a4c0b4816f0782001c664857b00aa004c7878e711ac209ac043848e87eb3fec5d241f183e2365a0cfc28709de285200cc19f00310f7e0dc817487bb05343b743d98882054c02743d598222e2c5ed8c0b15f61bbc0c343d3861a00b21e4c6af16d90f16215842d19250f0e11685f4872746c40ba42578b1a2a4a08dc3e70236095c21a852a82370f9c08d8ab10646096c562411b82360c8e7c4852a82371cb41f3825707de2ad41d5852b099214b437085650e66215c42a87eb2116200c3a484fb0f963fbca78811b045e2fcc55991db27560f94275425790da2b42105c9f513e64e4c4f741dd90d240ec20a856d177d07360b4855e811b15042a1804d009e02340ee820b039a330c3ac41cd8a021b543ac823d007207341de863d1555082e36a86bf0a8201342a1804f0df20c8c3ac80291e8907760ee808d0a0614042a0853d0a86013437c83830eb200e4397820b02ba37641de420b892a4d0426280ad19a5077604685010daa1afc2a0804d0df2495c21d8dd90725023636a85410a86013402781dd04ae0234105838284af1b541e1820b84ae082c1e441dd8daa418c28285030a02132c3668541000e0f141e180231fee07721e4c1cd047a1d620eec1dd02f10f162a0854301ba013c28286bf0daa1b342868501099e132c060838303ba095c105817924020ed49eb43c38daa140435f86cd0a1a133c3bc43a782ba3dd2098c04502623dca1d1c4c9108104662ba811881ef1bdc07b4393877a00e20ccc6e903310df618083ab06f90dee37a8b3684c309844e443778cd6207c347420fa64a3d9c107841286d719e49e0435b83c2325436091d886a70d4c2e843458b1a1c94225910f0cf63c1c50088c300c10d0e227802c867b09fc61a41e78cc602cc0bb81790362001c0da8061286e403c2378437009e07940f392c2855f0abc23a433996b2292c4248b9481230ce40488e98867306840c78e18831338c474081891e050cde2ed85ed12ea071208cc6fd275a0462194cf070cc602cc34e82510f350076221835b003a3602193ca8f140e005c4fc431b91ca1ac2187c14d05290aae3de836282b709fc11c919d186a056c3a086a108c2440a13dc08d047e0c3c155827b28210aae231845b01660aac17d430f8952056a171c6f70bad0b160b38588857b46c4091810102e90016002919a856300343a6429d87620eac5824181a182060212ec12d0a3908ee31c914e838b2cf411d8b49038a2d3433b8b330e7a1b1c5738b1a84772cf412e881b169907be29e8588838b2ccc14e81ef0476071214ec56516663e2459341c5838a06f40ab8bbb16190976599866b047607140de8825161908ee59e9389163507bea208b3c838b415459e41978ada105440094cd0a3e47842c34143832e050c00d81ee832f065c8648143060a006c35690f102c61c9c0e2833725da1aac28685ea838b05349b4814d0a9e1aac2c54197838a044411d81c5060a05cc17c8143226a006c0b18197072202ec03481ee84770be40a181c500360c143cf8a510bce11040f7c58f1b4507161828163066e0cec5288367032f11dc0e240fb8222013a00dc19701f6006c18287db096a12bc017800703de23bc0b9816902920e44027823d1bf507be1b38365009d065e18283b7007231d492d8367101103ee25a830501f60e440cb823b1021) (ReplayFast.packedGroup 6 0x42f4099826d1d5608e4131877d0ec61e0c018809b2362105c05e88ef01b64d8c8098ecb0046009c47f8da10292063478741498252337475185130a323c243528c690b5e3c4205ec3bd03560a4c05e8da0826f3b948d8900482674a540518e61010a04b65158da0821308e419e41079a12373a00ac0150d0e0bea077c6470c7a18d423080ee81b30ec41d689d881a34d0c1e640bb88ba5042043ce831d2e3abc74d407f80fe01c401c407f836a021c0dc800700e200a484a80030e4600fc1dc80d70dea02ec39d80d100fe110421e843308621d6464380d91f2e111c322849709424a740fa84ef1459036663b8ba481a306e466c40bba12a0b3c001401fa12a15bc001c087212a00a40dc80710006281466c829108721d6495c857b1992180a001c1b9003e001c02a90950e0200a404380710b06336420c84410872314c0018f0b1e2239846aa822d0d1a0db2001c055040a08ac05d8317026e0d8c3de87c10ece172c00192a0817701546e28e0106da34a2014c1b90a4a1c040148bfb037205440b581b5010e001c038860700aa007c084810701a209ac06c8efd0a7202ec6e18e3520fe0c5c8cf82aa81773bf48078055003e041c0188607008a04cc66e8de91d9604b43048da101760a4c16c8ce7291636b48288f110a3a3c2a099c26b01a2109c33e8ddd0c120d1c6b6836101761f041498734820f352c6948d31184a355206cc087036a03640dc801f020e1192084c1b9003e001c04381b501b205ac083828708c903c64ff839713bd00a65fd81b902a205ac08381b5010e001c014909501b228142c18cd916c607c47fd80f1050e007c0cf80d304fa0d7a083c1b9076a041c08491dd02d605841fa8cd882132814108410783720edc0759171010e001c03881330212041c00f4133876e06e42c6857a82133b8c6f08e291dd63b040ef8317188903ae2b181c71991036603881510b261f1a03cc30b078901c60dc815100e203ac21e804f009a4432038c07100f21492049c57b19923d6203cc09300f20544003805500e2021c23183c106a21c041b781b5009e2d8c20c843918a6042417180d902664a7451b820504260b1479e86a91bee3f0479a812d0b860f0a06cd17100aa1ab41a88297029203647ab90cb0692298a084c04f08164392049c3c1221201c401f83c1211e01e42318151000e1ab4164902316c6024c06cd17121ca003c14b8aa516ae2a22049d1bf0832408c164801f007e423c00380550d5a4a7451b92b720e208140cd88711a7a0b7a03cc071010e001c23183c100f2423c34286c90dea46fc8118c1f08723d0406c407980e214941b4801f05260544003805500e2021c23183c106a201e416082c301ba0dbc0278a430872314c237814910e632141d880d280f301c48b8870d0e260a4c0a8800700aa021c23186ad07820d4411a8093036a013c5b1807901e2353c21c9183021233d40a44093846a499c82b9063061a49bc5538093012a0d4a0a4c2c51e6e3cf46fb804504b904263548f570342064c7ac81091c3a1a9206cc46f067501c60a4816300e2001c23183c1003e08ec11b85e5147e036211bc6dd2236439411b40d9800e01543568cf71e6e3cf4354813501b210ac11682df801e3904022800700aa045c16e82df1ab90b760b5929d143d08ee02a81630d5a179411d8cf71e6e3cf4354813501b210ac116800f116a22e4720811705b908ee0b182130e4e446c42883050d56143492b9340829306d4053836f22190306060834280e306d40388151014e01fc1b78552814f1ebc813407194ce0a4c2318151000e1ab41e0836906ca44d402a814901ba013c5b184391ece08ec0cd82c308ce11bc439833b00e21b5418388c519de029c2778083064e1e846b1446f9f9a4f5a233c16f06563fec8a884ef143108ee6a78fbf11560a1c2778ffb143105261b2816302a2001c23183c1058208ec0da8b631ece353c7a086ab0291118e12181b507b106de69c8481036d006e00d8143000e305c892885102d20f04477445f88be104c525445fa21e2f1a22dcbcb15c5115e0b18081219213540a888950cad113617480bf061111260b4802e88870da401c44318ab2110409240ff855a03fc8ee83bc812302445f844158ae63e5a1f5d3a11202502c41d43a382b24e721d0c60b07d63a7218fc8811c110c4e11088cc85cb32141f780d2857b16441d142798cfe2e3a13ac5e31362228c15c885709ae0c4c8a942578b4621541cb862720fa3e1210fc58d02320b3468c8bac823330fc05289d70b1a282430a866d0c9e082c9cb8119066220f40ab944105c904665048303063e0f9c08c8191099218dc1728a450ad641d2052c3a1014a0b445578a690cd6338c12b885e828b0efc02a40a587420294131821f081a01540a2803884e34a7413c4131844204c20a2c6891542037c9888cf70cce3f3c0b18144843f10341d083bd002601541df82630b1a1a2466b82bd19520e6c1f3830510ce05cc10f833d199a21fc29d90ad04422ce47e9808b200a1d7c98040a5966a029455741d1849219b416886511ef64e0c426903304e243f480088130dd2074413a8c2f18461a4c98085e9102d0e861d08af905c90e8604d83b700aa0b44209885e86d719ac412419187422dcc20983a116e60dac0c883e688270e6400943a185ca41545e7436b94460dac172841305da)) (q (ReplayFast.packedGroup 6 0x54023805b00ba000469d8053002639d418a8035193e3a5c0438429084a107c74a8e911d2603bc1eb85a908e502de02b92bb0285015e0038083077e026c05e8015008e016c02e80011a76015c0b6888f13e23e3a02bc00701060efc04d80bd002a011c02d805d000234ec072841902e60c1c3d880571fa602e40888241009d015e0038083077e026c05e8015008e016c02e80011a7603940298419002639d418a803525ba050402782411d36021c210850f1d25000673a822700260c5413680010f7a0d741b1870100ae0dd41f78330808f001c04183bf016e05cc19983070f62011c8d88fd2808f001c04183bf016e05cc18387b11cee011c36a8333287202f473a822700260c5401a8015041604441368d3b01ca02e412084d9125e222c0278e9519de11046c88e97019a317a05cc083000e004c1df801502e60c141998e7504160c1c3d88e77241202f4113831501360e7c74d861f01720d748d88d56817307043dd87bd0f1e1e1c10382030bbe19c4588828b16b102de05e8013000e020c73a8315002a026c1df839f059a02dc4f589db00ae1bb41ba82e501c202044f3864f1a1e176c38f809b077e001c1de82e905ce0ab43d790f91fa502de05b80130732001c0418e7504da34ec13780bd062a327c00a809b077e223c6c880cd1d2a036c1da814903963f4c05c8a4c81b70b3464280d314363d1c3358ca10b3502de0098399000e020c73a826f017a0c5401a801501360efc1cf82cd016e321406988cb0dda286c1de8f47055a343c7e985db2362401c04340b7800e020c73a8013017a0c5404d83bf073e0b341da858d15e2004c73a831504ca2adc52a867320922164800829f03ee16547e9903b013346c43f24083802a02f40098099062a060c0c980831456036c0b089e10a2a370400a80990306064c04180b701b728ac05e809b077e0e7c00382cd14360ef415680da816f02640098083017a0c540c98183044e058407f80b7156d03fe65980bc816f02f40c9808302c2026c38081c30106058405b4083813603fc04140b78dce0ed439380130132099409980bd062a064c00a83bf073e001c1668a5512be19cc42c90010542264c05b8185031a07dc2ca8083207619fc0bd8ae30712057456f8997198a14c41fd84fe826702f40098099030604ec1df8007236204cc0418a2b02da21fc1368137035d04ce8d880bd00260c5404d8007055a34b407f83bd037e28ac0b6837510fe09b41ce93db0265064e1df8173060a026c0ea83bd077e0ccc0c18099017a004c00382b303260cb48d8816d0832071a0eac3bf29dd071e28a8227006a04ec3a7800110fd036e28a8dc101b60c74856887102023b74751841f1db1036e009813b035e321411383150efe1e043c387bf25660d8c8fc82e51e8d020e00380830566036a0c9c2b3077e001c1998105a3623e3a041c083000e3e3c00383928107026c1de8375030602f40098099000e037c44780c30106064c1368d3302e205f48d881048307033c0e38a2b111e0cd46998481030635820e5d19d04660a9c3a08c34838f001c62380151d860324627809b025a05247c7808f261205b46d784e9020d05261da919d2362050c1c481a90e82335a0a1c00702e904b662783bd056a0aa44cb808f01b70e4c7c740018f0e42f418a826d0002028a04cc0bd00260efc00380db1d42011c0a182eb056602646ca81850292387c03e8141028e374c0968ebb00660c5c0808549031a3abc75e8ebf0a323a8c70880891a39050e06d8ea1017a347c00a809b077a071c17c81cb1b2a07540038143010202f400a80132362374c18b83e7025a4aec22d8276825b04b46ca41cb8d12011c6568a2b111e11a40618e5b1a863ae4010817d0062387c2518edb1d75071e66b81491b2a037c51580c31cb600840be81231c3d05260c28e1f035204b60bf8e5a81b700541568d2d004e036c8ee8a2b1b2a04b466b812303a904b61568d2d01b647745158d950396009c1198217010232b40c2818d1c3e3af40948dd70a323a8c352897f0dbd036e15680da81c340241f34099819205244478d94802b02f41df800704c60bb4179812d06ea005428a8057013204ec06480e10026071c18b8dd3236207560c28e1e838f032409d837504c6004c1ce87cf033f1dfc0d740e1802600d418a8227073a1f443df87890d960d8c09981db22ee106438085ef037e167430e87b11dc102660098d95062a0e743e88789026645dc0df87b11b31015e0098e75062a0e743e88789026645dc0df87b11ced00560968253077e1c9c1ba82f305e20b841768263017a004c04d80071456030c447839101fe005401080830132347c80e80e100ae052418a839d02e21f448d887bf0f120d748bb8fd3019e352a0a4ce75019e350a070cd1f0292064c73a8e5b1a863a84018804702761b24360817d0306387c75e874f09022a1c76d812316f2145ca1680e083270c541ce87d10fa61e243ae91770146352a0a4d0bd0f9e028c1ce83151a8504de00983150efe42f43c38133000245dc0df80a30f62352a099c315044e0752096c2e101b7026c1de40bd877e02f46aa80071d06036c096888f1b4205fc73092cd077e3c3400380db236213946f4412d9d063c3c10e818d025902f61df8007017a036e71a8e830a7605f45158e60817b0efc00980071d06033c09b81af0efe) (q (ReplayFast.packedGroup 6 0xb8400291b1082e16741758293001637b405e8007002a373c6ee8e0302fe06341108dc51c0a06a42a485170a3201f42768dff1c22107c044861b1c0e170c381800d101e17ca00ac007000a46c405e841100160bac17082b5055200540008239077e105c1da82930a2a37b401980271d2e3b740bf818d044239bc7ae81a90a92145c28c807d09da3d3c70880890c363d7c21082b0804f004c18b80332362104428a8eaf004e00d411090db063a3b842a485190b5616bc49d4035862e00d429a83ba806b00cc86840278066021c2d890a6802b46c406480cd188e3a5435e8ae2801700040028239017a004c04d83bf000e3644627800b004e0ed48d884171ada0c5c01a8db5002a311c0968ec2806b051c09a90f91d3e1b641914027817a000400280071b22002c62782390026026c1df803523620ef420b8d6d11de0c5c9b18015004e3b6c6da4035988e01647614031804e4d8a00ac0330a2a3abc6dc85b111b9002e05e80071b2204ec28a8005000208e4009826305c20bc413f8c471a4e482c6cc8221001636c46cf8db5236235b418b87d9233e14d4155400b817a0004170920b1b32088413f8d27000e311c17982631b2204ec009800b1ada0c5c8cf87bd0a2a1f641b1842108361c046dc878d1b5d002e8d88005800208e405e8013077e001c01a826305c20bc413f8281008e0f840058185002a031c0028c4710fe3b24905822f006201146ab90ad011604f408380411b62014c6da842d2289014e0a68b62808300c48a092c50eb623b200acc4f145642e2002c04700160614003803505e20b841f08001050209fc13180bd1aae004c1df80c7188e21fc90590ad0116088409e810700ae016c6da8db1044200c4022841f09e6010436580048017001c01a82f105c20f840238001050209fc13180bd1aae08e400983bf193e005469d80c70062311c6c8808501461d6c3eb87690eea32346e780531d36015c74b805d023e002c02d8e93083e243420282210b82317473b405d993e245402dc48b0aad015e220830e80a701141178d671aee3a541ee8e96808f001c70c8001006a09fc69880cf19060a0417882e104c602f46ab83e1018e35ec042805d014500d6000823900a600d46418057000e00d470c80471a62033c05e8d5700b6017685e819e80b700d46bd8047260234c202bc0df05f6030c0aa80230c4100d60298001241602f401a8221000e42b405e80350442014c1178ee1000208e400380df05f64d4402d4035806a001c05e800100ba203402b834702fa42b45158e5c80af001c05e8d57000201742db831106ba1f0c8378023077e31ac01a804500a6011c11c818501060bec061806900ae311c43f8db50d4200c415d8f8c81070314466405d806a01140298047000e02f46ab80010472017466b8ca905f6333406280ed030a21fc7c68031035e355c3c087831ace4bf476485b11b5d01760298007017a000417c865900ae0d1c905805b998205548564057806a014c0238007017a015c62388cd00260e6c105405785f228ac0be8c9902a900d60298047000e02f46ab800104720efc64f801500ae037c17d803500b619640aa405b81be001c2db880d20de0c4473b8023037e3fa41ae4035844200d44068e7680af001c00080bd00ae08849058e7680af001c69d8031188e015c74a8d91010a0114000805b1d36017420e84231d263a441eb91a480bb00c43a790bd25cd016e0038e951a7636446238031017a359c24d4057808a000411c80bd00260efc00380ed266a0bec74d822f027a373c0348e970b8a10b47fc4053808e001c05e8d570002004c1df829305d20bac1da82b505520ab4159805300ae016c00a8d3b1cee3644069822106220d747cf87ba80b7311c6ab81851a4e022c6cc803101a60884188899f06ba04c43dd878f0c9211e410483fd1b61015e62385151aae38646bd8d311906389c0188221133e1d1402b857d035e39343c08783121a4ab47248e4708e60f5c2d940578832320c23c84c51c92116420d8e4680a7001c02382b3055a0ba414980bd1aae000411c83bf00a635ec6988e271c9608843a28419085210ac211804f1c9a3b24723814d0b62121a029c007008e0acc6238515055a0ed41748293017a355c000823900260efc02980151a7639dc6c880d300621d941108311191a4b1c6e7841901f5014e0c2808b1b32034c11083111199011e1df804700ae0ad415482ad0566014c0458185000e320c7c7808f02da02ec48e8dc280af011c00080bd077e0424447805700b6482c045805d127e016202ec1850a2a001c6ab8e270442392c32c8d9b1c8e16c4826405b911e00040848047017a004c02b805b011e05b402e933500b24c2435d950080bb001c761921d18ba041c85683170625016e0038f8e80b34cd40ad405781020efc0038c6b20de01a40118e1b1796368a023c00700020efc70c801500a6223c5fe8001021202f400983bf000e011a029c0e50002004c1df8007076a0ad415482b301a623944cf8f8f02da40bc9e691470cbe0162023cdcf228e03cc6108035845e088474d8e770bee317200acded1fa5000605e801301360efc00380150106327c73a8315044e011c02d805d000234ec02b8dcf006a02dc70c80f323b63f4c11982ad1a5a0a9c10b81cb186a008c33a8e950176108c7484035800e020c1df809b017a) (ReplayFast.packedGroup 6 0x3d20bfc17f035f0fb40d781bf20f22eb20dfc3b50002087c02a41af8b1a06ba0ddca7515820eb452d41af835e0fb456a8355162d06be0d783ed0bb22b5458b83b10b360bfc2da889f1146215c13a8ba70bb6431c5d48661069615440dd81f706be0e9c1ad8b2283771b043648828835f00cc1f68bae835721f46c74101a36205d408093cc83472e2c5a288491471063e4db8d73247a384a0b2cefd050e339494040cf8032063c0d18d70804f11443438bc30d06009c02681b902ca171c8328a53019d0686088869c819b204c349842b20020a8c87e8273104e2d2c05281f9019a0c7c73c83590fd1067e335828b04160fbc051803513a506665de811918620b440cbc017041506560208a8282fb05f40ca9130818700b420384950a5e030a05fd1ef03cd003e05f800e832b115c007401b8036003a00ac015001d064e3448aa08317077400740f981f2003a0c2c1bb001d060e118800e81030204007417f92da003a0bec319001d035e06b800e82e320bc007407d80fa003a0adc641001d01ae344806a82ab1a5c007414d982e003a0a5c401001d05262ff800e828f42640074143a1e2003a0a0d155001d04f6958800e827726a40074139a192003a09bd3c1001d04d63448cde82671a2466b41318d1242fa096c771001d04a6994800e823f1a24217411d8e5e003a089cbcb001d042690d800e81ff4df400740fba6d6003a079c6890da103be17a800e81db0e2c00740e58cf2003a070c65b001d036e25d800e81b312c400740cf8d121992064c6ad001d031e3bd8f4a818b509ca8f8112817f005492940bd81b2082a05dc40f0a4502e60cb915f093e16642ed8376816f1c9c09a9267071e3de443081590d921eb2051c0a513ad026e18583d281330dd417240978c9a0662045c0e504f5021611f8c1a8033068400c4081887a0a3a03ec01510ed01ee12183d880eb01ec1ed406b94c2152202ec65f03c60fe202dc1b910322d5403440538372022c40c404586d2008e37c86d900721c6c83280010089003e011800f010a01d4040805c8047021403a805d0992016c03e8bf700462eac01a8aed00a601ac5be40538dd60e5c02983a9145a443c548408b896612b4044c04d00d1021e1d58256810b016c03e8bcc810705a4034407d8b1a01f2040c25b151d01f602d807519ea01f45b884c9032a008c02e800f0dda458442b908b05de2a3c01a8acd225e1e9c5c2900b171901f601181b9001e01d402e807d0f921f3442e808109921cdc31288408103016c011937906bd01f6011800f002e2a3c01a81b900ea017402d8a8500fa1ecc0408ae5072e510c1be408186061bb408e834d06a201a203ec023001e06e403a805d0dda016c03e835f0132020203ec00f00ea0174376807d00b61a2c0408a89221e2882040c3030992047463f882a80fb008c03a805d00fa02042b285690aba055c1f8800e810301f4126807500ba19cc04085630aba055c41e800e810301f402d807500ba02043ca8a20810301f403a805d0766016c011825715ca0d141af407d804615a401194410526008c82a8b6526f2129c0b592572382146a03ac023160e01d41bd875080eb2344011405d98021634011805d006a12da02ecb9300b62f8c2648b01072e0c0467a8075155a455c3e6805d109e3eac395407597262c0467a8bc50602443c9018a4880bb1bcc007405b804606e47c4805d0e4e016c0b18305175615b443d850d20a5016e02e80231f12003c576805b151e2eac38e921f145901ae5768013073628b41f68baa80b7016c011406987a2000401c405d80463e242f281b9000a165a02dc1b9000901669cd8da280472fac2c68b4100460e7c5da8beb170e0c0c9018a3500b22f5ca7b901680b32ed4011839f16820c0c9018a350166198c5f5844b0002443c77e8a990df601ac6038157057a2f5202bc369263e07347f0402397d62ed42258057170e008c51a839929e221147b58fa300b2305402d8bd706fe47b202dc3ab0aca189a02cd1091b45008e6d1805b17d62ed49d5844b20ba10dc02b8b87221e2a64011839715ee095464880591f2d008e8878a990896417402b8b870f6a194c60384e10df6120c003847f0045016e8848c1480b3055c8ca800e80af058419240538dd60c0435a404783a6061a022c5410ee5010615e8856806b30ac0008a3a80670a941db9106804f02fc2598d048047009c0118da503163c5a013ce851b12068c743402186e208fc000800705d225dc196829902ce1b04364843f0e2d005600a82f90002001c01c80210976163c83385fc804302046d140158102368c17b8021002a009a010c81905e6001c571802100d1009e013864280430bcc0039191004100c694e8176804f000401c82f3000e052c22d4023831e5422010c13902ed00560008007051a0f2a006c8ef0779002e1d78b84800b14f42b6858880030014000809b077e002c51588ff0046008404b81ab236204a439388ef07224d8c14081d9056e30da005c007000a0004005809b077e46c41de88ef001a47746a28170801b003400281a900ea000400a827f021220148174015855e0012006c0050202000475182af01360ef40ae810911ae386a005c00b0a2a00040028ded017a004c1df800705c246c400a8411001a327c6608c651a2603241108034802b051c76d8e9f006100360008239077e)))) (q (q (ReplayFast.packedGroup 6 0x18c01886af15ae00ac03180310d5e009c56a40319632009c58b402b80562c640158063006200544b7801302b60e6440c814d0192082c0c5807a806300d403180310826285a018c64f005600d458f86e111ee23ec1888337053a228c1bb8d0f09fa0ae2015c02b006a018c1f78027175900ae03183a506061bb43968da3000619ac810828b10ae28440159121105a2ecc2c88923176100ae0318da306d223945d283a50e5a000c335828b14221b5c376902110b2237c32784c7099213742af835f008a055c0af8bb1232a47ec2d08a81041e2eca001c01509aa110c0be812d00063dc2014c6ed10c5008e367826b04ce34fa010c0e108d9007e1da8018803b373400940118196003600c800d23ba0f0400881250722094c3ac80330e3e000c8b987270df2321c0f980010a820ed43b9824522be515a008c00d003a00641e080f9000200447cd81b9076a429402a401d803a0034033401d83720034019857b0db6006401981b90af61be400691dd076a1c9c00e81510a821c3c97b843b070a03f4186801f036a1ebc0bc823d253a03cc00c81b9000201541da888d2722429200fc06501ca055408e80dd0f71007601981b9001a00641e083b50ab20e4407c87270c6a15ec37c871b0ab24c7c64391dd081216fc098801d236205bc2e691ab174900760bc8357003a1184130401d8c8e18d4a898644801b06e400c83b5078200cc0b4800d003a040c0ae802d02d606c492b806f07120e1c000872701ee086400f871f0eb200a42a088950ee6321c227840f0f5a09141fb810d0a4207ca00fc01d00320ed4019810302ba00b403283c102d200340b5816100de0e241c380010e4e059400f857b0df20e0c3628030803f007400c83b5078200cc0b4800d164205ac0da816100de0e1c0008727004203a400f808d0d8900864c58a26803b00ac00e8161003200041da8a8b174a34643488a26803b05ac0b08019078201bc000812d0e3e04a43ac80290df2008c5a1813d1749006600c80070042003c00e803d02c205a40b59267263600e41b780e303da09a4513401980320f32018c38301750066010800f003a00cc00a9267003244d442881ff2686097c04287ed294606aa00cc07300da005400e8031004200cc007801d02c200642bd86f910c2499c1c180731a5a16fc0ac802d002a0bb4178803900d6029c05d401980e601b400a801d00324aec042817f165501ce036800f24ce008483182e70daa0c34430809b04b21a1c03282cb02724bc47d2813507c501b69338015003a06bc08f80df26864d8c3cc8633003a0254831809b061a1b54149926700421c04007803d006601b43f1854901d638fc76a8eb303821e44047818880db00740b08687001e00cc246857b07c601dc09d40219b46003e92981b9001e020c17682f102ce036414c400f803a00849a1800f037200c60428fce80430084929401d803a01b450f9057037200c2036c01d23620f7a00ed11b144a3ddc019872720ae21841c6838f01360c3431e806d036251f4039801d212215ec227840f0f72049c0c6406da0ae05dc0ba929d110500f601e839f00da00541e6406d873e00f40458f7722360e34186806d00660e7c05e81bb073604ac0918ffd00f1022e1cf803d00da03441cf808b200600e2045c115007b0484003806d073e00cc03982dd081a004c43080e328fa02f4135803c810b400c0d4807982660f1a036c259073e01b41f9803880db01b41cf80790043001c0348021000e01a404282e7226a096439390270b1e03d4045817a810b0ba489a879f004233c203cc06d05ce001c89a839f006600e483190570d921b540b0815d013602141b880c500f1021681380bb012101e6831905702ba026c003803905d20b840268ae307d2101c03c406d80da0e7c04283cd20c606d40d88a43016a013c20587a8816b290c933825920c61b24360820d0ab602dc03f4085873e0f345218085046a00e2042c1b1226a0dcc01c406d873e096482b926720c60c3405a844d0d0e0b1c03686d506121234244802d07c600e4343808506e2114c09c40b5873e494c82b9063061a1b54364926704b200cc041816102ba15ec01686870612123424480c100ee04ec08381b10a4622c45a8407784b21c9c22e8076812315ec048408f809a44440614077811e096405a9411232201dc93389ca826b1a1c12c8727028e0c2424b810d026904ee933905702b2057483186c9226a05ec016838323624f7c05d4139805a517c10a40d980022cac03486c10d920dc426c8716807b349c0ce8d30804f06e42288747004e15a49c08068804f06e42b485890a8e04e425380d909663e1c35f86c7007a06e425690550ea615a40268027077a0f3a09cc1b90c5103ee0dc857101f5042600a80c881f704242c480fb002a04e40d380688033006409d418d818a05e2074c2d70ac64c7c28540cf8ac6142a00cc0cf003235d40c68e14803b03a400e41af85c24d0a0d5ccc90af604ea0bfc54924ce3fcc430830d081e00b209dc1ab0391041e0379083218103d69298039000e03d2079c47f01e503d61f98fce8107094c1ba82630bb203d418893a110a2513c182815d226a000446a83eb2416004c02a839d0fa21f4c3b487a501060f04a05813b253a42b408382db112635ea09dc25310a20f04000915b07d5020e04184bc81eb05fc0d782530276) (q (ReplayFast.packedGroup 6 0xafc01b809704da2e1410d833f2685008e019800917162c2c00183690016280c2ce8022801b00cc0048b8b16162b2400183690016280c2ce800d0047008c40680331716000c335816316161bb400487250b220afc2cd85b510b2215c46f88d30b4a176c2ee84e309ba2e14695882d0dee175c5b682fd0a1a1c5a011c6ed0b2241ec17e859b10b2215c46f882d09ba1692006c033000619ac1b480090e02073c83d845506661b540b68169215e0afc0db859b0b6a2164133826d0046234c65a8d3480171bb432993ab1f421b8c1f2849f0ac6166c1118859059a237c08593ca8013368c01280430012198400582530bb2003400c80010512425c0f080af015600b41d08088801700a4005803b1f122ddc3578b3080773e24574400b808a00a40058ab915920c0c541885715c22ae40048ae90e4a11442649119224209e457a400b8052002c1e48b24801700a4004866100761324005403b8066093c1908cc9010e2dda005c03300521bac00480450b9e09e4a5d8397007e002c585402980662fbc019872500522f6c5a28afb05fe002422884c922322a7413c8637182100a67c48050801300a4004803b29aa014201dc03300122bec51c8045171600ec1ca87cd09ed01460198bee807700cc15f400980660024022803b08ca0afc2da403b801200a4022803d003e491c42c885520021d2401d89e314ae51342738af480773dec02f4009806601143808b450416002455c803b007a007c0e88a62807700cc0228b450cd62c2c15f828a805300cc0228029168a082c5928ab90dd60142014c03b0052278c3578a0300bf16345134029808a19ac376864f19c60144564803d003e491c52b885904920b440149001053e176ca2681f711922bd2028c033073652ec01e82be8077014437b85f900764b3a028c03317b61bcc57d82ff147201146088051171600f400f8a9d289a08043ce90c7202a44bc0a7834e80a300cc6088a3915f60bfc5ed837528561f2415f8394808700940e28043002a03b45d84043806601446058af30b6a1abc1cd8b83037a0fb45d840258066058c00180251816071433586ed00861be45f3801b10b616348f68c0f05fa2e0c0ab856319c611ec54b40518066302c01e83a51705010e019836900062f4c2648be700860074a2d91f71f26112495c404397a601a40da8033181606b40d881a50c020ec40088565180a16d45c18379226d009601980430006019c335806500be0da400d94590636078c0128051082a47dc265801c80a3289c5988ce316ed010e032805f06d2239439380a10032078c00d865f00ba0c6c89e8051024e010c0ae809e80cf00cc032805f06d2000c0b18a3900ce01ac608904b10ca4f840e7824b17161c9c182850d003901ae019800306d2019c51c8b4500d6000400c8b8b0606480ca78824b14ba212c0e782e905ce50ac88287af17b501ae019800300aa019e0198e59003e068a032c36900ca06c403440658c1618341b48063809e06d4034405f86d207ac4ba88f90666182c088804f052a192a026c0031b4501267d1886a806700cc07d80d71b4500ce00985e5006618b46d185e5009206e41c04049903600cc2bc862d1b4500ce21a881b00662ddc1cb8ae8807f1ff442f4037831e04ac4428284803b007403f8068803b00740a98037007e10f40c2854a807f00749768108806f00740a992ed26b6042200ec037003600741b48071009a02c423540378036054c1a8852926b616b42a784391ff64fd43f98037007e01243ee88371ed654642b19028809300dc292804900b3009c5bf40498322006c0a9854f1ff64d6c21c93f50fe600dc01f92ed227a02cc20981bd032a082a020c041248d00fe059803f00922e54525845f014900de3f9801b02a64d6c2a7843906820c145288036809302cc97681530a9e10e489e85ad007e0d4429480491f92175436486c7268a0cec0b68f971481012636993dd0e1220fc41c874914ca0cc461693fd170a19a44694037a5da3bc423880b1286e4bb401b80711f96054c00e804d0b5a153c20c8055018e035402492351eae04bc868819b044a08b49a28ebe809b1514026401da5da14947d390430e1a10f47fd8081016600fc30f801d002611942c68092803b064c00f801c80733fec66c846a806b19b432782d11bd6195200dc02b0372006c20180fa8037006c0138bae805700ac00d8bb8805701645d2401b806a00ac00d80310105006e01a802b002200e400d805f00d2060c988829b12d1017e01581b30071006e015803500350116072814a807300ac008817702ea46440824035807200ac00f8011007a011401a856305062e9c5d281ef01062eb466d91f8806b01140158019000200f4008801f00721c9c5bd885910ae421402f8ba723e22c5ca2886ed241e2eb45d480350dee2b5403480550f4e336c26384c909ae137c2ec832f06be14f4701405f974a01162c6802a807300ac01e864f005600e42b1856506be01144a88955174a007c4bc8b17175a04fc05c8b28808b0584013847d0926368a01cc02b16f611142c6801f23e22c5c5d281b910ae200c42c800f000200e456a839b141e020c12985d90cc2425c02f8623253a060430c8ba8807300040158b170dda007c5d281b90c9e19ac01a8c55141e336c0148145019900c600a80e5026e03bc0b88149009a04b40a0402b8056) (ReplayFast.packedGroup 5 0x2c00f8003009a00fc532884b108a200c7d18011001a00949bd8ca30a5a011a008c1970071003688980270021002e00181b900a2002c015821f001e0514034400b80060034007808300020184014869100150186001800d20aa020c009839b001100360288025008600340308a651096431c401855126f6011e268804680c300fc027c04f003501461ba811b06ea193ca758050809b0134015405f87de082a02ec8e502c606e432f80570bb648c424f805d22c605cc930861080af197c0b186b10b7202b48b181e9034205ea027d3890005001e027801b1e0e001c030810f03ca0ca2027c057174a02cc3318251000e04440878061013a0cac0f28062800f198c0598f9902f606c40da8007009e50dc807912280af009c001403380660662028c03317790136019845e809700cc04c4049806630b2023c033165d01160198338808700cc1094041806629aa01fc033190900ee0198a00807300cc505403780662d62018c033124900be0198920805b00cc1de402b80662e52014c03314b500960198b12804700cc5c0401980662a52008c033167500360198ad0801700cc4f54009806628c2001c0330016000c0048bef16ee00f400f8b31151600349238859210a483c5f4801100321bfc01140198066000c0058b7716620024006801f15162fbc01e924710b242149078be9003600640008d190096289a006c0330036000c5f7800b16ee007c545867316621bb401e80090ca603fc513800d167e2ba2011c01d005d0036019804c801700ac019800300162fbc00685e1144d0036019800300162fbc88780bf1515002e5988003806600240058f89000600340118b45164a1bac023402380660024001800d03a63e24005802317b6012454240238012000c00681d300161bcc0c3400d80660034005837500060c442328a391366082a001c0331b4600347c4800b06ea00240118003004a28e410583ff00822872012c0331b46008c001800b004a0dac5a240258066002c1cc80091f12009415e8e16804b212ca784023806600347c4800b00122ae457d8ae113c6039c542400d80663e2400e800d1b460da447286d700ae00ba006c00d0062368a006cda3006600247c4800b06ea1c942ce801b221e198c9d58fa1016623a4252803903ce3244017800d02ae42bc06781b1000e11fc08680611086517412381cf07aa19ac12b883d1571003601983750b02293a005cda30b1a00cc0048b8b16161bb4005800d0b36215c3d38f8909922db2006c01b002a03b2005c01b00662b24001836916162e2c004859d0016280c00682cd0002001c01181cf20f6482422a807506661b540d4816d215e))) (q (ReplayFast.packedGroup 4 0x9c40008fce800f002400180230016006442b8855093e200c3a48a65000e020c05186e100b5001e004802310be001c0cf84f0800f217c1cb8007002e0f9a011c03d0756217a00cc0090cd6193c005885910aa204c3a4869314ca006405289d7043e001c31d885e8033002c004885910261a042ed866b000647ac00b808320aa006c00c8a550ff6274200cd05503720e8c02b8a8c802f0024335885f104a0fbc027820a8027000c3488013010600ea009c003007600241d9800b10aa1d24532801310ae200c86387ab10b2204c00190550416015400b82d305aa0ecc43c887513c245e45c88ca3270a0d5417f85f1022e0d2c3a781fd09ca1e1c0eb40178c9e06e418283a303f6006c0de805700ba176c53d401380120ecc00588551f022164800866b000606e40528013009e046400b9055145d005e0168a091cf645ec40e40138416020c003863b162100365178b7f000e18ea005c0090006166c4d8802716710026001800b001e000482a8083003e006434880088017002c00180270045002e005801106ea0124009400b801a00c4017803706ea193c00181b90082010c016866d001600cc024820b049602a44fd8e851bd600d411486b310720c7a005c007001500361ba800b002e001c022400b8016007c08d800b001a0046887801a801b) (q (ReplayFast.packedGroup 3 0xc000801f000e0034007864f0016216442b880310261b8400d805d06ce0d9434e805a8027237ca5c400b8b36002a007c007001219ac412805e801b002400380010006003442a874914ca012c00180090002001c00688550e92299442b90c70dc2007c33580d30762003c2ed85e3170a004c4ee83550aa23e2c9c580f080271fec08d400f8012000c0008007001a007c42a874914ca215c40180d326f6046a006c01f0b3626c41d5800b804e2c22003c0090cd6001c4128001003e016400140078002007c004800314120eac00588550e922994013800c8003001c00980030002003c0dc80270202000c0dc80070026) (ReplayFast.packedGroup 2 0x48069003600240018007000201f406d81130286001403d40098372000a003c0010029001600080b100410006000800303720014000801d00a5000600080110002007c0048003000e1b84007800b10b2215c4018013001a009c4ea400d8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35148 : (runProg 6 (evenMask 217) (s35148,get4 s35148 0) p35148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5107 u45 45),Z935,Z935⟩,⟨(R Z1787 u39 39),(R Z5834 u45 45),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2700,(R (R Z7162 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z174 68),Z4166,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1115,(R (R Z5251 u38 38) u48 48),Z1115,Z1115⟩,⟨(R u103 Z2012 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2845 117),Z7435,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4338 u45 45) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5414,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,⟨Z3052,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4624 u45 45) u48 48),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1472 u61 61),(R Z5565 u45 45),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2489,Z6929,Z2489,Z2489⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5161,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5865,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z7215,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,(R Z4208 u38 38),Z228,Z228⟩,⟨Z1153,Z5300,Z1153,Z1153⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),Z6350,(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,⟨Z2901,(R (R Z7500 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z523,(R Z4365 u91 91),Z523,Z523⟩,⟨(R Z1312 u58 58),(R (R Z5453 u38 38) u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2238,Z6718,Z2238,Z2238⟩,⟨(R Z3104 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4670 u48 48),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1564,(R Z5677 u38 38),Z1564,Z1564⟩,⟨(R Z2581 u58 58),(R (R Z6991 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u68 Z1015 68),Z5182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4250,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1176,(R Z5326 u91 91),Z1176,Z1176⟩,⟨Z2073,(R (R Z6448 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2934 121),Z7575,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4406,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1344,(R (R Z5490 u48 48) u91 91),Z1344,Z1344⟩,⟨Z2276,Z6803,Z2276,Z2276⟩,⟨(R Z3260 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1638 96),(R Z5701 u38 38),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3915 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5214 u45 45) u91 91),Z1070,Z1070⟩,⟨Z1963,Z6158,Z1963,Z1963⟩,⟨(R u117 Z2786 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4294,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z5383 u48 48),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2145 42),(R Z6534 u94 94),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3000 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4496 u38 38),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1419 u32 32),(R Z5526 u38 38),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,(R (R Z6882 u64 64) u128 128),Z2347,Z2347⟩,⟨Z3380,(R (R Z7852 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z897,(R Z5080 u45 45),Z897,Z897⟩,⟨(R u65 Z1703 65),Z5811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7115,Z2669,Z2669⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5112,Z942,Z942⟩,⟨(R u103 Z1796 103),(R Z5840 u48 48),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2705,Z7173,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z182 1),Z4174,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1124 u94 94),Z5281,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2018 103),Z6242,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2859,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R Z4346 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z5423 u45 45) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R (R Z6672 u64 64) u128 128),Z2221,Z2221⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7717 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4640 u45 45),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1487,(R Z5569 u48 48),Z1487,Z1487⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6936 u94 94),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5166 u45 45),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5966,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7235,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4224 u45 45),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1157,Z5306,Z1157,Z1157⟩,⟨(R u103 Z2059 103),Z6394,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2908,(R Z7512 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4374 u38 38),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1322,(R Z5476 u91 91),Z1322,Z1322⟩,⟨Z2242,(R (R Z6747 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u62 (R u46 Z3178 46) 62),(R Z7760 u94 94),(R u62 (R u46 Z3178 46) 62),(R u62 (R u46 Z3178 46) 62)⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1568,(R (R Z5682 u38 38) u45 45),Z1568,Z1568⟩,⟨Z2598,Z7006,Z2598,Z2598⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),Z5189,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4258,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R Z5333 u48 48),Z1180,Z1180⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6482,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2938 121),Z7579,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1358,(R Z5495 u91 91),Z1358,Z1358⟩,⟨(R Z2289 u106 106),Z6810,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3331,Z7821,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5789 u45 45) u48 48),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2639,Z7074,Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4126,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5219 u91 91),Z1088,Z1088⟩,⟨(R Z1972 u110 110),Z6174,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z7367,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4303,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),(R (R Z5390 u45 45) u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z3010 57),(R Z7644 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4510 u38 38),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1433 96),(R Z5531 u38 38),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2429 103),Z6893,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3415⟩,⟨⟨Z905,Z5085,Z905,Z905⟩,⟨Z1739,(R (R Z5818 u45 45) u48 48),Z1739,Z1739⟩,⟨Z2674,(R (R Z7127 u64 64) u128 128),Z2674,Z2674⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R (R Z5131 u38 38) u48 48),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z1803 103),(R Z5846 u48 48),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2710,(R (R Z7187 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z207 65),Z4188,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),(R Z5288 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2023 103),Z6266,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2881 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4353 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R Z5428 u91 91),Z1288,Z1288⟩,⟨Z2225,(R (R Z6686 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3093,(R (R Z7732 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z716 15),(R Z4652 u48 48),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1498 u94 94),Z5576,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5171 u45 45),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R Z5990 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z7239,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4234,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1162,(R Z5313 u91 91),Z1162,Z1162⟩,⟨(R u103 Z2064 103),Z6406,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2920 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4392 u45 45),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R (R (R Z5481 u45 45) u48 48) u91 91),Z1334,Z1334⟩,⟨Z2250,(R (R Z6763 u64 64) u128 128),Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),Z7771,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4683,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u15 Z1572 15),(R (R Z5687 u38 38) u48 48),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2602,(R (R Z7021 u64 64) u128 128),Z2602,Z2602⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5196 u38 38),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6102,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2757 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4267 u38 38),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,Z5339,Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R Z6494 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4481 u38 38) u45 45),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R Z5500 u91 91),Z1394,Z1394⟩,⟨Z2293,Z6826,Z2293,Z2293⟩,⟨Z3353,(R (R Z7831 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z875,(R Z5065 u45 45),Z875,Z875⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5795 u45 45),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2660,Z7087,Z2660,Z2660⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u38 38),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z5227 u45 45),Z1098,Z1098⟩,⟨(R Z1976 u110 110),(R Z6194 u94 94),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2819 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z4312,Z387,Z387⟩,⟨(R u96 Z1222 96),(R Z5396 u45 45),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z6590,Z2196,Z2196⟩,⟨(R u57 Z3014 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4594 u48 48),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1439 96),Z5555,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2435 103),Z6902,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3422⟩,⟨⟨Z914,(R Z5093 u91 91),Z914,Z914⟩,⟨(R Z1760 u106 106),(R Z5823 u45 45),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2683,(R Z7134 u94 94),Z2683,Z2683⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z5137 u38 38),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨Z2716,(R (R Z7201 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z214 65),(R Z4196 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R Z5294 u48 48),Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2892,(R (R Z7487 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z500 15),(R Z4357 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1302,(R (R (R Z5447 u38 38) u48 48) u91 91),Z1302,Z1302⟩,⟨Z2234,(R (R Z6709 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z3100 u128 128),(R Z7739 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4660 u48 48),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u62 Z1509 62),(R (R Z5673 u38 38) u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5177 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6022,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z7254 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4239,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1167,(R (R Z5320 u48 48) u91 91),Z1167,Z1167⟩,⟨Z2068,Z6426,Z2068,Z2068⟩,⟨(R u121 Z2930 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R (R Z5485 u45 45) u91 91),Z1338,Z1338⟩,⟨(R Z2267 u48 48),Z6787,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3256,(R (R Z7790 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4694,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1588 96),(R (R Z5692 u38 38) u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2608,(R (R Z7036 u64 64) u128 128),Z2608,Z2608⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z5204,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z6130 u94 94),Z1951,Z1951⟩,⟨(R u117 Z2780 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4288 u48 48),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R Z5358 u38 38),Z1198,Z1198⟩,⟨(R u42 Z2138 42),(R (R Z6529 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2974 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4486 u38 38) u48 48),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1404,(R Z5507 u91 91),Z1404,Z1404⟩,⟨(R Z2342 u110 110),(R Z6845 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R (R Z7841 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z888,Z5072,Z888,Z888⟩,⟨(R u65 Z1692 65),(R Z5799 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7098,Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4159 u45 45),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z5232,Z1103,Z1103⟩,⟨(R u103 Z2008 103),Z6214,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7423,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4322 u38 38) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R Z5400 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,(R (R Z6626 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z3028 121),(R (R Z7686 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4606,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1453,(R Z5560 u45 45),Z1453,Z1453⟩,⟨(R u103 Z2444 103),Z6914,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3428⟩,⟨⟨Z922,(R Z5098 u91 91),Z922,Z922⟩,⟨(R Z1764 u106 106),(R Z5828 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,Z7145,Z2694,Z2694⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R Z5108 u48 48),Z938,Z938⟩,⟨(R Z1788 u39 39),(R Z5836 u45 45),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2701,(R (R Z7166 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z175,Z4168,Z175,Z175⟩,⟨Z1118,(R Z5252 u38 38),Z1118,Z1118⟩,⟨(R u103 Z2013 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7443 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4340 u45 45) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5416,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R (R Z6650 u64 64) u128 128),Z2217,Z2217⟩,⟨Z3072,Z7702,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z709 15),(R Z4634 u45 45),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1473 u61 61),(R Z5566 u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2498,(R (R Z6931 u64 64) u128 128),Z2498,Z2498⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5162,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z5867,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z7217 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4218,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1154,Z5302,Z1154,Z1154⟩,⟨(R (R Z2055 u39 39) u48 48),Z6358,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2904,Z7501,Z2904,Z2904⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4366 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1313 u58 58),(R (R Z5473 u45 45) u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7751 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4671 u48 48),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1565 15),(R Z5679 u38 38),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2582 u58 58),(R Z6992 u94 94),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5183,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,Z6046,Z1865,Z1865⟩,⟨(R u117 Z2749 117),Z7267,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4252,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1177,(R Z5328 u38 38),Z1177,Z1177⟩,⟨Z2076,(R Z6454 u94 94),Z2076,Z2076⟩,⟨(R u121 Z2935 121),Z7576,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4408,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,(R (R Z5491 u48 48) u91 91),Z1346,Z1346⟩,⟨Z2278,(R (R Z6805 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3261 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1640 96),(R Z5702 u38 38),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2623,(R (R Z7052 u64 64) u128 128),Z2623,Z2623⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3926 u38 38),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,(R (R Z5215 u48 48) u91 91),Z1076,Z1076⟩,⟨Z1966,(R (R Z6166 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2789 117),(R Z7353 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4296,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,Z5385,Z1211,Z1211⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6542 u94 94),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z3001 57),Z7640,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z644,(R Z4500 u38 38),Z644,Z644⟩,⟨(R Z1420 u32 32),(R Z5527 u38 38),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,(R (R Z6883 u64 64) u128 128),Z2401,Z2401⟩,Z3382⟩,⟨⟨Z899,(R Z5081 u48 48),Z899,Z899⟩,⟨Z1706,Z5813,Z1706,Z1706⟩,⟨Z2671,(R (R Z7117 u64 64) u128 128),Z2671,Z2671⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z944,Z5114,Z944,Z944⟩,⟨(R u103 Z1797 103),(R Z5842 u48 48),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2706,(R Z7178 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z186 1),Z4176,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R (R Z5285 u45 45) u48 48),Z1125,Z1125⟩,⟨(R u103 Z2020 103),Z6246,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2869,Z7458,Z2869,Z2869⟩⟩,⟨⟨(R Z461 u14 14),(R Z4348 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5424 u48 48) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,⟨Z3086,(R (R Z7722 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z713 15),(R Z4646 u45 45),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1495 u94 94),(R Z5571 u48 48),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6937,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5167 u45 45),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7236,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4226 u48 48),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1158,Z5307,Z1158,Z1158⟩,⟨(R u103 Z2060 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2909 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z546,(R Z4376 u38 38),Z546,Z546⟩,⟨Z1328,(R Z5477 u91 91),Z1328,Z1328⟩,⟨(R u42 Z2244 42),Z6751,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1569 15),(R (R Z5683 u38 38) u45 45),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2599,(R (R Z7008 u64 64) u128 128),Z2599,Z2599⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z5191,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z6094,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R (R Z7282 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),Z4259,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,Z5334,Z1181,Z1181⟩,⟨(R u121 Z2121 121),Z6486,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4420,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R Z5496 u91 91),Z1363,Z1363⟩,⟨(R Z2290 u106 106),(R (R Z6817 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3341,(R (R Z7822 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4728,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5790 u45 45),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4130 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R Z5221 u91 91),Z1090,Z1090⟩,⟨Z1973,Z6178,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4304,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1217 96),(R Z5392 u45 45),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R (R Z6566 u64 64) u94 94) u128 128),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3011 57),(R Z7649 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4512 u38 38),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1435,(R Z5551 u45 45),Z1435,Z1435⟩,⟨Z2430,Z6895,Z2430,Z2430⟩,Z3417⟩,⟨⟨Z908,Z5087,Z908,Z908⟩,⟨Z1741,(R (R Z5819 u45 45) u48 48),Z1741,Z1741⟩,⟨Z2675,(R Z7128 u94 94),Z2675,Z2675⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R Z5132 u38 38),Z966,Z966⟩,⟨Z1805,(R Z5847 u48 48),Z1805,Z1805⟩,⟨Z2713,(R Z7192 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,(R Z5289 u45 45),Z1129,Z1129⟩,⟨(R u103 Z2024 103),Z6270,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2883 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4354 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1289,(R Z5430 u91 91),Z1289,Z1289⟩,⟨Z2228,(R (R Z6688 u64 64) u128 128),Z2228,Z2228⟩,⟨Z3094,(R Z7735 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z717 15),(R Z4654 u48 48),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6946,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5172 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7243,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4236,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1163,(R (R Z5315 u38 38) u91 91),Z1163,Z1163⟩,⟨(R u103 Z2065 103),(R Z6410 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),Z7536,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4393 u48 48),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),(R (R Z5482 u45 45) u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2252,(R (R Z6778 u64 64) u128 128),Z2252,Z2252⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4684,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u15 Z1573 15),(R (R Z5688 u38 38) u48 48),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2605,(R (R Z7026 u64 64) u128 128),Z2605,Z2605⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3881,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z5199,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6114,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7297 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z347 4),Z4278,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1189,(R Z5354 u38 38),Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z6501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z7597,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4482 u38 38) u45 45),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,(R Z5502 u91 91),Z1396,Z1396⟩,⟨(R Z2294 u106 106),(R (R Z6828 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3355,(R (R Z7832 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z5066 u48 48),Z882,Z882⟩,⟨Z1659,(R Z5796 u48 48),Z1659,Z1659⟩,⟨Z2661,(R (R Z7094 u64 64) u128 128),Z2661,Z2661⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4156,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,(R Z5228 u48 48),Z1099,Z1099⟩,⟨(R u103 Z2004 103),Z6206,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2821 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z5397 u48 48),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,(R (R Z6597 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4596 u48 48),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1444 u91 91),Z5556,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 Z2438 103),(R Z6907 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3424⟩,⟨⟨Z915,(R (R Z5094 u45 45) u91 91),Z915,Z915⟩,⟨Z1761,(R Z5824 u45 45),Z1761,Z1761⟩,⟨Z2690,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2690,Z2690⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5157 u45 45),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5859,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,Z7202,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R Z5295 u48 48),Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R Z6310 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2895,(R (R Z7488 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z506 15),(R Z4358 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1305,(R (R Z5448 u38 38) u91 91),Z1305,Z1305⟩,⟨Z2235,(R (R Z6710 u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3101 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4662 u48 48),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u62 Z1518 62),(R Z5674 u38 38),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3860,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z5178,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4240,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1169,(R Z5322 u91 91),Z1169,Z1169⟩,⟨Z2070,Z6430,Z2070,Z2070⟩,⟨(R u121 Z2931 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4400,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),(R (R Z5487 u45 45) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2273,(R (R Z6792 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3257,(R (R Z7795 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u96 Z803 96),Z4696,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1594,(R Z5695 u38 38),Z1594,Z1594⟩,⟨Z2609,Z7040,Z2609,Z2609⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z5207,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6142,Z1954,Z1954⟩,⟨(R u117 Z2782 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z5360 u38 38),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2140 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2976 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4488 u38 38) u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1410,(R Z5523 u38 38),Z1410,Z1410⟩,⟨(R Z2344 u110 110),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,(R (R Z7842 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z890,(R Z5073 u91 91),Z890,Z890⟩,⟨(R u65 Z1694 65),(R Z5801 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7099,Z2666,Z2666⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4160 u45 45),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨(R u103 Z2009 103),Z6222,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2836 117),Z7425,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4323 u38 38) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z5402 u48 48),Z1231,Z1231⟩,⟨Z2212,(R (R Z6628 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z3036 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4608,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1469 u61 61),(R Z5561 u45 45),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2450 u79 79),(R (R Z6916 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3465⟩,⟨⟨Z924,(R Z5101 u91 91),Z924,Z924⟩,⟨Z1765,(R Z5829 u45 45),Z1765,Z1765⟩,⟨Z2695,Z7150,Z2695,Z2695⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5109,Z940,Z940⟩,⟨Z1789,(R Z5838 u48 48),Z1789,Z1789⟩,⟨Z2703,(R (R Z7171 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z176 1),Z4170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R Z5277 u45 45),Z1121,Z1121⟩,⟨(R u103 Z2014 103),Z6234,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2847 117),(R Z7444 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4342 u48 48) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z5419 u38 38) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R (R Z6652 u64 64) u128 128),Z2219,Z2219⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7704 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4636 u45 45),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1484,(R Z5567 u48 48),Z1484,Z1484⟩,⟨(R (R Z2501 u110 110) u128 128),Z6933,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z5164,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z7220,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4220,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1155,Z5303,Z1155,Z1155⟩,⟨(R u103 Z2057 103),(R Z6362 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2906 u128 128),Z7509,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4367 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1316,(R (R Z5474 u48 48) u91 91),Z1316,Z1316⟩,⟨Z2240,Z6722,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4672 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1566,(R (R (R Z5680 u38 38) u45 45) u48 48),Z1566,Z1566⟩,⟨(R Z2585 u58 58),(R Z6998 u94 94),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,Z5184,Z1018,Z1018⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z7269,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z334,(R Z4254 u91 91),Z334,Z334⟩,⟨Z1178,Z5331,Z1178,Z1178⟩,⟨Z2082,Z6470,Z2082,Z2082⟩,⟨(R u121 Z2936 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4410,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,(R (R Z5493 u48 48) u91 91),Z1347,Z1347⟩,⟨Z2285,(R Z6808 u94 94),Z2285,Z2285⟩,⟨Z3263,(R (R Z7817 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1649 96),(R Z5704 u38 38),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R (R Z7067 u64 64) u128 128),Z2634,Z2634⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4122,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1081,(R Z5217 u91 91),Z1081,Z1081⟩,⟨Z1969,(R (R Z6168 u64 64) u128 128),Z1969,Z1969⟩,⟨(R Z2805 u126 126),(R Z7359 u94 94),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z372 68),Z4298,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1212,Z5386,Z1212,Z1212⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6546 u94 94),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z3002 57),Z7641,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z645,(R Z4502 u38 38),Z645,Z645⟩,⟨(R u96 Z1431 96),(R Z5528 u38 38),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2420 15),Z6886,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3412⟩,⟨⟨Z901,Z5082,Z901,Z901⟩,⟨Z1712,Z5815,Z1712,Z1712⟩,⟨Z2672,Z7120,Z2672,Z2672⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z5129 u38 38),Z950,Z950⟩,⟨Z1799,(R Z5843 u48 48),Z1799,Z1799⟩,⟨Z2707,Z7179,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z202 65),Z4178,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),(R Z5286 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2021 103),(R Z6254 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2878,(R (R Z7460 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z467 78),(R Z4350 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1280 121),(R Z5425 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,⟨Z3088,(R (R Z7726 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z714 15),(R Z4648 u45 45),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1496 u94 94),Z5573,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2505 u128 128),Z6940,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5168 u45 45),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4228 u48 48),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1160,Z5309,Z1160,Z1160⟩,⟨(R u103 Z2061 103),(R (R Z6400 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2910 u128 128),(R Z7522 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4386,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R Z5478 u91 91),Z1329,Z1329⟩,⟨(R u42 Z2245 42),Z6753,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3211,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R u15 Z1570 15),(R (R Z5684 u38 38) u45 45),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2600,Z7011,Z2600,Z2600⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5193 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4265 u38 38),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,Z5336,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z7588 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4478 u38 38),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R Z5498 u91 91),Z1364,Z1364⟩,⟨(R Z2291 u106 106),Z6818,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3351,Z7825,Z3351,Z3351⟩⟩,⟨⟨Z859,Z5057,Z859,Z859⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5792 u45 45),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2649,Z7077,Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4132 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R Z5223 u38 38),Z1093,Z1093⟩,⟨(R Z1974 u110 110),Z6182,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4309,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),(R Z5393 u45 45),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4590 u45 45),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,(R Z5552 u48 48),Z1436,Z1436⟩,⟨(R u103 Z2432 103),(R (R Z6900 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3418⟩,⟨⟨Z911,(R Z5088 u91 91),Z911,Z911⟩,⟨Z1744,(R (R Z5820 u45 45) u48 48),Z1744,Z1744⟩,⟨Z2677,(R Z7129 u94 94),Z2677,Z2677⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z5134 u38 38),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1808 103),(R Z5849 u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2714,Z7193,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z212 65),Z4192,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1130,(R Z5291 u45 45),Z1130,Z1130⟩,⟨(R u103 Z2025 103),Z6282,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2885 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R Z4355 u91 91),Z493,Z493⟩,⟨Z1299,(R (R Z5445 u38 38) u91 91),Z1299,Z1299⟩,⟨Z2230,Z6702,Z2230,Z2230⟩,⟨Z3098,(R Z7736 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z718 15),(R Z4656 u48 48),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1505,Z5585,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5174 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z6006,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z4237,Z277,Z277⟩,⟨Z1164,(R Z5318 u91 91),Z1164,Z1164⟩,⟨(R u103 Z2066 103),Z6414,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2927 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4394 u48 48),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),(R (R Z5483 u45 45) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2256 42),Z6781,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7781 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4690,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1581 96),(R (R Z5689 u38 38) u48 48),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2606,(R (R Z7030 u64 64) u128 128),Z2606,Z2606⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3882,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1059 117),(R Z5200 u45 45),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z6118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z7298,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4282 u45 45),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1192,(R (R Z5355 u38 38) u45 45),Z1192,Z1192⟩,⟨(R Z2131 u106 106),Z6510,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z7602,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,(R (R Z4483 u38 38) u45 45),Z595,Z595⟩,⟨Z1398,(R Z5503 u91 91),Z1398,Z1398⟩,⟨Z2334,(R (R Z6838 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3357,Z7835,Z3357,Z3357⟩⟩,⟨⟨Z885,Z5067,Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z5797 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7096,Z2662,Z2662⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4157 u45 45),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,Z5229,Z1100,Z1100⟩,⟨(R u103 Z2005 103),Z6210,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2833 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5398 u48 48),Z1224,Z1224⟩,⟨Z2204,(R (R Z6598 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u121 Z3026 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4599,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1447,Z5558,Z1447,Z1447⟩,⟨Z2439,Z6908,Z2439,Z2439⟩,Z3425⟩,⟨⟨Z916,(R (R Z5095 u48 48) u91 91),Z916,Z916⟩,⟨(R Z1762 u106 106),(R Z5825 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2691,Z7140,Z2691,Z2691⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z5158 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5861,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,(R Z7205 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z219 65),Z4200,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R Z5297 u48 48),Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R (R Z6346 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2897,(R Z7491 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z512 15),(R Z4359 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1310 u58 58),(R (R Z5450 u38 38) u91 91),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2236,(R (R Z6712 u64 64) u128 128),Z2236,Z2236⟩,⟨Z3102,(R Z7743 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z722 15),(R Z4664 u48 48),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5675 u38 38),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2560,(R (R Z6981 u64 64) u128 128),Z2560,Z2560⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z5179,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z7260,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4242,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1172,(R Z5323 u91 91),Z1172,Z1172⟩,⟨Z2071,Z6442,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7565 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4402,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R (R Z5488 u48 48) u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2274,Z6793,Z2274,Z2274⟩,⟨(R Z3258 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4698,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5698 u38 38),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2610,Z7045,Z2610,Z2610⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5208 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u117 Z2783 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4291,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),(R Z5362 u38 38),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6532 u64 64) u128 128),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z2981 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4490 u38 38),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1415 u32 32),(R (R Z5524 u38 38) u45 45),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u110 110),(R (R Z6855 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3376,(R (R Z7847 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z892,Z5074,Z892,Z892⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R (R Z7106 u64 64) u128 128),Z2667,Z2667⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4162 u48 48),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R Z5249 u38 38),Z1108,Z1108⟩,⟨(R u103 Z2010 103),Z6226,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2843 117),Z7428,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4324 u38 38) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5407,Z1235,Z1235⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,⟨(R u121 Z3037 121),(R Z7688 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4620,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1470 u61 61),(R Z5562 u45 45),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2485,Z6917,Z2485,Z2485⟩,Z3469⟩,⟨⟨Z928,(R Z5103 u38 38),Z928,Z928⟩,⟨Z1773,(R Z5831 u45 45),Z1773,Z1773⟩,⟨Z2697,(R (R Z7151 u64 64) u128 128),Z2697,Z2697⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,Z5111,Z941,Z941⟩,⟨(R u103 Z1792 103),(R Z5839 u48 48),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2704,(R (R Z7172 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z180 1),Z4172,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R Z5278 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2016 103),Z6238,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7450 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4344 u48 48) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5422 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R Z6670 u64 64) u128 128),Z2220,Z2220⟩,⟨(R (R Z3074 u58 58) u64 64),Z7707,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4638 u45 45),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1485,(R Z5568 u48 48),Z1485,Z1485⟩,⟨(R Z2502 u110 110),Z6934,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z5165 u45 45) u48 48),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4222 u45 45),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1156,Z5304,Z1156,Z1156⟩,⟨(R u103 Z2058 103),Z6378,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2907 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4368 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1317,(R Z5475 u91 91),Z1317,Z1317⟩,⟨Z2241,(R (R Z6730 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4674,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1567 15),(R (R Z5681 u38 38) u45 45),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2597,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2597,Z2597⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z5186,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6062 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4256 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R Z5332 u45 45),Z1179,Z1179⟩,⟨Z2083,Z6473,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7578 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4412,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R Z5494 u91 91),Z1349,Z1349⟩,⟨Z2287,Z6809,Z2287,Z2287⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5706 u38 38),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2635,Z7069,Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4124,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R Z5218 u91 91),Z1087,Z1087⟩,⟨(R Z1971 u110 110),Z6170,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),Z4302,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),Z5389,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2151 42),(R Z6562 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3003 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4504 u38 38),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1432 96),(R Z5529 u38 38),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2428,Z6888,Z2428,Z2428⟩,Z3413⟩,⟨⟨Z903,Z5084,Z903,Z903⟩,⟨(R Z1735 u38 38),(R (R Z5817 u45 45) u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2673,Z7123,Z2673,Z2673⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R (R Z5130 u38 38) u45 45),Z956,Z956⟩,⟨(R u103 Z1802 103),(R Z5844 u48 48),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2709,Z7185,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z206 65),Z4186,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),(R Z5287 u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2022 103),Z6258,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2880 u64 64),Z7463,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4352 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),(R Z5427 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R (R Z6685 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3092,(R (R Z7731 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z715 15),(R Z4650 u48 48),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1497 u94 94),Z5574,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6943,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3839,Z35,Z35⟩,⟨(R u4 Z990 4),(R Z5169 u45 45),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z7238 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4230,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1161,Z5311,Z1161,Z1161⟩,⟨(R u103 Z2062 103),Z6402,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2911 u128 128),(R Z7528 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4390 u45 45),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R Z5480 u91 91),Z1330,Z1330⟩,⟨(R u42 Z2246 42),Z6755,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4682,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1571,(R (R Z5686 u38 38) u45 45),Z1571,Z1571⟩,⟨Z2601,(R (R Z7015 u64 64) u128 128),Z2601,Z2601⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z5194,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6100 u64 64) u128 128),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7291 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4266 u38 38),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1185,Z5337,Z1185,Z1185⟩,⟨(R u121 Z2125 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z7589 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4480 u38 38),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R Z5499 u91 91),Z1367,Z1367⟩,⟨(R Z2292 u106 106),Z6823,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3352,(R (R Z7826 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z864,Z5059,Z864,Z864⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5793 u45 45),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2659,(R (R Z7081 u64 64) u128 128),Z2659,Z2659⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4134,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1094,Z5226,Z1094,Z1094⟩,⟨(R Z1975 u110 110),Z6186,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1221,(R Z5394 u45 45),Z1221,Z1221⟩,⟨Z2194,Z6578,Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4592 u45 45),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1438 96),Z5553,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2433,Z6901,Z2433,Z2433⟩,Z3420⟩,⟨⟨Z913,(R (R Z5090 u38 38) u91 91),Z913,Z913⟩,⟨Z1750,(R (R Z5822 u45 45) u48 48),Z1750,Z1750⟩,⟨Z2680,(R Z7132 u94 94),Z2680,Z2680⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),(R Z5135 u38 38),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,(R Z5851 u48 48),Z1815,Z1815⟩,⟨Z2715,Z7199,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),(R Z4194 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,(R Z5292 u48 48),Z1134,Z1134⟩,⟨(R u103 Z2026 103),Z6286,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2891,(R (R Z7482 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z499 15),(R Z4356 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1300,(R (R (R Z5446 u38 38) u45 45) u91 91),Z1300,Z1300⟩,⟨Z2233,(R (R Z6708 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3099 u128 128),(R Z7738 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4658 u48 48),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u62 Z1507 62),(R (R Z5672 u38 38) u45 45),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6964,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5175 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z6018,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7248 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z4238,Z281,Z281⟩,⟨Z1165,(R (R Z5319 u45 45) u91 91),Z1165,Z1165⟩,⟨Z2067,Z6422,Z2067,Z2067⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7541,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4396 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),(R (R Z5484 u45 45) u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2258 42),Z6784,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3237 u61 61),(R (R Z7786 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z799 78),Z4692,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1583 96),(R (R Z5690 u38 38) u48 48),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2607,(R (R Z7035 u64 64) u128 128),Z2607,Z2607⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z5201 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6126,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7304,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4286 u48 48),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R (R Z5356 u38 38) u48 48),Z1195,Z1195⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6526,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2945 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,(R (R Z4484 u38 38) u45 45),Z599,Z599⟩,⟨Z1403,(R Z5505 u91 91),Z1403,Z1403⟩,⟨Z2336,(R Z6839 u94 94),Z2336,Z2336⟩,⟨Z3359,(R (R Z7836 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z887,Z5070,Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5798 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z7097 u94 94),Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4158 u45 45),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5231,Z1101,Z1101⟩,⟨(R u103 Z2007 103),Z6213,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2834 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4321 u38 38) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),(R Z5399 u48 48),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R (R Z6600 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z3027 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4602,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1450,(R (R Z5559 u45 45) u48 48),Z1450,Z1450⟩,⟨(R u103 Z2441 103),Z6910,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3427⟩,⟨⟨Z917,(R Z5096 u91 91),Z917,Z917⟩,⟨(R Z1763 u106 106),(R Z5827 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,(R (R Z7144 u64 64) u128 128),Z2693,Z2693⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z5159,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5863,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,(R Z4206 u38 38),Z225,Z225⟩,⟨Z1151,Z5299,Z1151,Z1151⟩,⟨Z2030,(R (R Z6348 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2898,Z7492,Z2898,Z2898⟩⟩,⟨⟨Z517,(R Z4360 u91 91),Z517,Z517⟩,⟨(R Z1311 u58 58),(R (R Z5451 u38 38) u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2237,Z6716,Z2237,Z2237⟩,⟨(R Z3103 u128 128),(R Z7745 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4669 u48 48),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1553,(R Z5676 u38 38),Z1553,Z1553⟩,⟨Z2576,Z6983,Z2576,Z2576⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3862,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z5180,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z6038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z7262,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4244,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1175,(R Z5324 u91 91),Z1175,Z1175⟩,⟨Z2072,(R (R Z6446 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4404,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1343,(R (R Z5489 u48 48) u91 91),Z1343,Z1343⟩,⟨Z2275,Z6795,Z2275,Z2275⟩,⟨(R Z3259 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨(R u96 Z1637 96),(R Z5699 u38 38),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2611,Z7047,Z2611,Z2611⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3914 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z5213 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4292,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),(R Z5382 u45 45),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6533 u94 94),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7631 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4492 u38 38),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1418,(R (R Z5525 u38 38) u48 48),Z1418,Z1418⟩,⟨(R Z2346 u110 110),(R (R Z6873 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3378,(R (R Z7848 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z895,Z5079,Z895,Z895⟩,⟨(R u65 Z1700 65),Z5807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7108 u94 94),Z2668,Z2668⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4164 u48 48),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,(R (R Z5250 u38 38) u45 45),Z1114,Z1114⟩,⟨(R u103 Z2011 103),(R (R Z6229 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7433 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4334 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5411,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6642,Z2214,Z2214⟩,⟨(R u121 Z3039 121),(R Z7695 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4622 u45 45) u48 48),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1471 u61 61),(R Z5563 u45 45),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2487,Z6923,Z2487,Z2487⟩,Z3470⟩,⟨⟨Z930,Z5106,Z930,Z930⟩,⟨Z1779,(R Z5832 u45 45),Z1779,Z1779⟩,⟨Z2698,(R (R Z7157 u64 64) u128 128),Z2698,Z2698⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35148 ok35148)
