import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s29855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 1144052855897833524) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1153009475469443092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622460577) (lf 140751984590908) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646737) (lf 3473751) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 82470016352278) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 1044917583901851670) (lf 14027415751) (lf 14027415751)) (lf 811051)) (node (node (lf 10403094675) (lf 1035922479140667399) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1153003977374351372) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352149) (lf 7010555469509138186272) (lf 14564352149) (lf 14564352149)) (lf 141303419314353)) (node (node (lf 14832377997) (lf 138553498574944) (lf 14832377997) (lf 14832377997)) (node (lf 173726931255340) (lf 1153006176531857422) (lf 173726931255340) (lf 173726931255340)) (node (lf 12765696388194831515674) (lf 8560081975002093977638) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2072827))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 9372026955618059157562) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1153025968144105492) (lf 14027399365) (lf 14027399365)) (node (lf 15839592612) (lf 1153040264614051902) (lf 15839592612) (lf 15839592612))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 138003608813606) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159878) (lf 1153040261929697302) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 7584194605)) (node (node (lf 1253525) (lf 138550142418949) (lf 1253525) (lf 1253525)) (node (lf 16577405079) (lf 7674638245168773726220) (lf 16577405079) (lf 16577405079)) (node (lf 47834326425623) (lf 1044923081459990560) (lf 47834326425623) (lf 47834326425623)) (lf 811059)) (node (node (lf 4228079631) (lf 139654889267326) (lf 4228079631) (lf 4228079631)) (node (lf 12819308721) (lf 7674638246268285353998) (lf 12819308721) (lf 12819308721)) (node (lf 15101305051) (lf 8560118009296671146032) (lf 15101305051) (lf 15101305051)) (lf 141304358887647))) (node (node (node (lf 122887) (lf 3309881) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 1135043459901489238) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 7010456384819777716246) (lf 1663171) (lf 1663171)) (node (lf 1108013067185733798) (lf 140752388145222) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 3154239499) (lf 3539307) (lf 3154239499) (lf 3154239499)) (node (lf 62125695672361) (lf 127550328954940) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432137) (lf 1153012774407028762) (lf 14027432137) (lf 14027432137)) (lf 8523735143)) (node (node (lf 5972893717) (lf 1008908580172857402) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 1153029266142167052) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116066455) (lf 999913477223612448) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679)) (node (node (lf 3422871587) (lf 1144052855360962604) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 999906878945787918) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 1153049059767681072) (lf 15101321435) (lf 15101321435)) (lf 141303956250849))) (node (node (node (lf 335889) (lf 3293509) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 1144052860461236344) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 1153012774138593302) (lf 112713566560397) (lf 112713566560397)) (lf 16712081641)) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 140752253116508) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 999917874867535898) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13577312605488510992464)) (node (node (lf 3959644179) (lf 1144026464598868044) (lf 3959644179) (lf 3959644179)) (node (lf 33539064422427) (lf 6789077437138304417806) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384969) (lf 7010591500505180471332) (lf 14564384969) (lf 14564384969)) (lf 113643491687329514818043960)) (node (node (lf 12148088997) (lf 1135033561612337198) (lf 12148088997) (lf 12148088997)) (node (lf 1646789) (lf 1153049057485979662) (lf 1646789) (lf 1646789)) (node (lf 1585320401054597152) (lf 999920075904090168) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260681)))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 8855401027962940342330) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 999890386673778708) (lf 5973286983) (lf 5973286983)) (node (lf 9445746397716005191840) (lf 17181687868) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 1130491477735243802) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 999903580947726358) (lf 16040730823) (lf 16040730823)) (lf 2056429)) (node (node (lf 12013723795) (lf 138550008913964) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 720652910220017676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836805) (lf 8560081971703559094304) (lf 14832836805) (lf 14832836805)) (lf 9445818464107210014896)) (node (node (lf 120957017735316) (lf 138553901228134) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341883) (lf 7010483402019495477262) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 1153022670817132582) (lf 122610245001371) (lf 122610245001371)) (lf 1153060609606910172))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 8855401037858544992332) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 999913476418306068) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 140752388079678) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105904783) (lf 140754334122032) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978771065127054) (lf 1044957169407819798) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16175177933)) (node (node (lf 5838675991) (lf 963869285364187188) (lf 5838675991) (lf 5838675991)) (node (lf 12819161239) (lf 7674674273965792755724) (lf 12819161239) (lf 12819161239)) (node (lf 122610110882003) (lf 8117423164328507850784) (lf 122610110882003) (lf 122610110882003)) (lf 2023635)) (node (node (lf 1288063580033433614) (lf 6862999537914772619308) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 17248542897) (lf 999900281875922958) (lf 17248542897) (lf 17248542897)) (node (lf 139103053766861) (lf 140749300006960) (lf 139103053766861) (lf 139103053766861)) (lf 9445881521099733975230))) (node (node (node (lf 1171591) (lf 3473723) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1135039062123348058) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 1153006177068728342) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243881) (lf 999920077514702928) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 783705509597364358) (lf 3441009) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 138003609010238) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206729) (lf 999900282681229338) (lf 15101206729) (lf 15101206729)) (lf 17114734831)) (node (node (lf 10268893333) (lf 138550947823621) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1153040261258608652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 1153040262600785952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2040055)) (node (node (lf 11476983971) (lf 8043618181331607306286) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8117504219226196017166) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 140749836877880) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506747171700960))) (node (node (node (lf 598057) (lf 3227975) (lf 598057) (lf 598057)) (node (lf 97318390292645) (lf 140754333827084) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 999895884366217238) (lf 114912724033677) (lf 114912724033677)) (lf 16712016041)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 5903597691702104670220) (lf 3959840803) (lf 3959840803)) (node (lf 6107586579) (lf 1044957169676255258) (lf 6107586579) (lf 6107586579)) (lf 13577312604388730732592)) (node (node (lf 12550627467) (lf 138552827502678) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 7969669057857863204878) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 140748494700580) (lf 136903762043081) (lf 136903762043081)) (lf 136905775456473)) (node (node (lf 56628003282983) (lf 9372062977818008420398) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664485213765386246) (lf 7674521155976508391444) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025179345) (lf 1153049060304551992) (lf 123710025179345) (lf 123710025179345)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1135026965347778618) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 7010591491709087449108) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 1153030369009254462) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3359067) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 87967574491168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 999906879482658838) (lf 16040730767) (lf 16040730767)) (lf 1958091)) (node (node (lf 7748434236364146507923) (lf 963865986829303854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217803412) (lf 999887087601975308) (lf 101167217803412) (lf 101167217803412)) (node (lf 120960776290500) (lf 7674674284960909033504) (lf 120960776290500) (lf 120960776290500)) (lf 9445818463007429755056)) (node (node (lf 2214813719) (lf 138554572144647) (lf 2214813719) (lf 2214813719)) (node (lf 17114325179) (lf 999887087736193038) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1153025969352065062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089087))) (node (node (node (lf 106501) (lf 3211569) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 1135033563625603148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 1153042460818767892) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 1153035866970128452) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11610988683) (lf 3457383) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 104460248924220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 6789122479731647971354) (lf 62127843418185) (lf 62127843418185)) (lf 1941677)) (node (node (lf 963853893275631750) (lf 138550545801268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855785096216887446) (lf 855760899175579660) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610110881943) (lf 7674728328156437577760) (lf 122610110881943) (lf 122610110881943)) (lf 1728691)) (node (node (lf 1297089471455625232) (lf 1135009372221947948) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248493729) (lf 140747018305550) (lf 17248493729) (lf 17248493729)) (node (lf 16980386013) (lf 1153029268558086192) (lf 16980386013) (lf 16980386013)) (lf 141304358969585))) (node (node (node (lf 57349) (lf 3244349) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 1135039062526001248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7010483406417541988374) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757367775272) (lf 1153042465382170712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 140754334302278) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 7674701303260138422298) (lf 16174948497) (lf 16174948497)) (lf 1958119)) (node (node (lf 10805780629) (lf 1144016568389681157) (lf 10805780629) (lf 10805780629)) (node (lf 1515689) (lf 1153049057351761932) (lf 1515689) (lf 1515689)) (node (lf 66526963769431) (lf 1044957170078908448) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975)) (node (node (lf 1351717) (lf 9150422825756193669166) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 8117540248023215046670) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 8117450199120411656248) (lf 1843297) (lf 1843297)) (lf 3260675))) (node (node (node (lf 1384583) (lf 3457357) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 78071969841166) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8560117995003019984918) (lf 130305886822541) (lf 130305886822541)) (lf 909421)) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1152999579327774732) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 6789140497428692369440) (lf 1728659) (lf 1728659)) (lf 141303419363505)) (node (node (lf 10805797013) (lf 138553095921754) (lf 10805797013) (lf 10805797013)) (node (lf 102816351084699) (lf 1153003977508569102) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 1153029267752779812) (lf 15101272217) (lf 15101272217)) (lf 1153058410315186392)) (node (node (lf 10847144907794660253702) (lf 1135009372758818868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736550504384708614) (lf 1153006176934510612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025113761) (lf 140750642249788) (lf 123710025113761) (lf 123710025113761)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 9150620990736868098106) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 972858889278554132) (lf 13490512069) (lf 13490512069)) (node (lf 15906709669) (lf 8560226103384309628990) (lf 15906709669) (lf 15906709669))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 140754333990944) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845511) (lf 8117504223624242528278) (lf 16040845511) (lf 16040845511)) (lf 1663147)) (node (node (lf 1243022086067363844) (lf 1008901983103090734) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308711) (lf 1153011673955860492) (lf 12819308711) (lf 12819308711)) (node (lf 120960776175764) (lf 936836688792485920) (lf 120960776175764) (lf 120960776175764)) (lf 974947)) (node (node (lf 4228128791) (lf 138555109187704) (lf 4228128791) (lf 4228128791)) (node (lf 12819325103) (lf 999890386271125518) (lf 12819325103) (lf 12819325103)) (node (lf 1567305453124927564) (lf 1153040263003439142) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1720444884832075838))) (node (node (node (lf 1155205) (lf 3178809) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 1135026967226826838) (lf 3959808043) (lf 3959808043)) (node (lf 1679563) (lf 5903651740395191353366) (lf 1679563) (lf 1679563)) (node (lf 131407143297191) (lf 1153049061109858372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758734477) (lf 3359083) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 118753900298300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1153009475872096282) (lf 62128917192777) (lf 62128917192777)) (lf 1957999)) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287171734) (lf 1153025967607234572) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976631447) (lf 999907979665391648) (lf 122609976631447) (lf 122609976631447)) (lf 8121147495)) (node (node (lf 15100813457) (lf 1135030262943186988) (lf 15100813457) (lf 15100813457)) (node (lf 140750240546976) (lf 999903580410855438) (lf 140750240546976) (lf 140750240546976)) (node (lf 1810637) (lf 1153040263674527792) (lf 1810637) (lf 1810637)) (lf 141304224751857))) (node (node (node (lf 598023) (lf 3178821) (lf 598023) (lf 598023)) (node (lf 33538124898341) (lf 1135043460975231078) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 738672806287671318) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 1153049062720471132) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 122060287008856) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1153025968546758682) (lf 123709085556881) (lf 123709085556881)) (lf 1958063)) (node (node (lf 14563942553) (lf 1035940073541779532) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 5682272792713718054926) (lf 16711622825) (lf 16711622825)) (node (lf 12691792317210438467608) (lf 7010555471708161441828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 66527500640313)) (node (node (lf 10773132750418941878276) (lf 8855401021365870575662) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13758931139) (lf 999920073085517838) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 999913478834225208) (lf 53332287299617) (lf 53332287299617)) (lf 3383707))) (node (node (node (lf 1384581) (lf 3260753) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907620) (lf 138003608666132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 936831191234347030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007727)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 675616913946230796) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 8560027928508030550048) (lf 14698569923) (lf 14698569923)) (lf 141303419347153)) (node (node (lf 14832328853) (lf 1035951068658057312) (lf 14832328853) (lf 14832328853)) (node (lf 1126002723126591642) (lf 7010456380421731205134) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 1153042461892509732) (lf 1794139) (lf 1794139)) (lf 1153058409375531192)) (node (node (lf 127005338443943) (lf 1135030263480057908) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 720657308266528788) (lf 14430036163) (lf 14430036163)) (node (lf 141302345474257) (lf 122059749982268) (lf 141302345474257) (lf 141302345474257)) (lf 3195157))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 8486421110491804434490) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 7010501419716539875348) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 122060555386940) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1384601) (lf 3490135) (lf 1384601) (lf 1384601)) (node (lf 26941189349391) (lf 137998776107030) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966989003) (lf 140747555176470) (lf 14966989003) (lf 14966989003)) (lf 614443)) (node (node (lf 12013707411) (lf 1035922481355735084) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 999883789067042828) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 7674638256163890004000) (lf 14832787653) (lf 14832787653)) (lf 132506789224625)) (node (node (lf 14832279693) (lf 138553498591328) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 6493974567954688507918) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1153018272770555942) (lf 122610379350219) (lf 122610379350219)) (lf 2089211))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1135043458022441018) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 999906879348441108) (lf 14564270277) (lf 14564270277)) (node (lf 15570862244) (lf 999920076306743358) (lf 15570862244) (lf 15570862244))) (node (node (lf 13624369291) (lf 3375457) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 140754334040102) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 999920073622388758) (lf 999913480043151502) (lf 999913480043151502)) (lf 7315497005)) (node (node (lf 12147957909) (lf 138550143131694) (lf 12147957909) (lf 12147957909)) (node (lf 12819259559) (lf 999895883695128588) (lf 12819259559) (lf 12819259559)) (node (lf 12618104419557713788998) (lf 140748226265120) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 679987)) (node (node (lf 4228046863) (lf 6641611587432091074604) (lf 4228046863) (lf 4228046863)) (node (lf 12819308705) (lf 999895883829346318) (lf 12819308705) (lf 12819308705)) (node (lf 14832853197) (lf 1153022671488221232) (lf 14832853197) (lf 14832853197)) (lf 141304358756543))) (node (node (node (lf 188423) (lf 3326265) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1144052858179534934) (lf 12550774955) (lf 12550774955)) (node (lf 1794251) (lf 7674539171474529533974) (lf 1794251) (lf 1794251)) (node (lf 1108016365720617126) (lf 1153049061244076102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695672337) (lf 17180680252) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206733) (lf 7010555466210603302938) (lf 15101206733) (lf 15101206733)) (lf 7449927727)) (node (node (lf 3825475609) (lf 1080966172666970119) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 999913475881435148) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571270) (lf 8560226086891635212320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114800375)) (node (node (lf 11208532131) (lf 1135006073821233198) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1153029266276384782) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 855785088431390776) (lf 15101321431) (lf 15101321431)) (lf 17249018097))) (node (node (node (lf 598033) (lf 3342661) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 16845135932) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 6789194535126662774806) (lf 121509793849485) (lf 121509793849485)) (lf 16175145161)) (node (node (lf 10805715087) (lf 3473785) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 140754334482524) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1153040262198132762) (lf 1728595) (lf 1728595)) (lf 13577312605488510992432)) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 7010438366023221690382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1153022670682914852) (lf 16711885015) (lf 16711885015)) (lf 13872496543862660726840)) (node (node (lf 12148121765) (lf 1135039059170557998) (lf 12148121765) (lf 12148121765)) (node (lf 1679557) (lf 5903633724897170210836) (lf 1679557) (lf 1679557)) (node (lf 12986944727638820388896) (lf 1153042463234687032) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9150548933142830039098) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1153012774004375572) (lf 7047028807) (lf 7047028807)) (node (lf 9445746397716005126304) (lf 140753058463804) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 84669039607834) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027382927) (lf 8560145016600784257046) (lf 14027382927) (lf 14027382927)) (lf 1941707)) (node (node (lf 14161207443) (lf 138550008930348) (lf 14161207443) (lf 14161207443)) (node (lf 101167217918116) (lf 7231844329804901122060) (lf 101167217918116) (lf 101167217918116)) (node (lf 14832836757) (lf 1153018272367902752) (lf 14832836757) (lf 14832836757)) (lf 8892402629997261095088)) (node (node (lf 120957017735308) (lf 138553901244518) (lf 120957017735308) (lf 120957017735308)) (node (lf 8523341871) (lf 7674566188674247294990) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 122056931246118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140754468946156))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1135024767532449868) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1153035863748902932) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 1153049060707205182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 101161714024504) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 140752387751958) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175177901)) (node (node (lf 10256777027746147745798) (lf 981883680853491719) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 8117396131735627300876) (lf 16577454247) (lf 16577454247)) (node (lf 119311441748119) (lf 999903581618815008) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 1318945) (lf 8486313016404165951532) (lf 1318945) (lf 1318945)) (node (lf 17248542881) (lf 8560117990604973473806) (lf 17248542881) (lf 17248542881)) (node (lf 14832853197) (lf 7674701315354766327856) (lf 14832853197) (lf 14832853197)) (lf 9445881521099197104318))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 1135043460169924698) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 6125039690877872898070) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1153042464845299792) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 140750239850558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 1153022670011826202) (lf 16174948553) (lf 16174948553)) (lf 1974511)) (node (node (lf 10805780631) (lf 138550948438074) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 999920072951300108) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061472918) (lf 999920074293477408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783975)) (node (node (lf 12013854883) (lf 8264979110216524578862) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 999913476015652878) (lf 14161600707) (lf 14161600707)) (node (lf 17114587355) (lf 999903583229427768) (lf 17114587355) (lf 17114587355)) (lf 3162371))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 1130485979371716622) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 1153018271696814102) (lf 130306960662733) (lf 130306960662733)) (lf 136905372803273)) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 6493893502061884063756) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 140752387784730) (lf 1761491) (lf 1761491)) (lf 132507192074449)) (node (node (lf 14698111115) (lf 1008926172358901850) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8117243010447808053262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043033) (lf 999903581887250468) (lf 136903762043033) (lf 136903762043033)) (lf 141303956185305)) (node (node (lf 10846892702916925472774) (lf 1144052855495180334) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 999881590580625428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345490649) (lf 122058541875260) (lf 141302345490649) (lf 141302345490649)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 8486511182484352008250) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 999900282278576148) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 7969930293024530235454) (lf 811075) (lf 811075))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 855771896774901792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966939847) (lf 1153029266813255702) (lf 14966939847) (lf 14966939847)) (lf 1958059)) (node (node (lf 1220629) (lf 981880382318559239) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 1153009474932572172) (lf 12819308723) (lf 12819308723)) (node (lf 120960776290452) (lf 999900283083882528) (lf 120960776290452) (lf 120960776290452)) (lf 974965)) (node (node (lf 2214813711) (lf 138554572333168) (lf 2214813711) (lf 2214813711)) (node (lf 1564847) (lf 1153009475066789902) (lf 1564847) (lf 1564847)) (node (lf 9224371956382669815962) (lf 999906880556400678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1720444884832141422))) (node (node (node (lf 172037) (lf 3244337) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1135039061183823948) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 1044957169273602068) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 999920076709396548) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 107758783856700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 7010483408616565243930) (lf 62128917192781) (lf 62128917192781)) (lf 16980484301)) (node (node (lf 1253401) (lf 1144013269854748679) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270054) (lf 122055186415628) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804250415303) (lf 8117450185926272122912) (lf 135804250415303) (lf 135804250415303)) (lf 137455463973042)) (node (node (lf 1319065) (lf 1135019267826745388) (lf 1319065) (lf 1319065)) (node (lf 17248428193) (lf 7674701296663068655630) (lf 17248428193) (lf 17248428193)) (node (lf 1843421) (lf 1153030368069730352) (lf 1843421) (lf 1843421)) (lf 17249067257))) (node (node (node (lf 139271) (lf 3309885) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 1135043460572577888) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 8117288050842128351254) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205487591464) (lf 140752388292696) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 138003609157712) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 7969849208440028119066) (lf 123709085556937) (lf 123709085556937)) (lf 16040911023)) (node (node (lf 12416393365) (lf 1144016568389681159) (lf 12416393365) (lf 12416393365)) (node (lf 1515673) (lf 7674512145478718750734) (lf 1515673) (lf 1515673)) (node (lf 66526426882073) (lf 140752387833888) (lf 66526426882073) (lf 66526426882073)) (lf 2023655)) (node (node (lf 88253503491431971867082756) (lf 1135009372356165678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459205866317692932) (lf 999917874062229518) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 53332555800657) (lf 999907981276004408) (lf 53332555800657) (lf 53332555800657)) (lf 3293443))) (node (node (node (lf 1646727) (lf 3490125) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 138003608616974) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 1153022669743390742) (lf 130306960629901) (lf 130306960629901)) (lf 893003)) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 6051198665889813790732) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 738678303845810208) (lf 14698602707) (lf 14698602707)) (lf 132507191877809)) (node (node (lf 10805797005) (lf 138553095569415) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078634) (lf 5903651735997144842254) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 999907979933827108) (lf 16711885001) (lf 16711885001)) (lf 1153058410315186360)) (node (node (lf 10847144907794593103878) (lf 1135019268363616308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 6051252713483388846100) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490593) (lf 140750776483900) (lf 141302345490593) (lf 141302345490593)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1135033562417643578) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 122055723286548) (lf 14027399367) (lf 14027399367)) (node (lf 15637979301) (lf 1153035866567475262) (lf 15637979301) (lf 15637979301))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 90166597746724) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 999913476552523798) (lf 14966907023) (lf 14966907023)) (lf 1126030764565676202)) (node (node (lf 12147925139) (lf 1035923580867362862) (lf 12147925139) (lf 12147925139)) (node (lf 12819308695) (lf 1153012773467504652) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 972865486348320800) (lf 1761367) (lf 1761367)) (lf 974931)) (node (node (lf 4228128783) (lf 138555109204088) (lf 4228128783) (lf 4228128783)) (node (lf 17114325179) (lf 1153012773601722382) (lf 17114325179) (lf 17114325179)) (node (lf 191321466445914) (lf 140752387883046) (lf 191321466445914) (lf 191321466445914)) (lf 14093884496544902529086))) (node (node (node (lf 1220741) (lf 3211577) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 1135030265761759318) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 6493947550754970746902) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 999917877820325958) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 120952923586620) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 999889287564787738) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7584211047)) (node (node (lf 5972893719) (lf 981886979388424199) (lf 5972893719) (lf 5972893719)) (node (lf 1107989973884518550) (lf 7674728317161321299980) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118211661586583) (lf 1153030366995988512) (lf 118211661586583) (lf 118211661586583)) (lf 8121147479)) (node (node (lf 1843361) (lf 1135033561478119468) (lf 1843361) (lf 1843361)) (node (lf 140750240481440) (lf 8560145012202737745934) (lf 140750240481440) (lf 140750240481440)) (node (lf 2072797) (lf 999920075367219248) (lf 2072797) (lf 2072797)) (lf 17249050873))) (node (node (node (lf 204805) (lf 3195205) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 1144052859253276774) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 999889287296352278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 140753059430504) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 3375481) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 138003609223256) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 999907979262738458) (lf 132505178579089) (lf 132505178579089)) (lf 1974385)) (node (node (lf 14564139161) (lf 1080976068271767559) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 5903633721598635327502) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 999895885305741348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466164312)) (node (node (lf 11611185315) (lf 1135024765519183918) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 1153042460416114702) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401323098192) (lf 1153035866164822072) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178761))) (node (node (node (lf 1646725) (lf 3342673) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907596) (lf 140754333892628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 972859988790181910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909387)) (node (node (lf 1812111379) (lf 98965106622469) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 7231799293808627335180) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1153011675298037792) (lf 14698569875) (lf 14698569875)) (lf 141303419347121)) (node (node (lf 14832328845) (lf 1080987063388209157) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 7674539167076483022862) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388745191374922) (lf 140752387866660) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1040507)) (node (node (lf 15503532199) (lf 1135033562014990388) (lf 15503532199) (lf 15503532199)) (node (lf 15503777987) (lf 7674566191972782178324) (lf 15503777987) (lf 15503777987)) (node (lf 123709890896033) (lf 140751447654460) (lf 123709890896033) (lf 123709890896033)) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135019268766269498) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 999889287162134548) (lf 4899528773) (lf 4899528773)) (node (lf 9445746397716005191888) (lf 140752253059132) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1646745) (lf 3178841) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 138003608682518) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415695) (lf 7674701301061115166742) (lf 14027415695) (lf 14027415695)) (lf 109412288176133264657432618)) (node (node (lf 14161191059) (lf 1080958476085460999) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 1153006176397639692) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787605) (lf 7969786161343779700768) (lf 14832787605) (lf 14832787605)) (lf 141303419117745)) (node (node (lf 87971266199692) (lf 1144037459110920199) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341807) (lf 6789122473134578204686) (lf 4228341807) (lf 4228341807)) (node (lf 122610379350171) (lf 999900283486535718) (lf 122610379350171) (lf 122610379350171)) (lf 2056411))) (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 9372062984415078187066) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1153029266679037972) (lf 15638012101) (lf 15638012101)) (node (lf 15839297700) (lf 1153042463637340222) (lf 15839297700) (lf 15839297700))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 96763667513392) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074081079438) (lf 8560280124589605617686) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1974509)) (node (node (lf 1482901) (lf 138550143148078) (lf 1482901) (lf 1482901)) (node (lf 12819259543) (lf 1153018271025725452) (lf 12819259543) (lf 12819259543)) (node (lf 12618104419557713788950) (lf 7674701306558673305632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 111830139851395718072385586)) (node (node (lf 1288063580436119574) (lf 8855220876281263800364) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 17248542905) (lf 1153018271159943182) (lf 17248542905) (lf 17248542905)) (node (lf 16980353243) (lf 855780690384879664) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106334))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 1135030266030194778) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 999883789738131478) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 999917878491414608) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 17181925436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948557) (lf 999895884634652698) (lf 16174948557) (lf 16174948557)) (lf 8523735087)) (node (node (lf 5972959257) (lf 1080966174210916410) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1153035863212032012) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191327264458147414166) (lf 1153035864554209312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130791)) (node (node (lf 11476967587) (lf 7527109347266800336942) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1153030365788028942) (lf 5033746499) (lf 5033746499)) (node (lf 17114603743) (lf 122058139205688) (lf 17114603743) (lf 17114603743)) (lf 17249018081))) (node (node (node (lf 335897) (lf 3162439) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 76972458213388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 792716001816215574) (lf 121510062301381) (lf 121510062301381)) (lf 16175145129)) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 138004280361064) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 999920073890824218) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510795824)) (node (node (lf 12550627475) (lf 1080981565829988359) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 7305586271203111387150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 855774093315112996) (lf 14564384921) (lf 14564384921)) (lf 13872496542763149099064)) (node (node (lf 6641602578041397330052) (lf 9372026949020989390894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 6789077440436839301140) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1044957171689521208) (lf 123710025212121) (lf 123710025212121)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3178785) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1135024766324490298) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 999895884231999508) (lf 5436416069) (lf 5436416069)) (node (lf 9445746397715736690848) (lf 999907981678657598) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 138003608715290) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845521) (lf 1153025968278323222) (lf 16040845521) (lf 16040845521)) (lf 1941675)) (node (node (lf 12013756563) (lf 1144008871808172039) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918100) (lf 7674566187574735667212) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564237461) (lf 828750296393383968) (lf 14564237461) (lf 14564237461)) (lf 9445818464107209818288)) (node (node (lf 120956615032972) (lf 138554572144645) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564859) (lf 7969714093854136991758) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 140748628918310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140754468946140))) (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1135026966555738188) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 999917874464882708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798886) (lf 1153030369411907652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403384938639) (lf 138003608961080) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1153049058022850582) (lf 1712209) (lf 1712209)) (lf 2072813)) (node (node (lf 14429659287) (lf 138550545121285) (lf 14429659287) (lf 14429659287)) (node (lf 16577454231) (lf 999900281741705228) (lf 16577454231) (lf 16577454231)) (node (lf 122610110881991) (lf 8560145022098342395936) (lf 122610110881991) (lf 122610110881991)) (lf 2056403)) (node (node (lf 6509830169) (lf 1135006073687015468) (lf 6509830169) (lf 6509830169)) (node (lf 12416589985) (lf 1153022669206519822) (lf 12416589985) (lf 12416589985)) (node (lf 16980353243) (lf 999903582692556848) (lf 16980353243) (lf 16980353243)) (lf 9408965512754617893054))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1144052858447970394) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140427) (lf 6493974572352735019030) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642281) (lf 140752388227152) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3482023) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 140754334236734) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 122056125939738) (lf 16175079633) (lf 16175079633)) (lf 16175194287)) (node (node (lf 12416393367) (lf 138550947823623) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1153042460281896972) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 8560280130087163756576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783959)) (node (node (lf 12013887651) (lf 8486340039101441851438) (lf 12013887651) (lf 12013887651)) (node (lf 945866985711370435) (lf 8560226076996030562318) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114587351) (lf 1153025970560024632) (lf 17114587351) (lf 17114587351)) (lf 3195139))) (node (node (node (lf 1187975) (lf 3342663) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1130488178395004942) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 7674674279463350894614) (lf 121510062301325) (lf 121510062301325)) (lf 136905372803241)) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 1482931) (lf 7674485122781442850828) (lf 1482931) (lf 1482931)) (node (lf 1794259) (lf 1153049058291286042) (lf 1794259) (lf 1794259)) (lf 132507192074417)) (node (node (lf 14698373275) (lf 1080983766396960858) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 999881590177972238) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1153025969217847332) (lf 15101272265) (lf 15101272265)) (lf 141303956054201)) (node (node (lf 88859811084653856798556166) (lf 7527109350565335220276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1153003977911222292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 140750239547452) (lf 123710025179297) (lf 123710025179297)) (lf 3260685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135030263882711098) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1153022669609173012) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 8117504245614475083838) (lf 811043) (lf 811043))) (node (node (lf 10403029131) (lf 3440987) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 1130507970812559392) (lf 97318524510375) (lf 97318524510375)) (node (lf 13624729743) (lf 999907978994302998) (lf 13624729743) (lf 13624729743)) (lf 2056395)) (node (node (lf 1243006692703223812) (lf 981880385338818606) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606375) (lf 7010501415318493364236) (lf 12416606375) (lf 12416606375)) (node (lf 118761350267028) (lf 8560118000500578123808) (lf 118761350267028) (lf 118761350267028)) (lf 958547)) (node (node (lf 4228128795) (lf 1144046255204073479) (lf 4228128795) (lf 4228128795)) (node (lf 2089151) (lf 999889286759481358) (lf 2089151) (lf 2089151)) (node (lf 1810525) (lf 999907980068044838) (lf 1810525) (lf 1810525)) (lf 14093884496544902529086))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 1135043459230400588) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 140752387735572) (lf 6107521035) (lf 6107521035)) (node (lf 135805324288199) (lf 1153042464039993412) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3309929) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651726) (lf 108858295500860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 8117288053041151606810) (lf 53331750395921) (lf 53331750395921)) (lf 16980484269)) (node (node (lf 1677910037) (lf 918836587625283642) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270038) (lf 140746884087820) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441649815) (lf 999906880153747488) (lf 119311441649815) (lf 119311441649815)) (lf 8121131061)) (node (node (lf 15100813465) (lf 1135024765384966188) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 7969849201842958352398) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305037) (lf 999913478297354288) (lf 15101305037) (lf 15101305037)) (lf 17249067249))) (node (node (node (lf 204807) (lf 3350935) (lf 204807) (lf 204807)) (node (lf 26941055131685) (lf 1144052858850623584) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 999887088273063958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 1044957174105440348) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 140751447810128) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 999903581216161818) (lf 132505178579145) (lf 132505178579145)) (lf 2089199)) (node (node (lf 14563877013) (lf 1144016568994218042) (lf 14563877013) (lf 14563877013)) (node (lf 2039993) (lf 999880490666328078) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 1153049058693939232) (lf 66526963769417) (lf 66526963769417)) (lf 2023639)) (node (node (lf 10773096719422698307588) (lf 9371783754641110941742) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1459208065340948484) (lf 8560262105793049591822) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 53332555800609) (lf 1153030368606601272) (lf 53332555800609) (lf 53332555800609)) (lf 3416479))) (node (node (node (lf 1187973) (lf 3211601) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 140754333843470) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 882787994900594710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 892971)) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1532083) (lf 999880490532110348) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 7010501426313609642016) (lf 14430134467) (lf 14430134467)) (lf 132507057856721)) (node (node (lf 14832378011) (lf 138553095938138) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998078618) (lf 6493947546356924235790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 1153035864822644772) (lf 16711884953) (lf 16711884953)) (lf 1153058410315055288)) (node (node (lf 11342766243) (lf 1135024765921837108) (lf 11342766243) (lf 11342766243)) (node (lf 15503794375) (lf 6493974571253223391252) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 972891874627551292) (lf 123709890961617) (lf 123709890961617)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 9371981919621785370682) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 140747420958740) (lf 14564270279) (lf 14564270279)) (node (lf 15906414757) (lf 8117540274411494113342) (lf 15906414757) (lf 15906414757))) (node (node (lf 11476787339) (lf 3195229) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 140754334023716) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1153035863883120662) (lf 16040648847) (lf 16040648847)) (lf 1941613)) (node (node (lf 1220755) (lf 1080959575597105159) (lf 1220755) (lf 1220755)) (node (lf 16577454265) (lf 7010555458514021908492) (lf 16577454265) (lf 16577454265)) (node (lf 48934106587207) (lf 990879885126238240) (lf 48934106587207) (lf 48934106587207)) (lf 974899)) (node (node (lf 1812127759) (lf 139654889193477) (lf 1812127759) (lf 1812127759)) (node (lf 140200551866543) (lf 6789194530728616263694) (lf 140200551866543) (lf 140200551866543)) (node (lf 191321466445900) (lf 1153049059096592422) (lf 191321466445900) (lf 191321466445900)) (lf 141304358953183))) (node (node (node (lf 1351813) (lf 3227961) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 1135033564296691798) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 6789095455934860443670) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365787996358) (lf 1153042464174211142) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 14898978876) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078722576) (lf 1153011674895384602) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8523751535)) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 999906878811570188) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 7969930276531855818784) (lf 122609976533143) (lf 122609976533143)) (lf 8523800679)) (node (node (lf 1335331) (lf 1135039059036340268) (lf 1335331) (lf 1335331)) (node (lf 1153025970560958624) (lf 1153025967741452302) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 16980353229) (lf 1153042462697816112) (lf 16980353229) (lf 16980353229)) (lf 17249050865))) (node (node (node (lf 335877) (lf 3227973) (lf 335877) (lf 335877)) (node (lf 33538393350181) (lf 1135043461646319728) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1153011674626949142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789404873)) (node (node (lf 5436088337) (lf 3408249) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 140754334449752) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 999913476820959258) (lf 132506252353737) (lf 132506252353737)) (lf 62129856913457)) (node (node (lf 7969822190145161576596) (lf 138552156397644) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 6124994650483552600078) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1153018272636338212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 13872496543863466164280)) (node (node (lf 12148056227) (lf 1135026964542472238) (lf 12148056227) (lf 12148056227)) (node (lf 1614019) (lf 1044957168870948878) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098144) (lf 999917876880801848) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211529))) (node (node (node (lf 1253521) (lf 3359063) (lf 1253521) (lf 1253521)) (node (lf 1062944631225090188) (lf 1130488178931875862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 990874387568099350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909355)) (node (node (lf 1812127763) (lf 918828887084204039) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 7674521151578461880332) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 1153012774809681952) (lf 14832836819) (lf 14832836819)) (lf 132507057660081)) (node (node (lf 10805747853) (lf 1080987064931844192) (lf 10805747853) (lf 10805747853)) (node (lf 1423171021246464044) (lf 999883789201260558) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12765696388745191374874) (lf 6789194543922755797030) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1007707)) (node (node (lf 11745419427) (lf 1135039059573211188) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 999887088138846228) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345474209) (lf 990910671452045372) (lf 141302345474209) (lf 141302345474209)) (lf 3277077))))) (node (node (node (node (node (lf 286727) (lf 3227927) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 8486466146488078221370) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1153011674492731412) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 127558247841852) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1646761) (lf 3211609) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 140754333909014) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988999) (lf 8117423158830949711894) (lf 14966988999) (lf 14966988999)) (lf 1958125)) (node (node (lf 10403111059) (lf 1080958477629521964) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 6493974566855176880140) (lf 33538661720085) (lf 33538661720085)) (node (lf 14161584277) (lf 999895885037305888) (lf 14161584277) (lf 14161584277)) (lf 9445818464107210014928)) (node (node (lf 990879889287708812) (lf 1144037459715145824) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705583) (lf 720654009731645454) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 8560118003799113007142) (lf 122610245066907) (lf 122610245066907)) (lf 2056379))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1144052856300486714) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 999907978860085268) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 1044957172092174398) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 138003608895536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159822) (lf 1153042460952985622) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16980517101)) (node (node (lf 1237015) (lf 1144009971924451374) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 7231952416195958210572) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419007622332438) (lf 7969849211738563002400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056439)) (node (node (lf 1288063580436119566) (lf 1135002775152082988) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12819243169) (lf 7674674275065304383502) (lf 12819243169) (lf 12819243169)) (node (lf 1810651) (lf 122057602334768) (lf 1810651) (lf 1810651)) (lf 9445881521099734106302))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1135033564565127258) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 8559982887014198624278) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 1153040265822011472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3408241) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795126800) (lf 972881979761164350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 1153018271965249562) (lf 14027432081) (lf 14027432081)) (lf 16175194343)) (node (node (lf 5973155865) (lf 1116994971229945914) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 999917873928011788) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061571222) (lf 999917875270189088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130775)) (node (node (lf 12013838499) (lf 7896044228741662457902) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7969930266636251168782) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 1044936275599523896) (lf 14967070935) (lf 14967070935)) (lf 17248952545))) (node (node (node (lf 598041) (lf 3211591) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 138003608600588) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 7010555464011580047382) (lf 130306155323589) (lf 130306155323589)) (lf 16712016073)) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 17181925598) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1153042461221421082) (lf 6107586627) (lf 6107586627)) (lf 13577312605488242360368)) (node (node (lf 14698111123) (lf 138552827486294) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 7674521152677973508110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 122056797028388) (lf 136904298930391) (lf 136904298930391)) (lf 141303956299993)) (node (node (lf 1368103) (lf 1135043457217134638) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 675621311992741908) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490653) (lf 140752388030520) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)))) (node (node (node (node (lf 548875) (lf 3211553) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 8486484160886587736122) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1153018271562596372) (lf 5973286981) (lf 5973286981)) (node (lf 9445746396616225063072) (lf 8560181067388035842110) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 140754333941786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988943) (lf 7674728322658879438870) (lf 14966988943) (lf 14966988943)) (lf 2056431)) (node (node (lf 14161240211) (lf 1144008872412823596) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 8117288045344570212364) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832672917) (lf 7010591498306157215776) (lf 14832672917) (lf 14832672917)) (lf 9445818464106941382832)) (node (node (lf 120957017686156) (lf 138554572316784) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819325103) (lf 8117288046444081840142) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 999903582021468198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105000063196))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1135030265090670668) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1153040261795479572) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 999913479639531588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731940491) (lf 3424615) (lf 9731940491) (lf 9731940491)) (node (lf 7010555477762724118670) (lf 140754334187576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 6493974574551758274586) (lf 53331750395977) (lf 53331750395977)) (lf 1941709)) (node (node (lf 14429642899) (lf 138550545784884) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 1153022669072302092) (lf 16577257623) (lf 16577257623)) (node (lf 135804653084887) (lf 1153025968949411872) (lf 135804653084887) (lf 135804653084887)) (lf 2056371)) (node (node (lf 6509830161) (lf 7527109346167288709164) (lf 6509830161) (lf 6509830161)) (node (lf 17248493745) (lf 122055320633358) (lf 17248493745) (lf 17248493745)) (node (lf 15101305037) (lf 1153025970023153712) (lf 15101305037) (lf 15101305037)) (lf 17249067261))) (node (node (node (lf 1630343) (lf 3178813) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1135033564967780448) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 6789122477532624715798) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960348811304) (lf 999920078051573848) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731791) (lf 3539313) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 138003609075782) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206673) (lf 140747823611930) (lf 15101206673) (lf 15101206673)) (lf 17114718439)) (node (node (lf 14563877015) (lf 138550948454458) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 140752387670028) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1153042461624074272) (lf 1777753) (lf 1777753)) (lf 2089207)) (node (node (lf 801734203301724323) (lf 8855274920576303972398) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1613893) (lf 1153035863346249742) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 7674728341350577111096) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227907))) (node (node (node (lf 1253511) (lf 3195211) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 1130491476929937422) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 999900282412793878) (lf 130306155323533) (lf 130306155323533)) (lf 9150666052579047833768)) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 999877191997177868) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 6493992592248802672672) (lf 1728707) (lf 1728707)) (lf 141303419363537)) (node (node (lf 981886983751221386) (lf 138553095569413) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 8559964868217642598414) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 999906880422182948) (lf 16711950553) (lf 16711950553)) (lf 136904835801273)) (node (node (lf 10847144904496058220550) (lf 8264979113515059462196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736550504451858438) (lf 999883789603913748) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345490641) (lf 122058944577596) (lf 141302345490641) (lf 141302345490641)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 8855473085556978401338) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 855765297222090772) (lf 7047159881) (lf 7047159881)) (node (lf 15906709701) (lf 999913479236878398) (lf 15906709701) (lf 15906709701))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 138003608764448) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966939791) (lf 1153030366324899862) (lf 14966939791) (lf 14966939791)) (lf 2056363)) (node (node (lf 10182836929063844724740) (lf 1008901980485435399) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 999889286625263628) (lf 12416606359) (lf 12416606359)) (node (lf 120960373522580) (lf 1153022670414479392) (lf 120960373522580) (lf 120960373522580)) (lf 958515)) (node (node (lf 2214780943) (lf 1144046255808168048) (lf 2214780943) (lf 2214780943)) (node (lf 17114325167) (lf 1153011674090078222) (lf 17114325167) (lf 17114325167)) (node (lf 53332555817037) (lf 8560226090190170095654) (lf 53332555817037) (lf 53332555817037)) (lf 1720444884832141374))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1144052857508446284) (lf 3959791659) (lf 3959791659)) (node (lf 12175256454401242972170) (lf 1153049057888632852) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 128108608413863) (lf 140752388128836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3342697) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 114355853721660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 999887088541499418) (lf 62127843418129) (lf 62127843418129)) (lf 15906480301)) (node (node (lf 2214797335) (lf 963872580610506759) (lf 2214797335) (lf 2214797335)) (node (lf 1107986675349635222) (lf 999903580276637708) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415255) (lf 1153029267484344352) (lf 135804250415255) (lf 135804250415255)) (lf 8523817079)) (node (node (lf 1319057) (lf 1135026964408254508) (lf 1319057) (lf 1319057)) (node (lf 140750240546992) (lf 8117423154432903200782) (lf 140750240546992) (lf 140750240546992)) (node (lf 16980353229) (lf 1153035865627951152) (lf 16980353229) (lf 16980353229)) (lf 17249067233))) (node (node (node (lf 335879) (lf 3547567) (lf 335879) (lf 335879)) (node (lf 26941055131661) (lf 1135039062928654438) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 1153009475603660822) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016103) (lf 140752388325468) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473613) (lf 3506547) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 140754334384208) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353741) (lf 8560145018799807512602) (lf 132506252353741) (lf 132506252353741)) (lf 17114718383)) (node (node (lf 12416458905) (lf 1008918475777507404) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 1153002877996924942) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769369) (lf 1153012775078117412) (lf 66526963769369) (lf 66526963769369)) (lf 2039929)) (node (node (lf 10773132748219717271556) (lf 1135019267960963118) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1459208065542299652) (lf 1153040261392826382) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 53332555735073) (lf 8117504242315940200504) (lf 53332555735073) (lf 53332555735073)) (lf 3514795))) (node (node (node (lf 1253509) (lf 3244369) (lf 1253509) (lf 1253509)) (node (lf 792728653582860428) (lf 81370504724500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 891795194289553430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 909411)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1153002877862707212) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 999889287967440928) (lf 14430134419) (lf 14430134419)) (lf 132507057856689)) (node (node (lf 10403094669) (lf 1144034160575987719) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998013082) (lf 6789095451536813932558) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187843141784) (lf 1153040262869221412) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1121531562716496056)) (node (node (lf 11745435815) (lf 1135026964945125428) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 6789122476433113088020) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474265) (lf 990906273405468732) (lf 141302345474265) (lf 141302345474265)) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1135039059975864378) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 999903580813508628) (lf 15638012103) (lf 15638012103)) (node (lf 15839592644) (lf 999917877283455038) (lf 15839592644) (lf 15839592644))) (node (node (lf 13624270987) (lf 3244381) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 91266109374502) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845455) (lf 8117540252421261557782) (lf 16040845455) (lf 16040845455)) (lf 7584194637)) (node (node (lf 12147957909) (lf 1080959577141149742) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 7231916387398939181068) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 122056528592928) (lf 48934106488855) (lf 48934106488855)) (lf 811091)) (node (node (lf 4228079639) (lf 139654889250942) (lf 4228079639) (lf 4228079639)) (node (lf 17114325167) (lf 7010555459613533536270) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 999900284157624368) (lf 15101305051) (lf 15101305051)) (lf 141304358953151))) (node (node (node (lf 1613957) (lf 3277113) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1135039061854912598) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 693636810013884438) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365787996326) (lf 1044957172629045318) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3154255887) (lf 3506539) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 16846143548) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 999890387076431898) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584210991)) (node (node (lf 3825410069) (lf 1008908577555300359) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 8560172032700990390284) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068439) (lf 8117504229121800667168) (lf 135804653068439) (lf 135804653068439)) (lf 8523800663)) (node (node (lf 2617548835) (lf 1135043457082916908) (lf 2617548835) (lf 2617548835)) (node (lf 140749837828256) (lf 7674728318260832927758) (lf 140749837828256) (lf 140749837828256)) (node (lf 123710025195735) (lf 140752387964976) (lf 123710025195735) (lf 123710025195735)) (lf 17249050849))) (node (node (node (lf 204817) (lf 3260741) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1144052859924365424) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 999890386807996438) (lf 114912724082829) (lf 114912724082829)) (lf 136904835915945)) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 138003609256028) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 1153035864151556122) (lf 132506252353681) (lf 132506252353681)) (lf 62129454063665)) (node (node (lf 1269787) (lf 138552156414028) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 6493929531958414721038) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272279) (lf 828752495416639524) (lf 15101272279) (lf 15101272279)) (lf 13872496543863466033208)) (node (node (lf 11611218085) (lf 1135030263077404718) (lf 11611218085) (lf 11611218085)) (node (lf 13758963909) (lf 140752387686414) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401323032608) (lf 1153040264211398712) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227913))) (node (node (node (lf 1384593) (lf 3424599) (lf 1384593) (lf 1384593)) (node (lf 1062946280693858444) (lf 1130491477466808342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 122055857504278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 811083)) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 999881590043754508) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 6789194540624220913696) (lf 14564352197) (lf 14564352197)) (lf 141303419314385)) (node (node (lf 14832378005) (lf 138553498271749) (lf 14832378005) (lf 14832378005)) (node (lf 173726931304492) (lf 8559982882616152113166) (lf 173726931304492) (lf 173726931304492)) (node (lf 12765696388745191309338) (lf 999895885439959078) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1007675)) (node (node (lf 127005338427555) (lf 1135043457619787828) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 8560009907512451268628) (lf 15503909063) (lf 15503909063)) (node (lf 141302345441489) (lf 122060286918716) (lf 141302345441489) (lf 141302345441489)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p29855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e3c0878e8f131e043c44e638f0a398a7bcc6a51ef13a7e3d98e9e9f8721041a34fc184c2097458c47cb8f96005253ec40714f93efe064809d013f027c34d4cc1998233f40c98b9a9f7b2f840c98cec9f7710041e587329f73093c126873309ef13d427b802e9f6f348c6fd85d91c013ed60c78189012a02ea7d9c6c10c593ec6024804d05653e461018f909f5f1df43bf8a109f5b1df43bd8a4c9f571d1c365865b1e7d3ea602785448f371b0c39e879a85bb0b747b14fa78e7a1cfc51e4fa58e8e158c3ba4fa38d8a1b044f04f6f804e11147b74fa189d614527cfc6cb1f3b10e42534f9b89da1cca67bccf717fa0c146894cb58096013419d4c53996a314c0ce8b8e9f331b2c262870c9f2f15cc3b84f638d963d8a7cac13f1da920ae466882a9f2735a460e83051b9139ee11c8e7a9f23196c3a28f809f1f1b2c266870c9f1b16140b74f8b8d261c327c4c4131eef3ddc0354f8780d63ddc0564f8586aa0e3419946c98d921e9a7c1c6cb0e113e06363863e9123224447788a30bb53dfe3a385670ee13df636682d50e113dee1aa87490ee53de6330861e9ebf165c7994a898ac6150a53fc6c10c551f7e46c87df00d529f625e8f5f00d5222646c88890ab929b60a6808894d729f45398a6d0a7a06445354a7d832e064c53e853d151929be54b8a8914de14f40ce8a7e9007239c40148d391d6234c39247e18fc201aa488cadd15521cb439386970d1e012c024804d009e2a1c53a8aa305662b442a482850a3e2442757c8870ff323a43fc47e98fd23abc1654f779ed61f727bac88911b23dce40881b09ee320f44194ecb9d961fa27b7c4010955137e26f808891ab238446a87249edb236444447f391ce1fca7b5c8e90fd13da60ac80ef01113d9e07880889ecb15d43ba4f6389a21c323f0c7e1022a230c3fe4ed380d63b4c4454f5f9ebe1f7a7b0c8891ebf236443b481991b220627aec0e701113d6e0ad80889eb30b8416f80889eaf0b3c7aac6cd05693d4e09c81470a493d461b38f4b0b013d3e19d8333020e05340984f4d87960f1c2884f4b909a215c44d4f498f061d2c36787a69e8f1e142d287889dbf1e0476f4e798f0239e243fc8e110fd39762768e5c91731af439f88b89e8b03cc0444f4390ae2132458c8cd11613d0635689fe9e7f0ffc31e4f3d8ef60e243cb4f3b8e7e1e4a79cc6e305760ac279bc4e50af93cd6272857a9e671dfc0b1857e9e63228c2ef4f2f82da3c4a796c73d0d821e4a795c2fb1d0e1442794c6d90d351e2e35387bd0f153c9e26284a49e4b0f8c23f4ef5887211d2732c4250111398e21e84ed0b4616421bcc7871cc60de473282fb05fa3bd2791ced300d5398e3c38699049a093c7314f21902220f646c883c9e3f08a4337488d911a210645088409e3b13942924f1b8d7a1e4a45ec8bd0d093c6636487a49e2f1aac781c4431e053c5636682b09e271e1c124838f06ed3c461f184749e1f130c3034f0d8e62144a785c6b7017209ea784c8ef11211e663bd87989e0f0ffc73048a9871a0dd63c382f506e91f5e3eb88a89e0b0cf415d83b48a9713bc278802e8a8b152c39485449e071b2c34d4f01888a110401747958ef61cf436087948c5f18443174eff8da20ffc3a886429dfb157c3034efb8446087477348b99cd21e4a3ecc7d911721a1244cc7d711313be62b880889def23ac4494ef58892111c0174ef3887e10ec01747d58faa224a778c8af11e521c646688709ddf23b44624eed8d6e3af2775c6bd1dd31dec3ca4ee78d161882772c6b11d793b8617a8ee0915f2384457428f846a0af414743738d261a3c1b948bb91761a12771c79b1db60a3a770c6930d1e0e341b947938ef61e4a737c6211cde189276fc5b10f1120be466882e9dbb1dec11c838705261e6c76dc82f119a23d276cc7491daf0d543bb4ed5868e01ac41f8ed391861f82768c2f90e66042c19a4633809a18cc14f82049d9f00fc04c846101753b363fc8ecb91d2203a081c10502061cca02ec06100ba023c0534ec985de0dca763c75502613b1617683349cc31d4c730452f8e561cc42a145298a5214bc3994ec38076054c0444ec18c721a6a75fc04d047e090410242a5854a0dbc0e482509d7b1e1c121869a9d77056c2158eb69d731b4421c869a9d6f013411080889d6b085c1a14001801a000410981d29d67162434d4eb1887a1a6a757c8e910613ab6027841f01113aae6aa86df1a893aa61d283a11a153a9e3c1874b0e653a961d183ad076236ba40bc8e9102d3a8e1d183b11b213a8603583e90fb6219647388649d3f1e0c3a18e9c89a7134c0444e9d8dae0e5c3d34e918f023a421adc35906b6022274dc42901113a0e276859f0f0a17047414e999d16176a3eac7d511e13a5e3aa87329d2b04940c44e9386ae0c32748c5bb0f193a3e2dd8e889d1b058c1b54e8b91da228a744c7810f761e32743c3db005d3a163c284f30b8e3a0e221858a9d031e1427985c70886164a73fc3e30c4939f6478884591d6211273dc2e706c539e62dd87889cef1e042dd878e94af295c73ac7810b761ab43c74e7385ea39c63c383729cdf10943374e6d82c608e42be872306d539ae3bd86c5046a1e54734c68511e222ee47588ba91db23bc4764e67824a0c32732c5910e620de2731c59109f213ec0174e618da6080c3214e5f8e9e1eb272ec5a50b15) (ReplayFast.packedGroup 6 0x106473d50a990c623ca853c1bf03a542963cc90a39d16177a850c78705ea3a5a84fc6d10402190a84ec1170ff2201284dc6d10d3542661058f34a12f1b147744b89833a2e2284ac2f50669424e3f687fca11f3c8c84750918e6e1e5a847c88b0ab50d5e3a48356a11b0bd4807508b8e7e1e5a844c1070261421e38d867b0af541ee44d88991e8623dc83d48eb8d8a23aa842c2f5071a39c279fc6d10ea23cfa841c3f909491a0e341836aa10323c442288d0a0ff3ee4738507d87161e5a83dc3890f321e5c33e871d06d541e61c59074a0ef0d2c83950758d8a1e62839c2ed061941c63a4906f85ea1e1c399506d86960ee282bc74920ad41ae3a78e9c99a70e1466950698e722352833c2f7040941961a582ed1ccd418e1c2823911a1418611f827aa0bf08fc15a505d847e1a6a82dc74f072a40ea82cc74f20750dce1cd82f50e9e0dca82bc3550ee941563ea857ea0a71b543d550519e021a6a808c6d12021413e33f857aa09b1ecc3d4c7430f51409e36b9026a0971d14321503f871e40fa824c2cd07750d5e1ab8774a08f1a0c2bf4fe389ca15447f18fc6a08b093c1bb50438c8a18fa7f1cfe30a4941060b1836b0d063cca81fc2491d9140f605c86b7047e0b3413d503b8daa1e9a81cc69904f50dce1b987a6a06f0494289503587b21442819c24d1ce140c6276902aa05f1b543d64f719ee20b2a816c07d09c10bbe177830ca057110c2c550298daa129a813c3970f5940963fc87daa0471ac43125021846e0b9c1b4501f8d6a1e3a80ec51702b2108c2bb501b848639c280cc43d0b56164280bc89911ee1e5a2dec6b30b7a1e3a80ac24d049e152a809c75107fe13ac2af8542a0230ffc2504f478cae3cda72ece5d0d163d1a3d2c74b0d9e1e92807c38f1fb1403635b80b908f5402e73e8796a01323b42bd90078cf61e4a802c4ed0a21400e0e381e486f305b41bc4e87824a0bc47438516a0031b3c3a5841d085618f27ffc72111a13ff627585109ff706446464ff98b7614427fbc1071d8d3fd677b857a9fe70f4442a806a9fe3239c252487d90fa236a7f7c5b908e93fb66a48d3b0a3e315a7f5c8d311e11c9644c87249fd31ab430f4fe7813603227f2c5730ee93f8e43f88949fc30e2442688929fbf35546a487591a2d3f763ee883705913a367468e5a9fb716d43074fd9849239c27ebc44309da169c2c54fd58436083446645a389da168c1f185109fa704ac7e8c8030fa13c4626184390d5e16bc7884fcf8d5e3c427e6c4c3087212827e5c2d305a202227e4c4431cb93f1e2cb843111593f162cb8f849f7f0b9c1b54f378d5e3cda7d9c5511ca53e6e29685769f0f1acc2de87889f0b10c42bd4f6f8daa17143d24f51972606645b84e6d8e9a17347364f4f85b20b5c0444f3787c6187a79ac7dd106e0b2a795c4f30b153b8e2a8875a9dbb08e41b54ea9845a19ba251c69109453a366f387591ca539ee1e384009cdb1b543d24a7f82863b5253ec2fd1e5529be0238a7c94d700c47c348ef8efe3d4245cc77b117123ae3bd8ee291d30e1473648e780923efa470c01b1edd237e5358a6e91b332d47a748d78d8a3b72468c77f1d1923363088fb28f371dec3cd48cb8f0a3e6a461c77f1cf523063088a7e917f0bd47c248bd8ef63cda456c77d1e690a3e35f828e91570e8c75443678efe0d9a315c6110c55075601a81d483af00d40eb41d3806a074a1eac03707a90f4601b83d087a700dc1e940ab806202aa053c031014d02a601880a8815b00c4056412b808604aa08bc033022d030e02080c283db01140f641ef808a07ba0f5c04503d507ce02281f2823300cc08c43d7806e0f5a0ecc03503b107c602281f0822b00cc08a43eb808e0faa1f6c04707d90fa602383e887e3011c1f843ef808e0fba3cbc77b0f2d18b6308862c8fcb23bc3f2487d91de22b243cc8ef10f90056461801490bf230c42f48259186209240dc8c310351fb646187ec906b230c41a4869918621e23e7c8d90f9d217646c885c900f236440347fb91b21fea42bc8d910d120b642b882c910722ac4414873915621ca405c8ab101522de46688bc916b2334465486391c2237a42ac85510c5228642a88b6911f2154447487b90aa21ea436c85510d9227645088b490a722844294837914220da413c8a1104d2076450881c886f23a421b47cd91d21f32437c8e91139216e474885a8f97239c3e5482191ce2082392c8d70e491f9646887248d0b230434247e3917e1a1221bc86f086d01ae3f2806a8fbb1f8c03547db8fba01aa3e8c7db00d500563e880148fa71f4c00a47cf8f9e00523e6c7cd00292136426885711f23ba2449c38902c60d94391877b06ce1a0c38e867d1dd223c447588930b010d8e3bf836286d71dfc1b543658efe0d921b4c77f06d115fe3be857e8b031df42c0457b8efa15ea2bec77d0af90b7635582dc8d931e0c3644f9f898a3e7a7ccc6a91f313d5e11f8f568f171e043c54f198f063c62763c04b1d8d18ce10f86329d931e1c76442a581420a9274ec7831d39081602682048803013c20047a98f061ea23d3c7830f4d1eae3c187aa8f4b1e0c3d247ad8f061eb272fc7831cbd163e3c2858e8b1b1e142c645938f0a164a2c5c7850b1516463c285909cbb1e1472e478d8f021e32098c04b0261032602480c8817700e405d41e5807a07921bbc78706ed)) (q (ReplayFast.packedGroup 6 0x484e22a910b241509fe18281d684ef09dc346827ea42305648de513b8052081417c913a87d30f0c1f4520f883e1002906d16f03c9482e06c84550151482622b80a8a40f115c902c08f0151480e3a685cd205d480620383e8a3ff08bc04451fd8b4e47ee2768590a3f3115488e51f7807e108c04451f58cc21a9438451dfa3be47b28f9d127026147c619291ef865a1cca8f6c80f036147ae22983d0a3d303fc0984313863a0c4c39951e784523ab28efcf6b10b6477a8f2c50121ad478e276858ca3c3109c3008576a3bf11641e8800f015143be02390eea3bb006400e8088a3b7005c00d8088a2fb0d1c890883b001645f28ecc13f06063ad48ebd11f02314756009800b08b2442c05451d388b202a28e8d1272351473e3a387450801473602383c31fe54336034825f219a075440c881b0fd61ff4053800b0229472e73d91c98da218fa8e3c13d2191025e04b80990d35471629891c0a2d308748b447e180661f828e1c0330282104c3f045b18b621e328e0c14f211146fe275854ca37b00e40748088a3771214248869aa373109c2ff84e0a36f10141e183e9236b0f448d9c85b10cd46c62518439094243e48c4c6d9231146be24a849d0d350a8e14c82a30d35434e05590d3214d46b601683fb040946ae04180850c6e19ba8d4c14f0a6204c28d3c7dd234b21041a151a3808a102c31487dd104e07ba757c0fb028204547578558a34314e40858130a33f110c2c8519d840a0094064519b841206fc0eb519989d6158c28a4e9b81e63a6a8cbc037081e3c8a8cac62914ad464e22a80d901594646181813f022d463e18390a6a31b1ff408a518b81c2462604980c8a30f3c8c3ac883f0691461606a9183811e029a8c0d1810fb5436e3ef87db0fd61fe486d51818ff204628bfc4e50af9227644e87dca2fb3dac053517b80d621541eb5179884203b423484e0a1ff03b487f5177859e1c228b9c21f040945c60b58167005d3b4e35e87371dd1048e021812316e1223676985588ab70d1c446855a90871a1c34682b4824729d40228b9b008e2f148b9863b0c6e048c4218bd7064e07ec8729170908701145cd831f175a011c5e291730c6e2f84313805500b2015c3ac86511142210c1a3517586022ec28b9c123008a2e6c0238bc5009629d419783270a82011c5e28e7b008a2e6c53a8fbb010e107c8b8c62322d245be358861ea2db0c145ab4123808a2e6c0238bc514ea048c1938540824701145cd8047178a29d40919173029a053c8b78bad17ae18dc3ac8be082470bfc002805522e6048c8b68b5722e2221a8b9c045173629d4194832f063e3b44098516d80aa01640a5814f17262f5c8b6855c8a8314ec2a08732a2e31fe408b516f810a10041e590d5865e43528b6c047178a17645e7848717bd45ae76390d4a2d3070c0f250b589ca42d28b3c2f50ea60cd2819c2fb2065459631282290c3d458e07880f3077545865998d6704be369a8afc3b90e0a0ed28aec0e31fcd456e37e86f30d3545662728580a2af0b6c384471189d61cca387c7110d0e1c3a8aac14b0261454e3d987a6a2a318ac3ad83e50a9e150a8a7c5c90f5945268a486e09ee71f7c7b945a58b4a1e3a3ddc7bb1f0d453647988630eb520c606b82c5014e3dac418514b90fa18aa8a4c8631191451e32a86c70e0d42a68548ee88f4b17143d251458cae1dda8a1c7830e9e45061768732a27f1af434f84b30dc144f611b8362a2771d4c39948b9886222e20f1c1e30d6209e285bd0b711e5233e2dc83e31e6e146428b842b09d615da416c82d119d44e6179811b061944de357847508fa187c07686690cce022289ac4ed0b4e40da899c125062144c6288912f8e521dda896ceef0f2544ae1f185168ed3042408587690e6544a618281d29d733ae4200512782160424399505d88721b6482e41ff848e07fc892c6d30561448e01280e303fa032286cc14f21b111fe07c811688ef11fc345847688c711cc231869aa243045c1a1911f90821ffa88ec4050786045487b83d0a237009405d81db22331ac43105117800602a231ac6350a66100288ac0d50062010c07c87e0a2271a3434c847aa22310a427086f58dea1bac34d4f7580d2019403084a99eea1562251c4a30951325602380431929443e36787aca21b1764729510b87a2442642a87f0a20f020c2bb5105882229aa881c0f309c1440603e8576a1ff11b427050fda1ee04527cec6d51f3943ee3948512a1f31a1c348847aa0bb1adc82e50f790aa200287ac1590aed43ce36f8e5aa1e31dbc33750ef88161f7a876c7530da6080c31f50eb8d161a6413c50e988be11bc34d4339842600d402181391e450cc619c872b0661439e2bb87450e65439627f8732a177038485d50e384a60792870c10d0e65437e07c8114a1bb019c031806903a620743ff87ef21b7045c00580a6a19b019c031800d0022433286cc5350261435e19083170e6543561938732a1a720743f750d19032433e3f580a6a19b029c865d0930229432607d8114a18f1e3c3e450c5837e07ba861c0bb0d621a6c1368620a183023406150bf9dd239f41b1509b9e02426a85ec7490665399601f8e64a177024c05d50b9887216d480650b790c61d72441c88311c942d639d85510a4542ce06880cf1a0542c606e80d3170542be27b8546a15b1cf43ca8ef1118142ae11c82909cf7) (ReplayFast.packedGroup 6 0xe1c84b52ff82da22a2960c08306a24b02782c64725563c1437152fd847e0b3489252fb81f64482942c189031e02540b7528183ca4a0494252f981de4bde10f82e2a5eb0e5490152f38e9e0e5491552f1838e1cca594c2f716514bbe7008e0b0eb23722976c0e71fcd4bae3a68732a5d305b4740430f807a00ec18752e78b9640ba8a7c74d229d39a63608e68a5cb195479f457d82c641ec2be45a98b521e3a827c8d51dee413a971c6cb098a1c2a7c0c7531f014b8610e8204a4cf1b3493352df8b964a7a96ecd4917ae065c65052db8caa1c2a792c6a9098a3c9223cc43908f14036262843920194b660af8188a5af079417b833a973b065c5ce52d585da047c1a7830ca5a712b425152d18d5a1892967c03f007a1892690c7591a414b363a98332a597195487650698c2241a27dcc7551f7121de3fd88768b1f16842c752c98da218f2963c4ad0c0d4b1636f8e26a5874b0c2f385f31a394b0e68f85fd1c054b060988334a57f10543ef52bd8db2129a95dc7450c794ae63958776a56f01340278642a52f1aec94b52b583860cda959c1c304094ac635d86470e7218b2957c6af0c3d4ab607d8116a557191c39c875c939b271c79f89cca54b184495241cf85ee073a2c7c4430b82163a889c0b922263c2a954c4f30e652ca617c802e8c831d4c3204b279652114c59352a78cfe2352952c74111a918fe367874b0c7d21f619e887c8d031dfc44a889b11aa3d0c340836aa54700f401c8276a54305bc080818ea53f1b5c1cf8e5e889f113c372529d805605ba94dc10f02dd375e05b84769657375c22a8b2a9d631aa4758529981d602ea5d7cc7f032e2eba932cd1324ca31ba94bc6470dc54a561248376a5271184238869aa5231afc371528f8e8a18fa946c18f01d63ed2945d21700d54a2602783fd005d08861108204a297452c3ae4ff18d261a647f85287829e04c2892c20322494a163378620a507056c1985281a4fe021c21281e50c4121f639c86bb0c8e18b443e875ca4ff18948b281e4a4fb22c43174ff59e7613947fa88f08fb31f64462527b85b649e6355870ca4ef35b41318b38a4eb0534098527384061d4c87683330c8a0cf43ae41cf848e07f40e75271889200ba937c201039d49b627c84470b15136621e80b90d6e11f2269c4d909a549ae85b8ed29cf31a9c73c4f398da643b410186451e7149a61218e72a4cf08fc355869a91df058c3cc87970cfa19ec38d88eea173130c85c44df89ba137a89ec2e706f644f22adc1470ab541fe3c3907e94fb1cc453e4e698ef639a28e6c4052399434e10490d2a347083c8d15121827e44827dcc7871f713eee0278fba91d31dfc4745109881a4422927c147249d445609b9114a4a704ec929510b845a442a63ac41718e92a0e09f8a829ecf012c7b3518f8412463a894c213225143c611790f0a3c305648f051e9829247a2853c209214d451e3529146a13f1d4c84f50c1819a4302859c0d3216542c606f90b09fab1cf47ea48cd8e7a2332460c73d118122fe3a488bea31303848c441238082048a887c74b221d39a63088e690f2949960cb8ba885e30bcc1785263859e418278cc7431e3149862d69240a4bf1f54774525d8cc21f0c7bd525b8ea6190a7adc22b1eb5496611281e4a4af104c06f87d0a213036422a83d7221202b292ac5070e65494e28f80fd0255494636c8fe6a49f1d641a3524d808604ec3ef5207837e0752885c6f704e20b8a030c06900c2442c05642ad84960ab404f4c818db2129263dc0fb0282045263cc1470fbd31de355870a98eb051c3ac855c801300dc42e87df00120f4262cc0e51fcd2be6349869909552a0e18281188c6b3b2c0d844898c6a31d42028c77081a122463c46358c6a31dc2038c79081231ec54185ff19052a0e31a8c77081231ec2868be7240e31642058c81080e31e41f18a830dfe320a541c63518ee101c63c806700c6100c8bc910315062be2912c8351025481e31a8c7708164932866c15901e23992861c0ed24493a6e1168e9a98fb028c050869a98cb03cc116870305c530fe07884e095074334632463589122a0c63c841318f60f1c2018415190218d48728c3f021a185c027803f05ee00bc05180a121861a6a61fcc79082631ec2848c7d0a1a2f9c0338063187e03ec08a87fd0fda493c9038af8a49f31e42098c7b082a320454183c7080618d487282f70c2e013c01f82f9005e025c861c6311cf614b463f42f185e200ba244c48718fd120607684690c3618742448481012e430a926c61b1901492e36584390d521a6a7b3c14b1ecd1b263a686c89e331ec478c52498546440607288e6856f020488042af856e1a4c15752478d7e0a42922ca6114b627ac921c65721d94906356878ea47f23e43cc523b85ea0e3480d44fb829648ec09884fb0b1548f60ed81cea4630bd41c692309d173c6c74585e0a477052c8d090890b21172627985c90b1548e640588f6a46f0b547aa523586963b12919c3b30e1548c61aa8334a1bf04d486f522f9d8e4684399522d8a7a04c2915c7b50d9148a606e8f72a44f1a94310522588d202ea870d1c90801043e08790e0a447115c910c08d244139fe3578e7ea4430334054521f84da1a6a90ec1bf03d5486e01b840d1e45486620e8088a42f21ec25d43ef8fa221941f752158ece449a873c41d02b214b42f690e70801))) (q (q (ReplayFast.packedGroup 6 0x253c2de894f0ade24d478c85971f9224f278cc935129e15bc025854f1e3224f479388a511463bdc4768fc51e5a138c99b845a9e4f013c02492d30bb53c662b78fc89d13110c9e449478daa10e4255494580de01cc78c85770e9a13ac9f5456f8ade253a356cf2d08b516de365804f009210e4793456f8b763a24356856f128201bc039854f128e15dc2e689550f1625143c785950b6e398c49a4edf8d9e1d2c95b456f8bd617b42f4801d003617040b7856f27e2116c024807100e6251c76f86cb128a19bc3238fbd1aa93b7e02780491dbd4fc602780490da23b7e252868b1dbe253a9f7c6cb0d16120c38353ed883a109c25051018d96110c3c2870b2202129295dc65b2575479e01e91e6822f045c00881d6a7d7012c027854ca7d31d5417b8732a7cf0a8c47353e5871241f473e8edca7c710cc2c053e18e92232a90cc04f24314f7e21c8469078e12929eec43907b249f29edc5a71d094f6636a93d7872a397a9eac14d2111297652e85bb248229729e9c15f11514f462dc818ea79f0dec44950538b8a414a9e6c22b05c546ce8d983eca08b03247f39044a797064c5dc53c98daa12aa99dc4e526761a0c1b588f10cfa3ba2829c7b720a54af621c92bc8d6b1ad42d253c78f2a3bc4466502b8b4e13b481553c58402496a529ce7514a53d267a48204a7871cfc77447af8f5e3a429e0cc83032e2ec29dfc3dd0a2d4ef61ee927ea02f405c2bf52a98f0a4aa29ddc39305623f2c096835306612136391871b070e213476e53b99cc2080c24d82aea76f0e5491a53b58722480a419cbad18e6065c68b481984220b1441988190fbe001c0e953b389ca058c2c04ee38e763b8a9d8c6c30c55498e3559262a75f06b40d791a6a75b071412851518e7245428abc6ab22ad4eae34c8474a7534ea42ff86011aa54ea672686031a8140267849008a7470e1c9d153a787f21282790c14303623c841a153a58b86150a8d2d1a50fa54e8e11c88eaa65f0d2c99753a19e7e116a9cfd0ed13b54e761c3879886cf08dc1c48366a13f4cdc1ff9011213e04bc7804fdb872248aa26bc4d71fb5427607c813521394e6e40d883e910322042935399857e12dc37253978d7a1e629cac7b71d394e4e37b869a9edf1edc7b7538d8e161a2c25053838d9a0b54385537d8272469a982c0e30191497e92f88bca16f1cdc85b9320913b06ec1da47758ade1dd2329c89d0ca5398e99084b31d3128760cd8bda9437128450cc41d0801285e0fe82470561283e3a3877688b7116c50792611435284e731843d0b4e13b41f1851702ee1abc23e4a0785b64c1222dc45b1435280e288817f0a29116e9be8a1d2726286439b938314264e3450184310b2e3a443de8a170d7a116c7fa84eb140d4e4e7478a1aa6fb4df482d47a7872a1e9a9c8cc7d25354e3e84990dea71b16f450d538b820e4e2604d816ea70f048428c5383a7061efc50d51ff885247fa9c2cbdf032e32aa9c1ce9114354e063228f369ff31cfc78d4fef8d4a10e41f184c51fdd116e34f84b30b2e1e4c47a88f710e21f5c22d85db079e153c7fc537f87e6128a9bec7af14354dee21c84c508e91c963be8fc709ca1c92794c2491e514de641b82c4a6ef03e43f05375886222da449c38911253ac63c28eb0a49f086c92750138b86404a96dc6a525b54bf61c992fca6031cf4980526f85ee49ba878c42b21e14dce75680890092128a9b8c2cd077d4dbe052845ca67b0b3499e445d8862165c22e536d8d521c229b5c5bb203d4da609e87e0a6cf1a3415c536586f62702815c5cb20554d8e35692cea6c31aec3704397872e480a787c5c31e1d0d8e11c8362a66f1d4499b535f882e22329aec2cf18ed1a0e4228ef70d0545de35586cd22ed4d6e36584a4a6b31c7c7e2535789661a7c37253558d7a1b829a9c69f13654d46246869aa69f1adc1f1843908f94b6e36392daa53b009c94e44d987c61362828c6cb20a14d362d391e29df3145c28983e11df11a0e3418580a69716e40c4460d899a18322c9c4430b82164a7afc4311ebd4d26348847ca68f1dfc11b86a1116d16c63df85b0a68b108c28b5343884214429a0c237134d18162e18604a67b08fc13c48ef8aa2176a449c8ef112523e62d9933c91df3d0c47c88eea67f08fc36682cf05614cf6275855f206d4cee7a188f9109622642728ee90cf6160299cc69905654cde1ff854ca66b125c34d533383760eea998c26904e21a6a997c1bb077d4cb63558f8ea65719743a886c707ee18f2963c75b0dc2153c963447b816610fc23d43db8d5e3bcc1ed802e8b1f05b42c74f058d763c12994c64711810f6e1ed8474a64f1aac3845289a512190a992c07d05c549f61fc83cc8b5b16b49534881a4fa22020f1c23f03c54c8e323862aa6431cdc78d52c9917a1f563ea8f3aa09f1df43c988f3209e23c2461c38511851ace3a992c88b531acc2d4531f871244f298ec2e70e6e42fe1c386c5047242fa98dc86909754c6646a88950af54a9e35387bd0f11453e176834b06651a060b1877f20c61a0442392a70b0117268a786910b910ef61a981b307794c5e16a82aea62b3a140ba8e80a62716ac74253118d2609ea987c6a50c3d4c360fe8332a6171cc459484470b2549c61ed83cca4db49b4938858aa61305ac2248592a60f086c89053058d5609ea981c38b1c3d4c06360862ea12f) (ReplayFast.packedGroup 6 0x13941ca90590f66266439a85510e761d7c47188dd11b6239441788b51dee21e43eb8fc5216a14944ae83e50872129425686e50bc219d40cb8199248d0e7636a8395209a1eac3d687b707391e9e9b1892e872f1d3c3d3407985ea0cea01fcd5d007e2c9201dd363007500fe1318da88077247401c807500f200ec1cb82e2807724744c78c5b007600f615e803e8077316c01d89990e6e00f45c488c4807b247401e898e807f4a8c484403b923a263c01d803f2332259c7fc88f5116a00f601e803f0c464b3c322869d12b5317e17390be98b700e49b1892298a31cdc3af4c2d8d8e4aea5c4c8ed20f92b565fe8c290bb230b24c4c8f5116a4d524adc6bd0dc50e5e01e803f204500e64ad8397007e00e401d919912ce1cfc62888f5116a22c401e8ad50c46189432b86bd0c8a1a1c346869d13121b8c5c488cc98a300e41cb8f2d0f26262435e8f91131d2e260f382bb07260ac256ac03f1ef2263a4cac40512cb010c9bb495b9d1e00e22cfc7c30ee100e64ad830f125e00e44b2859f211a252a2cfc59f12e24f3c1cb496592b600f401f86250d6224222cfc03b007e13b42cf851692b716c401c494380863f4a3eccf1305ea3c1c101875311b1096e38d8f1a807300e49b1898080730e5c4a1895b0f2201d401e803f00f64d8c312891d0f921a7435884e112ba1dec01c803d007e24244c786bd09662d146ba8e3115aa1b84228825b0fb1256e01e8e7e872f4d8c1cb899e928700f401f86450c45247601e803f0d4a189247ec2611ab50e7603b803b007e01ec1ce46398aa21cec3af439d8e521d342bb8514872f0e7447e803b007e146403b807b1d3e4e541cb439d807600e400c8017007e169c2d98639030a05bc1ce8fd90e62145403b807b1d3e0e5e1cb85768c7316e42dd85a70b2a05d431c8f13129624244b8895d02c608dc218857f11363d0c4a1837b1239250e1b482e7123b0c3c497490d833a3152482ccf1060e3432480c7310a2d23f601d803f10331ca428b481599662e24628463b8eaa0bb49544639859a4a8a187c2ed061d185e02680490d321a4415c42c58eaa46fa028c63b0d5e014202cc0e525ed014631d86a500822db464a891d00a232a431c881480a30b1402c8aff00a218ec0208b6d008a317c11186170c32324462d845511fa097c63480e505c52056162805915fe18ec482895b08aa324430e8c5b04c631fa162c6b10c7501660208b6d231601460228c5f00822db414e8c690502000c02b8c7f102a01444188afe80a30b1462a804518be01045b6829d18d22054140863b00a2014c02a8059120242ec13a817d18b62fac18388189203011462f8203253e18ec02386b7121a255448042c5808a317c0208b6d053a31a416288158c7601045b6825304c22bfc35790ba858b01045b6804518be0aac644829d18d20a0464a800300a6015402b82c5106e205441881b115fe0654622848b02f6326c2eb8ca2923b122c64d463b80822db475f80c500822db464a8a85235e01045b68ebf01ca011462f863b01ce326c03f8c950d260724102863719521c2c31c891d071a0e544a1899507fe235c39f89648c773afc03f804518be325486881c91d7a18ec10250d180822db464a8a85235d3af60208b6d1d7e03946348c8901ce326c0708aff00fe011462f8c950d261a640e48e5f040a18dc654870b0c7224744ca8387246a250c75e890522d2097c62d4ebf80822db464a8a851d7e127447346398c721b7c6344ebf80822db40228c5f192a2a1415391ae8c731b6c0208b6d008a317c64a8a8501ca087c14e82e321a246bc75f804518be01045b680e5053a2a1464a90d10c72239a868c6db008a317c0208b6d053a087c07282e321a231bc1d78caaa1a309cc57f804116da094c001805300ae434464a8007150a094ca1691af04d250aaa16c25304e250ae63f8c5b0602074a7eec6df082a3f72a14c21f074e0cc2a13c5010e65044617c81108ab71d642ad4885910a1562a12c0db0361508e8499204a84347b486f541f880e3c8aa0ec40b1e45506e15080c8a83304648f6c7f923d94fe607293f8a82f08bc7324f61882612ec7b08558a44b06c491282c4a82b10247b954138a3e2232a08c21722414dde09a937698f3102463c540f82964222a06ca2d02c62812a05c04b009e1522a04c7052205501e0aa9405884e15da412c13927e60d1c412883ea80703fc8d454019ed6460a9ffc25f27fb023c06b80a6a7f723743ad53f985423f9a9fbc0f9026a04aa9fac00d014d4fce10681eaa6cb289c9b28a008b5f16bc0be8f0ea7e316cc30753c98b2a044c0c7530184460812969c4070fc1428638183be9f931d6476a47258e821c927dec59714993d768eb83429e4f0c148904f198e8218b2778c03504263dca74bc68d0d261c2272ec54907ca2552723c4271eb925567968ef1260125166a78e510bb2392a4a0c4eb214124f62eb85d51c8d24e65948e968adf19ac33680888a4314844a0856f009e012402584a3095a17fc9c293a88f73191498745218ba215bc02780490a4225544a289470ba201b4027804900e63f22290c94f0ba215bc03780730a9e3c6449c85771f7a24d43dc804f009632ac7208e5d0a4224f47e285971e12228c79347b98ba215bc036804f009201cc3dc8fc989c2128a7dec5d100e601bc78c8577129e3e1c3b58f369e33)) (q (ReplayFast.packedGroup 6 0x23dc3ca93970d4e295c362867d0e7e1c7442589d911a2250450446a7a0ea1e2435388f71f5541d683a87890d4e23dc3ca89e10d9a1f0c16a91f49f571e5c3cc873f1f5541d647b90748f131a9c47b90910f2a296492387990d8a497a353c7bd0d4e1e247c8c5bb11ee422c47b90911f221e543cc86c524d93e4647b93971f22491c3cc86c524d63eac7838a3ea48f23dc84547718e8a30b432d83e50ee2153c2914f9191ee1e6447b879711ee3e8c33e909110961c7446892471f213eae362865b1f564e7a936d25f14b1282650489ce9f231e5422d939714463e4450f4a099e0e2822935c9db1f56278a92fca411e0e279a923d08d1f453dbe3a78f6ea43b051c8d34f9f9f3e462c7925219843a4aca8ffc0970175444621484e0a13f1d4c36892b71dfe0ffc79f8201002e1cb427b8445202212ac073809d11ce1abc88840179e7e3bfc111820107fe1d4c36892b7213e150c99b812f029e3c0400b84aaa3d71b5472f51cd9cf612928dfc2bd252146663be9374a0e341c48c7d015210945c62188ff485fb0bf4780516b81d60b8a8a9d33919011dd63e283550e921dd289bc8631dc5434e06b820b1eee4ff2868d18f060e206c3fe847e9c8f0c0c8904017802e391a2b7c0170add42fe00b92189273005c49c50b5802e4eea84fc017213d3be600b8ef8a15f005c9b95051802e414284dc01725110f6e00b83da9653005c5945081802e49b283fc01726153ee600b8fb8a0cf005c94644d3802e134a26fc01709bd3d9e00b8f6685e3005c1784f5b802e3d6a1bcc01706f1413600b91709d37005c74d5015802e4052823c017226d3fc600b909a9fa7005c8574fcf802e41fa27bc01709ed3a1e00b8e869f97005c7e54fb5802e3ed27a7c0171e9d3da600b8f689eb3005c7ac4a7d802e29f2780c0171e013bce00b8ef28a97005c2a54eb7802e3ada75dc0171d753ab600b8eac805f005c0174089802e02227e6c13b28253af63628ebc9f772cd412f8d689ea31e0c97542fb802e1cbc17e82fb048641427a4c2b723711b5e36b86cf04093d168358f489e53005c2138f449e273d440d1819b18ad1e3e023878e80ef035403b4c79808e31e2412c20d10493afe39f933a9d7b1cfc92f491b8d2e246a187c597061d3a263c38f28909b1b14426447f826a11fa6bac0fb23210fa620283e88fb30394a0d4059853a01621ccc3990fb1334e104921c98a7139c9f149638e9e4eda4acc4f524f924d627a93dc8b97172c744405180860142340c3850d01246e3468ff092331cdc93545ab806e473226cc5ab09b1240e00b842b045a3da203dc101029204c40bc807a91ff18dc7dd479ba34245aa3c7c0dd283d1ad66a98e2903362f7a2d4c33b0666042c93a45a58092013c2518c5b0f36173c22184a50d9616a42d289928b53013c0248c5b11fe01240278c5b19a6128c3cd85cf088632042d4873d23f6057c0b686b50f1e253a35ac78f124a4f941739065126116a63cd804f0092128c2e78443094a1b444c58cd3009e0124251879b0b9e110c25286d112c63fe447a88b51902246c35c86b50b52256235ac4b30d3e1b9415e86b5120523fe3c789828b53013c02484a30f3616a42e7479b9d0a01240278c5b0f361e3c4ba479b8f36356c6698049009e316c49a891911fe226447b8f2d20f2314c36c86d11235314e0278049094a1a64842497d994e2f6c0cb8d4e91ff334c6ad879b126a01240278c5b12fa15fc21888fe92fb1e1c024804f18b601b4025815f12fa314c7898ff106ee0eac653819d17b525f6024804b0322064c5b549358092013c62d84eb0096246449a843112ba14844b5c7550a9125760b1907b1e6524d649a81630afa41ec823895c9233165c47fc78f12bd1e6e6ad8cd312ae1e6c4be92a713051e6e024804f18b61e6c36c8c810c2e1a647d8898307521e223cdce8512d6013448c879b1dfe25e23cdc38b0d3e1af4218877b0c221e6c47a88b7130608d480f88fe9ab710e47e74d3f89d6158c2894d338092013c62d8e7699a701240278c5b0f1e268264ac04f00961d1c2b18c8f89d6152262dc6870d1612925c4c0f9026a4472587cb0f1a7e11546994afb828a050c3af4a8995f6115c6474a6d833606645b6499f809a0124025839306620ebc15749998ba635024c7c4c31f9a128c8c490f8930305f428c4971893e4cd24b3c14d2342435a4aec3890e361c8c8408796929709849fe435b802e0d6a497c01723fd1c463aa8710924704fc1828342923b0f0c20283d29213103401b80dd02861f6a477c3c323d51f4601880cd0fa1239606a80dd1689238682c85ce90f31d243bb47ad89d61d1c54447ab810201fc33747a78662419c19a47a5884e50223a1c26321a518d604d88e0861f12cc7e38f09114623ba132c6a1046a0af4132427d82ea041ca07915d013601ee8468e8502dd01de31a918480eb0e9480d403d802e012c536403b802e16e4092830d22721cc47434017861e005a01cc6870d2609f200cc7b70f49005e9b1803b133e006400b82bb26c600e401e8922803324749b1898e802f1b549b1803900ee006400b807b124601d419e83952406259c098839d13321d3c19a8f6f25ce0bd44c0857712e205bc4a5855102c6334a1cec74322a501d69b1891d131e1e9c9b18017007201d406489230d7e1b541ce85c50b9617344c0897112ce) (ReplayFast.packedGroup 6 0x254456985d107661e0487a876b15ca056434b868f0d122a9c38586df07562b2429089a5050e247c0fb82b0923f1e0c3c389e50712273a143c07f15921cbc3938281050e29cc06480232581148634b868f0f0e14847d88385123d269655f8ac9154e1a5c3478689237a0224533827b01c6098453982b5050e26923c0c7830d1e1a243c08573085648cc3e45011836e02221beca67154e2ab45468a7915920984181813f06f925464a883ab15cd254680886950d1e129c07184a107e62b4c3c1872f0e4e1a243c085d126162b9c1d88aad076625443e4870b066a0ccc0a5822292a32b9c1d98aa7042e037c3c1878712a625443ab87c3144212e436f8ae50ed62b6c0a38ed4a6172b9c1d88ac90e5e1c9c55f835f151a09f419a50118d2a1a3c25083e520222b241c4878708b61cbc3938ae712aa0ec40f38332a5ef1e0c3c285ce9b4310341e192129b0f1a3c34a84a09b0309bc94c4d7d9b0235f410c820b1b0d35f66c08d7d041e36826c0c20d0436085c6c052bf9b12082c6d14d6186060c1c6b050e9a1d202ea956c69b0b124e4287bd0f712393bc60a18ef0a0ab053c85f4fb984364afa1bed2ad06be1ffc429837c9d130bd47dc4cb39b3e376436f8de498831d442a44b79a0aa1eea17ec38f201e3a2481982fc96db3104659819716f12d8e5b181a1032a067c5ad4b63902a064c0c88b62921b4bac486819116d94bae65b890d17214b3e9c780a6a59304fc3f052bba5764b245a6845316814b2622a84571c694aee7188b4508b2392a7e0c213042e357201fc03f1f773f047dd52b796ae2fc40ce8beca5670f6401752a987ba188a951c42109c14a7e39587730cce19a4044529181d64f324aec59708622572946c15701e224ba944c23f24fb1ac434d527589d6158428a526d8efa12cc21886e5118e3bdc9ac88baa4d71084881426d84da491e0e281e4a47b1a3c34a84a4a31f008c0644117827e0c1408b50db8066436a8b6d12722a924360c9890ca2c3020c9924caf96ea32bc0cb8c3a94ff12c453f4d319a621164586514999922fbc1828cbaa21b072c32150a38bb2337a845c5d91855421e0728088a0eb173c1cec6d50739376e68b8ddf0bb2376a834c4390da21292816c04b009a0cc2111c04d0446022258bc23706d523f68b088fd04ba098c59148fd91fa2c5a804d10d1c99401e040808705c533b66638cdf0dbe33b27facc45032e2df27c8c4b321453e161cc88991f893de60af8ed78b4e370e22191fa982f35946e18305182d3a4e2238449005d265e8b68b96930f085c7b9462b82ea342a28ec73b115e218c834862b0a3a1d6a4b0d1491dc51ee64b089970966261a3b8c4310b2e15fa339c0852059177664e84551601167e62d870c8a0b19cc2ee859f0a06141439885b90b6616ec2d38a37149a29547e3889510c61dc45008e9314c20c341878551067a297c3dc87628ee319cc2d985bb0b3e29542d38a4d0b7228dc7e38897116a22543b88a271f5a13f428184e305ce3b5c530830f0e6a41a452f88bd14b53b5e76c8f790cae296c52f86451cc71a7c25993608ee31ca4398918f071a32d2339c59f0b7613ac521465b881e0f4a2eec59f09d616ec521859f0b761cec53087410b3e13f42dd8a5b0cae3b622cfc5bb0b7213f42ee859f146a196c3e190568cb716ec2dc84eb0b4e138c27e85dd0b3e28ac39f8a330b2a28b435e8ff50ce64b2480488c5146a196c4eb8ed90c8a256c15e940d247626ca32dc595145a28cc35e92c9211a50322cfc5a70b7616cc2dc84e30e5213ac27e85dd1cc6167c32d8fc5112e226445a88f71f223cb41c18ed70ee2290276bc7290e623cec7fc86c514ae278c10185a88ee328fc34f84b326aa191476c465b9472292c524873f0d3e12cc78d88f5116a4d543228ed68b3f17742d385bb0b6616e427184eb1cc6167c44c8fc50a063de4525459f89fa13ac39485bb11ee167c39f90070cb5167e47b8f2d1482167c51e465b9e5a13f439485bb0b4e1dc45258a470b3f196c2cf47718e7e1e5c1c187931e5a1cc427185bb0b2a22b444a887f1f0a1f0c3b88fa31fb215f422d4f858e7e1e5c1c187930d8a1cc4271859513ce3f642be8a229cc716545298a3b148a28bc39f84311f0a225444c887f11ee3fd479686bd149e29443e18770917b195498745dd8b4e16ec2d985b909c61cc427590870e6e140c2ca908b11e623c447b887f10c63bdc3eb8f850aa217742ed85230a4a12b41f28e63032222f2731c551145a398c52490750d9625d4278872d0e6a27dc352862503ba3c04828854b013a12927c2ca451f0a28ba845c7370b2a422c5228f3b0f2e1b141c189df1fb215f450a508b8e6e16543c987970d8a0e0c84589dd1fb20e24508508b8e6e1e4c33d87970aa240242bd88a3112a177443f81990a49421e2ca8a39145628ec7e2889911ee3e443dd83830d8a276c7ec857d141941d63dc8ee29fbb4d142894fd1848248f27d5c7550ea639ea514c0fb1e4d282607c919093b3010c92984091fa1113e34f88b5089e22da3ddc7370f2519de33d867726311e2690181308e3b0e643cb87991132421a353c2191fb90e6647b879711ee0e643cc467d8e8a195c3b943998e7e23dc84893970d4e29743ca8a570cfa0e642cb8f07147e1eec51443998cf619f447b8795272e1a9c52b86c50e7e0e644ae8a088cfb)))) (q (q (q (ReplayFast.packedGroup 6 0x25c3d992d7076a1b6c8328b3b044a48340c78025005240cc2d3816e967710ac78f44619fd210ac2304b21812e063a18ac7b316764f642f587a10f3a1e0c36d8b210a120c52590c7b316764f642f587a10f3a025c3c186db16420c560ad8623230e0c5464d4b218a1a063a586cb2116192cee9ec87a30bd6025c3d986db16763d242dc902896772dcc3d993d90bd605542868b3b0c452dce9ec87a10f3a1e8c2f580970f66063c28483b50db63aa42968f9b0936188c8d590230c4a4d9c5b94ea98db6188c2158ea90c86408c312805918b52d960238b649e9317ac2e68f4897c74d645f1813917ed2cee2e686e6963f2cec58f400988b20022590c0db16412c3659080df01ae2c32579c033006a00c45795029a052063a992c04326f94b5e04b92d70a16061296bc097031532a6674819119513e7636f8b6296b3025c3c0c50d0a12063a04bc7b320ca1b6c04b87b70f021e8c3ce87a116b23e74968c15b044e4b443738c9b09d60c547a852d1a2de2d7496b4f9b883a3e6a912c43909493e763d987b70f022d640ad80970f063e7418a91878c4614a43734f9d96b21e043d0879d0f6e025c3d986db0c46326e0ad90f10dce14b43214b598f021e743d1809716b205dc0bd890106692ffe8c5881496b31e043d183b50f022d648c587a3053a0cc25acc7810f4620565ac88148f03025c3c0817702f620641ca902e8f4b35045e58197193513c627884ed25091e063c083a523d51e065ff878102aa1edc3d983a90f4a40a47ce80492312462c7e5843927d940a6901940697f71a349d547a581d61edc3d28bfb05ae0b3485f918b094530e63a787a68f032ffc61c86db03121edc27e878107520b34887918b0daa129c25192030792286261cc6db03121edc27e87810b722fec5ffc39507692fee85d9299013240a25b9d00722c215da5b1ccdd0322326a5aed16f22d11d360218b5c88c319bc11492d0852f037420a8f72839b00dc06e8bfe812f1ecc211874d0bd6025c0ad9186812f025c05c80b30f061d343d0929309fe1e7439981cd0a1a14245b182510f4611c423083b5052a0a5a572c0db15c91d3604b83d9016611a427f85090e9a0e548878e7b016e46c25b1c3710311205640a8b6316e6068c61c4bf597ea2fea88bc07116511d363a68f5127d62ca2753cea715c9025e3db8096967f06440cc8cd48b93036c912409788461ecc1ca93730b921b6c3d98395016a056c1da8097167d2f9609e8be4a21b2d9c36f8b6e8b9313fc284850d0f661e0c886806d015e0adc3a68189021e445c2e4906f02dd445e3a68f510f4615341e38b28a21b14242868fb49d4f037c9924097884613fc284850d0f063aa41d4874b0d9e3a9c0c48fb5221e043c135827307ba49f404b849322192cfe13782730c4100260049117001d2cee59f86df16753fce0209394801f00dc3ef87eb08b2474c0078ff2a72b023401887df0fa21fac15e80a6a22f1fac88b539198fa00ba5ffc40d1ee52fd65fa86df17fd33fe67f86df1a294bc61098305069145ee10b8d0386060d221cfc39f066133e601a841122f51f4668187d0852f1e0c34d829706612d76022804116b933c667c8d15042a33c267cc213043633e2679c22525e24832638c04d043e0222482c90506060c146794bab98e2065c5d54c67893636ca61dcc671986068c61d538f974a331c0ce8c6a98cf06840ce8c66a6f7342c0c88c6a9e273c4c5de8d2f032e32329bbc0d9019a2f3a8c0c0332301269610d89a4a6eb10ac3b593190f914dce9018576a6c70094014816ea6c32f7c0d08e289d9b03747665213881a484a9acc13f027a04d46275345a3b605ba99dc40d07a5421e0249086a183476c05d4d038fe643025b6c1bf27e52d665b18b6d033606645ac4b219a06035406e8b209a072c1c06c8d02837306e45c180cd160d4ce665c8b93033a315a5d1c19717454cde5e7819719392f960a1813717c942ce15b8fb4a163012407080888f3f1e0c098879f0e9e3b42766c0cf179d2e8671285d71c352bae7668c0095cb42cc8588ba08dd3108457241b981aa033c57541b5836a06e404446e7885615da338c6e90ce21b9a04bcedf0d9e025c01753358bae36da960cba51a16065c6354ae581da2b925f4c6a11215025e04b8c7d030d2d4e5fd8be9032e2d4a8ebccdf25823512808c3bf02b240421a4c13f23ae0d2204fc24b013e0aca992c0d117154c663378edf01114c2e8e584a2a60f013c20c8088a583064464e479f8f0604c43cf9126815b09840564b6580822d92574c0d101ae2ba2919c40b12c948561e585169f9b010c7e651878b9a15da87fccad032e2f827d8c19719513d760cb8bea95ff065c57f4ecd97da065c5ab4ae5a3b6430a56fc0472839046609e81191d9a5092569c13d2831299e07392a2934b105c8c34951a42a04c248fc0ed09c11e0687f9179084e1452290c13f1eb90df6354937a850f0df41438ad314f217642eb8adb0a162b7a1bec2871b0e2b9c2e8852115a6176456d876d06fa0e9454281991591148655682871b0e2b9c2e88ad30bb22b6c55f83030a422a141be90d90ed603dc9838ae48a432afc181813d141206640cb81910ffe2b245398a8d10824fe475a8aa6850f0a1c54b437d883a14d40a78576850f0a1c5738ad307660eac1d88adb157e174c56f8175030205fc1be428795ce) (ReplayFast.packedGroup 6 0x4f3e2478caea7231be434d50e981da43a2813cc97195a18a46304e87a6c64a7408393909963409c4eb4c3d8d5211ec7434b77987a2ddc0cb8cb0990f058c5224bb78f2e23c44228a1513f244f44dc4b6b96d606640cb8bb696d7321c0cd8b6a9647036c06a8b229bcb086410b8de4a78310ac213870ea3ab108c8ea53bf83ee0cc291fcf43247d4eee024804f09454ede100802ea71b1b2c9c64feb8ef61cf47f58f2ca5c71aa497153ab8716273a510c389143d2796510838513c94af621c82a325794e7e0ca8e28a72b395c72685d71aa54e166a58ca3032e2f6261dcc3b189331240cf81a116e131265c081a3189130ee5de8c8d033a33625afcc3b16bd312e206928a96b72d6c1428c4aa5d7065470d4ff5921a3fd4975537d952e2a340c98a72a6132a3c0c88a86a0ff4c2483f4c6398c62a5a9bdd3851aa54dd6594833497f32fe469845a98e6216a25d7cbaf1a3d3bae1768eea921b057c48651bf8d4246fa491c213124549c620288eea40f0d44a1450c5841243123cfc74f0f3d426e1049206887710ec93846698cd244624acc44112b116be2af85ae9d0f1cc474346a781be1a9a5cfc75121352dd65ed8d4f0326339a5afcb9f16be067c5ba4c63959206545464b9d973a318a9b9ccfd18c2065c5cd4bb39766386a9b3c83d068d4b16344869508f9445e54c8a87032e29d271ccb891b61072e0e581c7046138c671c8e311b6143ce06c94229ddf39348798dbe9b87370c2e74e33809e00bc2a583c70a2d2cf659e8e49169611547194eeba22e400a717ceeb1b9f3bbc4ad4b43828604dc6374b0f9c2e4b146d64b0b96162c3a593cb2708ae11646e74b3d9c5e2cf42298b429c5f115c22c8e2e8d0f1a1c34682b09aa345a480183329a63354468386df1a812c2e5858d30a59b2ca49665359a6b2037406d8db4a6b3341c06f8d4099ff33fc688535381ba033c5e54c33981a30cc36f8c28a693369c70386df1bf14d160b685cea6730dec5024e939d2647ea88cc1df22313e560198f94a25b44b437250f9887243e48e684769d533aa46a553379aa64c46675819119554b5e58984591a6d4b468b7862301760094906521f82ee32ba312c1db0c4947b606980df17492f765ee8d509aaf035c06c8db69747084c1068d5695d32e8c68341b995d206e25d1cba318d1477609e814318292fde5fb8d06a3ab109c23b4b0b88ae114c5855187a782348a887d2470d35441e88c81db11a52bb657e819715d943fe87f8d54a12b31ac0cc8daea0732c4c6a784571a8940a606780d515e1409e2cb89dca0474cdc6a24e318dbe38c2800c135027e31ca640c4391901310e6218dc095d3036c5744ea7826e050c6394c85995a31ac36f8c9c9887360c3148db297671b7c7154b7b8d0e4d22572cae51d4d2d9e5b38c4316f6068c6684b67990a2ecc5b34c85834206746424097812e416a7fdc98312be165c4ba4ff18b2e26da66fcbcf19be067464e468189ca1a027f4ceab19da06448eb8ef30dbe32b27d8cfb11972315c0cf8d2e96a32c945a886df16893ec67d88cd9033231227d8c1951ff53e76039806f0aed30ae6158c0e9ea3125c9f34c2b986e1b7c6154f4983262ef2412c28510493c7e21384e0995f4ce46578b81032e3122657c19303222dc25c1ccaf1706064c0c88b5e97072e0c0ce8c4c9de74dec6634bb3833e2eca755ceab1a153aa66728191194533ce34c84a0995300cc7b94bdd9f622f7264dc247209930e604a80ba8b57037c09f85aa93df3bcc9598b2085730c9c15c42f185e20c324f6c9ed096627ba5b2c04316c92c7e01b8031163d2fe66548f9d17ef31a40c88cc497e7021c8834be5845a421a5f1d1d508b244725b9c68b20712d66343931091a7152c5ac47658e6a234c9fd476397ca2f8a389c4530b5504463b187130ec9025e04b83b10222025c1d5920296b34efc01746d7866a2ca41ec89008c0747749a241118f66044227ecf010949044604b86030dae43d40398087083a108c80083ab16b2044408e874f066a30e417b8bf3204d04465ac80970c060eac87a90010846107404380730dae2dcc27e81750daa1d3c0888e5f066a30e417b8bf3892e031c5904b7387562cea5acc0970c060eac1d986d721ea400420e808723c21b542528699056a30e259dc90110320cd2482c59713ed1e7e1cd909484eb09d490f46d78f66025c0ac86030dae14c4482906521ea1e7c21186228daf025c30187b30756480c36b479d8606148236bd0f522aa021c3a78e5f0052042436b8332812f1e7404b8783062e1d3ca138b3b031213f486b4b3b862e4f542758f50964300bc2a583cc920b1dac373479f829e1b9c2bb80870846483401481308f3b0e5404b814f24061e7a3c0c90517e62fdc1808bf88c87084c29044618d424d4a18ad1ed238d025e83286db0f66025c18a84610e9e1edc1ca86430f421e049684643872a1e0472f910f0d0e43c430f4461862a025c3d9878320ca1b6c59d85eb0f461e743d08781164214040aa8f9b08c20ed41128cf30e664dd416c900288c34dac8b4864308c12c8636d90650f061ecc04b831516761e8c3ce8781164213f40c283b5044a33cc399810f0856186433781c720063b7c1348ff096770e541da8b73072a4b5c08e906516b20c5436d87b3221e2cec112920d004a40cc815816e96e70e548878b59062a)) (q (ReplayFast.packedGroup 6 0x44c476c811f05a618d25dbc18f0242162436582d51eb2316426584a5083240125c7c07527f20ea44a2918696f72dec5c78b6b876a2dac1dd4b8f96f605ac2c387851c3a48dc3e44b7b80ea4d1489a8c9b02be2dea386c6a50e192416529890514a926662e787a7031e04844cc8f4f07c240124ccc2771332076c8264b7b947628544fc8a5513be1cfc6fe4b698e9248c25a3ca451d7e28ea4a2c9f913720dec50a49058e6e2eda3d3c177268a13c237cd239034901d6920807482a7086c877407582a601d426dd1e9031111261708904817702ec5e8415380ea06240c592b31bea136c0a98705075e45e43e481210891054e03a818b2566136c0768df503121e9c0498491128a0ed437c80c902a642ec11f82b11d6e132c5b54adb996e067c62a4945a56601d40c587a709b61214248809301da03241548ea909b62b6c86390e88f4f01d49598ff48c6b0484732851086fb1c9c397833486170df4a0b92e285fb1bf416d93fa823f1e9c1988ed90da218dc25240bb979217645c7407586164acc17e80750176063c26d84c709821be46fa83af098a1f2408f81011bee18d40b49033005e152c81a4635928a4d947d381211f9502ee185818f25660bf405d8df509b613143e484c1098e10e41d28635071e3f9c090808907c62dec28884ab09de44bc32f84008c6b37d426d84c50f921304263810102de04848ed83e316f6144431a865f225d2b6e56d85d5152d0c2e95982fd09b605dc2348518823f047c74d8089044a0c2a482c4390d960df416f930709491be626283b507764b5c3e442fd80ea4acc6fa84db1c9e063c080890516d205a45a380e7090a03241c78fd905fa40cc39886f9005e34742704b69a56601d426d8e4f031e040405d9389256601d426d8e4f120a063c5a3d1e92709241603a92b309b6393c0c781011bee37d405d8ee5024a24140b491e9168e098496e903316d200bc2a580e7090a347406484e10df20bf296ec3a9071e4bb45744b47962217545a352b38176173a482d2b306f624144f952b39422165c50251cf8db20ad27f8d2db1cf53b967f889b296d325145b493e29c2b1c9c3bb424381f24da203ac0bb048638541aa80749dbb1ca428842fb870e3b7203ac07501761f2417d4e1580ea38540c78121020202ec17d87c91dca3d3474d8f4f225e4d0a7a6c6b716e63c2c23e824504824aca772c07501760bec3e48e15031e0484080913116e62d6477285cf16b22dcc9c484ab08363d348e79145080144c693584499d3644c217dc5cf1be901d605d80750487173c26d40758176090c35592dd268a37d417d8074848702ec16d84490d564b740b28169048609ec0bb9106a5bb0b6c35592dd09e313c428952dd82ee040413d824502dd4b5e26384c106b5431e36c9288a14313b4289498993124e5a05dc0bb28252dae1aa87c893cb0e244d8493da06a50223d3c7490f4d210e10183308b474eac4f240bb8b4602ec42142b3a48e0aca421c93d24821f2426d858702d61e143a490a10e65168e2d1884296d32dac2ea8b68a03f16f43e44b698332066c5b448439086504a4d2c1471349393e0768c389087393c05d8fd7091e407c96b900524d60ed41aa83bb1086431a96bd10307760ed41aa92d6a207401c88152d7a4821f2280fc0bb02d6407c91bd3e121432664594501fa482407a652c1971949407e27687850f924014189926b077d393e05d8e151fae121c2478167203e19cc0988e4f2142401493591b786aa0ed2850c7c91e25393e72790a1203e1f244be4e4f89da1e1472790a1a00a3b6493590678c3609da727d01f0f92393c93592dd0baa34ec69b8fed25ae46da727d01f0f92387618983be9c2b45e40bb851881770de405d424984920e3c91b4dfd85ce4f9268ec42108360f3268cc4d109961f0c1ad877908931bfc850423186a60d4404440bb8b4608c472782e11a3247ec0c584490175346616f82e11c9e419c090808905aa1e140b591e9099624f426d83af07521bec37885890d3609440e483308463504c7278231127a0efc26584d11f6a0d4476142319936346489a8e4f254e08c468e93651bfa0e947d38e1d1c2a17646944dfd9c9e44d49538d19046234749b287c31bfa0ed29a0c407234d37f61c186cb02be44d46fe4d199a32326e36584430f0a1a944cc8c9b0d35346672791350462346495393650d961f0c0af8dfd1f4f0e241c589d29bfb1a9496d870b1f4e19143cb88f311e2218c42293410e2e37f44f8873514454d069a09391141a3b8c511539185ce37f29a0c9f51dc627fa6fecedd26820daa118c4430f0a1bfc26584d127223ed409080891bfa0d441da82a5046137f60e28dfc9c9f504c78b82411bfb41344ccc3dd20091f5635e87d50b01136e4cc84da9bef4fac70149459a56387c2ea8e22927b24f44a24df5a7e6395a185d2b9061534766fe8d1d0bb237da26dce4f1a95135626d84d50111346668c85d50bae37d2a0cc241005d393e72485d91c9d504e2768dc30b19502659493e0a7fb38842ea8d2e9c8b435c43c493d927a35242e98d44933339144cc8d469e2f1e1478b4e458baa175c72253fb81da47fa9f9cd530baa394a9f6cfc711320e6268ccd1b0ba634629f5cd1f0baa37fa9f3cc1f1b960c146b553e39722068c62a53918dde4e429eec73711d54eae1c493aaa7b30e2489e8e7d2121) (ReplayFast.packedGroup 6 0x44ac1f186af1e6e45940908ffd0856022429680b708764b1423e843f1271197e359804f0cbd28ae7488a2a8c0f16cc30353459cea28aa3b2c7390ec92b1e56387a315b13b161a58ec4a6870ebc1d68f12a3931d4c8e45323848a506215cd1f10571321e6438ceaa57f4afc99b52e182be405a96ecf01274e00ba96bc6450c8e4e82968c6bf259b08e4831872123314afe7f3937a9ee3085c7b88346a5674bb49bd529d84723efa738cafb1ee51516097854499e70bd47388ee119e51c1e34686930e0d4a56366935c9c3b38741dd528f9fee47ca936d39b1245434e1c4838b13a141fe7fb8330996f1ce465b4dcf9b9e3cb208fc11f17f932de35d93228ecb18443238764944b43b422d49e993d20e14512475d8e6e1d723d3d07f0f4e32dc0d08b90a0ff1e9c69544f1870613c21b1c6c506c52ece5d984a2968f01245a34ea98e6241fa369c0a51d510d1609c83448b531ca42d441f98da607e2827c69f24d9276601890d28cef19dc82746799e6e4b4233bc6790ced220609d89d88e831d0444048ff883e23fa7e6c4091f994a2e81692cc996332c44ef45c9828617221a2c20d0689045e10981169453084c51447e981ae1fa293cc5b9246149d60119298a49b03cc2138f5aa47304fc78652378a3622328a9c6d922a548c6039806d09c148569e085769d8b3b1489983310ea64b828edc34b226546d620b924ca03b13b480e90a0a357386c2ec8e20a2cf1bb49c944d585be13528a2c1390286315a5bbd2f716ed3c0e2a585129d671e147594eb99d724afa278c4f1033606545c04dfd9a2a087c1984c4f81de0b8a5c2c6a524fd2dde78185ce96c32ddc5b08b85033a313a5b0c19303222d82110c22106693456198916704092eae5d58d1499c737f467151319c0a38042e98dfa95ff2bfc7104d5f8aca0572108c2170422357a897c755066d443e9449168a1531cdc854875ea1df083c56f50e9806600dc61250c7a0523aa458950a3884249d2849c56107e610b27e9c6c505212d165a28b489f171a347c54e2d8812103c71647478e8e158c3bb4cf98c6e4c0210ac21519f13a5627585169bf30f0c20291b507d935862ea935e9a871cc42a44c19828e04fc60c4be7827e2f9a69ecdf91bfd2f9e09c8be68a8b15140278fd29a1303e44a147ab9d2a18dc3d54d059a7a1d646a14c119a0a1d646844c039ac2300c1808c10a08f08a4357910ea06b106c61f4df99bf2176468f4363870e48fc1b14e638c8e398a818c6470a3a23247314feb86aa153c43c46678cce45bc21187768fab13943ea4745805a100232fc7530d6647241fd93b684cf1a8415e823504cd19763088fea83f71d1432f81fa83f307e432f928e87eb19741fa4a0b8e6e1cfc505476585ce1d92812c15f27c9402635783e324fd0886110833aa00b0b9c75f48c187ba0f3498783e50c8a23021fac3f50d651a2e3a2914488eb1a2c23a4ff182aa3e6a7ecc0d325153dde36682cf24f13d761f190469cfb39f417d47d18aea15cc7e5469180821f420fdc1fb23911a2e34586910e0d39ee7808b2097674fbc9ad4adb976636ba50cca191cf64852238cadb08e234aa41bc08d050a20da7a2d02d26e93c963a78395076e0ccc10f8f449e1b00cc8128d749d73083410b8d829d5340a40668b9281a3085c06892c89d2b107c8d582229b8f085c10c8dc69c1f4a5482242ef85de4a741784dfda14632e25a2cb130bb22d12159c6d9248e18644b882b2906f085c41847efa012354a163c0d7129609843f78837058d37de06b82170fd1326e33286630111321e9cf8d529773023c0488af097332e646754bb799d638245a78dbf186a390472d894b0062035c0a08047081208647bb4b999b7e2d3c61a8e091732379a3f4c2610fd2252a49ec0fb12792e666ba909312952e3e75b90e096f71a2c348870a968f024c8c581fd005d0ace8b482b295b711c456d4b3f977233540ce8c8895ff386c2e98e2495df10941114a7d8812105c7074999808a01045cc493d860650423d3c7a7032a4f2a3d3ccd503362df2238c4710f4d241616a8c588f4f2cfc622470381e61c0c88847a59b0209bc012925889e332e45c981a11a5d0bf637982fc88e306540c88c8886f338a40cc8caa823f3d745aa4075a48213c445484f102d20de403a87a5023e29f4807411f8f4e01d4278837908e205dc3d2811f07c611da08fc4f102d2047a312cb1115fe2bba08fd1e9098e0324278811f16d218923d3c07509e20de423881771e4a1e960af8a55147628bc522873f09ca10c42c0889911ee41f484689de8c6b2ee464481971a5511c603a84f10c6a063c0b481650f0e047c28c8f0d2186403c3d280b707be11c41ec802f049a3ae48d847a5a31605a428c90c302ca30e494c807d02621e942518ae91cf63fc452886250dbe195c5ee4635a47613c2312c7c926f513c631284f11d29189603a811f09e2478c50a8c870c6913c6312812509e11896312807502be18d652a8a1513f20b9c1c48b468b93085c2e44625a062047e920811e8b131ac4312411f823e370a233c3b50df60ee208fc11f0b9d0b4e2339350823f1e9c0c791e902d6161c9a2899900ea44d408f8f25127a25143e482d31209047e03a8999268a44d43d3818f23d2161c2c48b7b171e2edc4a2811f075e37b4169cc830332348a08fc12107720cc43e48059043e))) (q (q (ReplayFast.packedGroup 6 0x86c04482ab1b8219648ce42ef9b7e009c68581f118d60bbc6d983570c5636f43f98ba50092038c0b9848f164a36dc6ab8171080e115c6078135078244744b285d31b62081c6dc815923ed1fce0138d0b10ee009c68581f118d6068c7528da3027218ac6de835705de36cc08a87fd02e61fb401980271a1607c46358139164a023406692cf23a6319c9f5803e86af009c1ab8d0a85df009c685862b06ae0bba315c0270c550bbe0138d0b05de36f40138d0b09362e940b88c0f004e342c0f88c6b026a0ce42438db68e8b0c94a134637811210ac6e0441b883e33e431b874486af07c463580fd01f221dc66341f18fe636dc07881f1181e052c1ab817304fa05d45928ba51b7a03344558403084e108420d8db91b6236cc0a08be2915736a402580890462081c3ce8da286af1fcc6db81f1181e0d5c0a0813f1b72368c2138a1686af07c46078cc701f61fcc6db83571b4622ac50bc7f31b6e03c402582309157303c210841b1b6236cc3ffd0f702290d5e66388ab0ffe21040f88c0f06ae36a2455c1f12192303a3f9ca1703e2303c0d588ab1b4636a43f98cc71aea1ffc4208356942f0edc55489671b7d1fce0b98b2503e2303c13e8175174a36f46d492230fd620f43f98da306af04fc1ab47f384fa2e940b98b2502ea36f491187e70fe6023406c831f142e3a921abc33d06060edc1ab8342942f360c14580c284eb2d645b9928883e3310c0f88325076d07c66218da3155203fc0a58df922aa3b1c0be942702fe0ca45928db91b7a360c75c804503e22e9413a8a171aae122c24784eb0a8509d6209840904ea36da0f8c1471b7a033471c8db7142e07c46df4a17828e2aa40078a169c7303340188f89244537e61db8c4381fe052c5548171198e05fc6de83171b7e48b46d9817d164a023c8f4851b063e3b1c02581b724aa36c422c83c31bf2484c621892f1b6d35760a7855f211132a621482229113204419f888898cf086c56f487782e2303a1e0c457097621dc08a4339a196488a177c17316490aa66ab920884eb122c6d940278356009c9608dbf091e36dc53793ef27420aa46de933504ea06c4592881308ae4c6a154c1ab004e3bcc154817b16490aa60138c6b03563bcc9608dbf02f2303c07c909505de123c6db8a6f27de010c19c8dc105524da219cc02703563bcc0bc8c0f05de06ac01392c118d636fc2478db727de4e8407c90df0ff2203c0d885d10bb236e40ad876f1f3614246d991f91b610aa610783191b0509d60138c6b1b7e06ac96090951de62aa40709189231605dc24b849b05560aa46078db31b060ce41048d5d04ea30e422592931c710ce60138c6b03563bcc9608177181e03e46df848f1b6e29bc9f7804326d10bbe0d580271de6319c1e08da30356009c77992c118ce31ac6df848f1b6e29bc04d93ef0092010c9d08f0d266a2c946de81790b0a303c1778da914121ff43f683391e46357475c821b22d2370430d8253232636c2633c0330062303c0bb8b248783009c6358dbf03564b04779809b27de4e840d8880d10ca368c2478db714de010c7788d5d1022012484a8aa91ee63ee41038eb91b82070c155820519f20cac3138db3021e0fac1e0802e94df101c6334027804e36fa50bd2551b61009e9648db90356009c2ec8db7091e2e940cd8daf06360efa013d2c91b72009c28d853d1b66285c6638a6f181e00cc7e08409008e4e846548f729f8303740678db7091e2e92654d2c9004e146c7ba8db894df011c9d0817702f22c946de803101aa17547ba8fcc942f009c29c8aa9032a47c46d7435786523ae2013c0271b6e123c9648db9004e36dc0f891e9276e04c40a68da3181e00cc9d08123174a033c0cd8daf06523ae48d383031b5107c620484871b65009e8f493b7026205349648db9274217642098a17004e00b40f88123174a066c6d783291d7232a20f8cdb90826176406e814d1b4647a4607803300fa4e84554849701921b6424d8db3008e07c415389711952086c7e086191b8107c66d980471cc20a046dc8413010602145548d831d721f7453788270db607c46698c431aba19bc30d861925120d5c93f4a17a76e04c403e804b279636bc0ca819b198e2e9404d92511fce285c01753cba59236e420985d9276e04c40a691e927420ca46c18eb9008a32a606e8ca9181d4ede0838cc7032a36bc1968aa9224d4b269db93cb1b7e36bc6d191c52352331c07b80ff0652064c6078d831d722e9402293ef091e126c6db8db3080e4b229f7c0dd091e36da9f5cdc10c3636c29e5d3b7063636ba9dbc195198e47146df53a1955205140a18137027a36e46d18c6b23ca303a786cdbf0356123c24d8db7266a36cc6de8047080e05ec0c18cc71de6303c6d481951b5e0c6c1948da31d723c329cfc6a523fd49c61178eac9f9b10247e6888d18d6146c8f44e8d97b62f0c9388bce8ef31de47468a528a8f04b43aa85650a8d422e285818a9eff174c7294ddda11630ba3e0c5d91bb919b6106820f1bd119ae2dc8f4f1e9918363e0860d1efd181626686048c1b170c335939f0cda06d42b387c10c194e7e2b385c31f514e4e0908d5ea72329442a88a5ca6eb15c42b68f58a6bf057c657535d8b8a025c9a8c5b30c113f9624993309ecb3d947f28f58a58b28444db837b13ed3ea60258fa8a25747a483b443f87c616e47fe443b89d6) (ReplayFast.packedGroup 6 0x1d12440c143100b036c4c347f38b4e47ec0b885188fab047476347438eaa502c49c4713991606745dd46d3a35634ba315cd2f1e92336226cc5a509f90d5e7a58f5e868b13ac4b543099e0e427a154c02f07ba2e12104c4310fa901865d88061172608240b98345175a012c1d18c3a841301845c9804f178a01345cd804b16e2007c038812315e200c4104817102fe2e045ed8bb901fa0aa45e184050786116418483d110b221743e587eb037e02ac8718b9686132bc40308b93041205fc5ed82a9178611640b88b8117720d145d6804d17360bfc1848743172d0aa60258b7100c22e4c104817117022bc41a28bad009e2f140268b9b02461b4c2868bd702760eb4013826113b10826578806117260d145d6804d1736012c5b88b5706ae2e5c10482a901ae0eb4013435784c64342104cbc300962dc409a80f9009e1ffc5e24061809e2f140268b9b003e01c40d5835704122e5c0f2825309b22bc4814871316ae063c1548bc307861fcc107820b00c22f84013844b08aa2f3c31587030bea2f5a3f9c04f178a2f0c202804b222a2dc2154c04d1736186c5f0820f05511c4e0188071003e0794129804b16e204dc0278bc5009a2e6c09187131786186c287850d17c22f6c5eb820f0a3e3582389c04f178a1b4c01881230786247442d885d0fb61fac02e806117021164375c17917b513661ab8209172e01c400f81e5009a2e6c0258b7104de009c10580db09b21c4c5ab44d980962dc40278bc5055226545e142a9809e2f140258b710c3648cc5f0420980962dc409b804f178a01345cd806f00e200d410484d917861bac3f98b5721a20aa412987fd0dd21e3c5e747f380962dc4389c1770e251bae26c8bc3009a2e6c104803500962dc409b804f178a048c578902904c643445ab850f0da614345ed8bd70a3e175444644d9809a2e6c104803500962dc409b804f178a048c20284d915e240a41318a6b0fb6434422c8f6b16ae2f6c8c281791701136626c8b5702ee06ac0258cae89b301345cd804b16e2013c5e2806f00da01c403990d104a643042258b8886af013c5e2804d1736012c5b8806f00da01c4039812516ae0d5c81480db1d9a009c3758b9721a2094c37484d921811bae0278bc500962dc4037801b00e209bc6c086e909b3112c5c48bc286af0bfc0258b71024a2d5c23f87fd10be00cc09b804f178a01345cd90ef17c213641ab45498c362f0a26cc2ff00962dc40928b5708fe1ff440d804d23362e6a1a2c04b16e20d1426c85490fe62d5a369c40508122f0c2868bd68a93049426c8345009a012c5cd820d16e204e419e804f178a24a4198875509d61524286850b17862f6c20286eb15e2002406b86d3074e009a375c04b02fa487a26cc33d003e01c417f9175172e079426c826f17620c0c5ab817d077d136626c86eb16ad13665788031009a012c5cd820d009e2f145b884d90a1605fc0bc8bd70da622045c044d995e20d140258b71027213645c9817117622e0407e812b100a3dac4a5819f004e0e9c5de44d980e20bfc00f9175172e079400e936b068a012c19e801b0356062c789937b077e0b6c1ca923b02de136445585bf12d122ae036807309c21692389c19117011bae1818bb08c6f1d5c1a3434580962dc40278bc517be147c5eb804d1736083409c81230c6e2f3c20383450bca17b45ed8b931d9a090c5ab850d0e262f0a1a2c637068a012c5b8804f178a147c5eb851b067a3e743ab87490ee61bac5e1850d0c36265a31bc04b16e2013c5e28bdf0a3e2f5c28d806f0c6d0d160258b71009e2f145ef851f17ae146c037863711562f0c0258b71009e2f145ef851f17ae146c0268b9b041a01bc0398123179e0d142bb85e50bda3a345c9885b121122ae0258b71009e2f145ef851f17ae146c03788ab0c6f17a431b94049157012c5b8804f178a2f7c28f8bd70a3601345cd820d00de01cc0918bcf080e0d142bb850d0bda2d5c5c980f91d9a4da21a2c04f178a101c025804d067a0cc45b88b9b041a04e409187570e920d1419b883f05da23ec4558f228dd72f3c025804d067a0cc45b8804f178a2e6c1068139024600dc3758345107e486c455c78f23da0e9c5c946eb806e013c5e28bcf080e012c5b8833d009a0cdc5cd820d0272006c010812317620c045cb8ed51dd64ddc8f6826f15e118de0258b71009e2f1428f8bd7067a1d243b98bdf00da17a431b8f1f0e061bac8fa4637809e2f140258b710a3e2f5c037851b17be17a4a028757009a2e6c2258637175a04e410683e3178610141e183d11f86218243bc83b06851fce84e93f68c6f146c28f8bd70ede5012315c2070c56082c5d68027085203cc01e83a11e2518ae204820d02461b4c5c9813d00621f6c42d8f230ffa2a0c1abcb970c3624745e142ef841a250a154c30708fd07c620981470fb902a63659178804f009c68581f105de4e3c6df848f05521fac40380a885530bbc66380271a160d5c0be8b25011e05fc6de82a91b6d02a61778cc7004e342c1ab817d164a023c018817f1b7a07c49c780e302a231ac0cf8daf0746368c09c8dbf0092010c247849b1b6e355c6d98a6f08ae494c0548db90fd61f7c7dc82070c6d0d5e60780271a1607c41778c6b198e067c6d783a31b4603f46d48303036644840138d0b03e20bbc9c78c6b198e067c6d783a31b46038c02482071d72)) (q (ReplayFast.packedGroup 6 0x9244b4824913060074124899a803b007c39f801b00de0a24a02806d00e6154401085a7058a0a3427085bd00390a3600f879100363f5c2d38dc302be01bc1449405226a16b4262828d05a64244478884512623efc98f82331e2e242a169c389003d0b1600f8289095a012402585db17a2327c45188ed03461e5a010c551003e1cfc14484ad0042176c1c888a5114619ec36286bd1dee23b44568797122a25b41c186c680430a2473a8ffb098a00762a8801f003601bc14494050f221f2456e84bb1f65006e027804b058a00740dd82491306006c0d58289095a008447b87d70bbe171c2db8ffa8043007c7968bb91315006e00e81bb0492260c024801d0376092400f807100de01cc144806d09c24c4c169860300960db46248993272e23dc3eb84eb18760e9c0d584ad0036008425885e085a722a43c3828900da01cc00e81bb090613840b8817509d6144c74a852906e20b4a1b6c01d03760db4124c28900da01cc2e2401d849216f400e85c30b060db600f8791192a1f2200ec2490afe006c989801d02de1e1c024804b08d63c4c1b6852888d7160c144806d091a120c124857f00364c4c00e816f1dda1e1c038872b201e0b8c1dd836f0d360b4c2358ffc8b070a2426282498b8615fc0af801f0512013400e801b009248c42e38eff0b4a05bc7fd8249192a25d44cd895f1f461ec22bfc2890092012c2bf8583195d15fe00f87910b8e01345548049009620541c18289095a325473a898312ea262c4cd83990d821cf465788990f920e9437f84c516c2257c7fd84310afe0e448528759032606445b745cb8b7240da2d2c7bd0b4917163c585bd09c116961448f870f1648c22c1c5ff0bde3ea21c8ce990f250e3e368804f009a412a146cffb02da253a00fc28d071e2eec1c783910f860a24036807309c2007c832892920110e46146838f07221ef44d04391851a0e3c144806d00e6407c270428d871e013c00e801b0092012c14687b70f6a251c2e587a302de17ca1c7c38f0b0606ec027801d0036012402585c520a6172c1c8816f1fe90e3e2c192f3071e1e0c144806d00e61b542d2861793fe13822d2c04f0092172c7368289095a1314953804900c2012c4af898312d225d47fd8fc7194e3c240cb8f308b3f1e0c36a89fe8b073a444d044bb891a27fa258c54f12221d0a1c7d27905110bbe09c82ee85130a2425d838f1d22264a1c7c59f0976012402586170b4a0e3c330937a871f12ec2cf82890c2e0e3c2d2804900c2013c026804b02ea05fc0c08c491876337c1d183a701a63ae495b802720021b7c2c184b1080e12e44ab90ad20d225e22c1c04900c2012c7f98b01033a2c121c7c5a5009e0134024804b0efa0e3c0ba8c3b074e454a1c7c04900964dec7898caf071e160a3bec5a527761df4027806d0092249c48d85a5009605d461d8cdf074e1ee40138f0b057a243a3bec049009619867898caf071a160a30bc04b009212ec0dd937b0b82012425d804b03763c4c038806f00e632bc036838d0c05167e25d905a851b1d3c1cd87a08513167c25d8e7900920184027804d00964d6c30b892505120a2c0d18c6085130124027935b088625d43be8617124a10bc2db895f0d960184037806d009a012c0388073191a386c5658d91051a0a2493d890b21821a8c59c87e308ae22640ce857e8b3f167c25d8e79072a26822cfc4bb00920e0c027804b0cc24eec36585b726b6167c21784431cf2266c4ba90910e6e23c477b87bf0b8625a48ac815f037632ba3dfc975070601240258ffb074e4d7c80b4661809e12ec024866117651e8617a8cb48d8f013402493168be720541d8902c8b07007400d8f8c897712ec9dd85f31a661b1c2c187a113421cdc1c68049049226842d28595124a0e2c036804f00924d6c48d842f08860ddc97089748f431ed4363c9830eae01bc036804d009201c403989930f923b7c3d187a12632262c3df8647179a365c70c828b1649160e4a787b5009e01244d086c7133e262c4928f2d11e2211443a85a50b064d6a43ac239070e25d4832893105ce2342395c04f00961cac6a147b188622de22f9cd330be6266c3d987b08f7f013c02484b3244a257a3d8c4bb1326268464a89691ff223c477b87b112be16e46ad47b1992a25a44c18fc712ea169c2d245f38976013c02487bd1336260c3d88c2d1342262c79688f11dee32544b485b712be3f1c4ba844326b512ee25d87bf0f8e264a25dc7c517024eec2e18071170a189c5e087c500e61b6c3378f2d11ea22d445885f30bd6179c2e893292562191c5e192970ce21a7c25d924112d112ee203804b17aa034c25d887510de16746528d4c9787013c02680490576454c5e18bd5050a1efc4924bd58092012c5b7851f17a92f0e3df896897834eec2e28bba970b2ee45c24bbb8f7e26825dcc04f009a2e96368925a970b1efc4c54b818f7e266a592c99f12492aa677f85ce8d8f013c02686c724b52a0e39b914d1da529be6898c6f0322332200bc4eb002d1d1e322874693b310e44ec49ff8872419449489fe942f1adc120869a928f012402793bb128e48c24ffcf37208e39fa4ecc6b70d35265e50f89fd06f626f24cac6c52785261e03a8171214125ae2dc900c925302e42dc934e91f723ec4ff490987ba187a47dcf411ced096e44b88f504b615ea455cd351782065c6484745865a) (ReplayFast.packedGroup 6 0x2b0240fca63041a26823f3c10b0a564a1a1eac20b04232a941d78ac283af019453b805b14c618543f38ac10b1e2a9440f885507aa2acc27f861b21ae2a6c1088aab060a075c9cd8eb4903f1f9c560806514ee298c400881f13922a2ca07852b133e2acc30d90d71536045c555499f820e436455a940f0a36184c30883d5080a46ca3f3c99f00ca29dc4e38ab307aa216442a88011392219454587e7281d272602d90c8938f298c30a861109fe435c555821b138b07bc4d0d0d5153d267e0328a7700b6298c41188290ff2205c42d886d07aa2acc27f90d71556045c54d861b15821f9ca078987a1922a2a3f3c6130c22146c29a8ab508160fb21eac14f0c260f4c1ea933b123a100c208844b156e2ad4560860101e230fc29a856f21e901964c380651556298c10687e7153d261e07f8a630c2a18442868ab30fce2a7c0f7882310b6247486c8ab48fcf0c9c197942680cb298c8f2405b94c6016c548813d028a050c09b8a7715722aac8f28a8080b7017c03286150c22016c55c81410276051c53b8a81155605c418b831f06422a2c54f81ef10463dac531817f02fa2aec532808f23a64954559405b930e2a0409a8a7700be016c02a86150c2605fc0b8817d15762a2c53280fd011e1f2c3f391d30a1a2aca4cdc17d14c9262e0b88a8a930f016c02a80650c2a184c308898714e2262c07b810701fe2a2c53b8091027e1f345558823063e264e0f78a9e9317019c032813314c61854309861122aa4364763851b156a0fb4435882703de264a4c3c06700ca04cc53186130c22038c4c5915521b23b1c28d8ab507da21ac413898713272a7c18f83271556509c09f8a769317019c03281330c2a184c308802b025e463c07f828114ee04fc555831f06422a7c0f6882910da0fac55a841d24e22e3a4c3c6150c2207ba4c1cc1f17de067c5f54979a33e41d24bac9671f4920b681f891484cb099441691be8a6f14dc3a4940492db2c045788197162510d611482d2886710cc21a87ca92c700548c6404b80962f1c2eb8b8c8f5f0cc47fb83328f17093c0b4837686b742143a9835b20dd1b4e98f8389247d16f624786d28b77258c2dd89c70b62272c3d789c913a61e2c4e7830f0b791ebe93089d28b9b15b403045bb8b7627543d789d28b77274c2e692a70b76274a2e6c5cd0b6316c44e945cd939e25b44b185cd11ea4c822e6c9d312c6191c2e689ca92db272c4b189cf13a6146c4e68645264223d42e6c8b5227e16f62de89c48613173418449698b663bf24b1c9d11d1e274a4afc4e50cb907d60ed8fd124de07d473745f99cfa17e24abc245088a1a6a2c8c27721d605cc2c84951a542062a4a7c389272d251e1468d1c9273090417b92b504f124c62e7853d26b501260248d12925f455c214927a924f1d548a04925a256258a391c1b306e115f62be87230712410248ac787210a22a41c6894125aa09349478ec492233e2c4128e96921f1d3c8a7490b9646341c06b8b10920f053c2d645fd829e25422fcc6c5273917de1bd8c5e8bcf179c2fc85fd0bee181a26bc3dd005d06d63e381b509ad006e00d89868877006c21d490380363d92469c01b26e90aa600d82a88cd7006c33548ad80364c8a451c01b25b921d600d924c89ab006c26a482580364a3227ec01b09f91f8e00d8f028fa3006c3e847c1803639ea3dfc01b1eb91ef600d8c9a8617006c18547b98036346203ac01b00e908c600d82308f63006c7a647a180363a1a3bec01b18791d0e00d8ea88e57006c74946f58036441a178c01b05e11b5e00d86d68d8f006c59046618036234a30bc01b13dd06d600d81b48c07006c94f45f3803640422e2c01b20e116de00d94168b5b006c794403b803600ea2d2c01b2421163e00d89028b07006c497456f803615ba2bfc01b1271152e00d90b48a53006c77c44f7803641421edc01b07b5137e00d8b2889a7006c84044cd80363a2225dc01b09a512c600d84de88d7006c866438f80363d6a1b8c01b23790db600d904c86bb006c74d435b80364052169c01b1cc90b1600d8fce851b006c27b428980363f2a124c01b1e9d022600d8f6880e7006c7ac407180363c02037c01b0a9501b600d8ec2805f006c017406180360222026c01b06b5012e2ea85d3171501263e08dd88043387c2ec8e16803f328462b85d9193900765d08d2e80370a2400e8021003613344c9401b803e006c39f8289095a012c02782bb0091012e02580210d3e2fa481e895e8093012c026804907260aba027c6bd2259012e010801f124a1b1400d873f07163ba4478804b129e211447a801d051213344c984c312be1a7c9668e8312e9012e77b801d0512130c010895f0036163c4ba843127a6456200dc01b12d200862d8801d80c20124025801b0042007c3c885cf009e0e24038835d00de01cc0368603167e3fd41d183a7003a3a3c3ab804d02c625a45be8ebf197e31146628cc905d22092030c021003a3a3c4ba404f803a3a3c4a7801d009a22fa010c01d1d1e260c144801d071e3a3c4c5802108861e1403680731fae47f4246815f02da253c02787c30c2d013e82b804900c2007c1c48f2d11ee1f5c478884511e621fc39f8e8f051212b4027804d0096153c2f081ab032e4dcc64b90270a4a18a43b78723109a0dac49282330cea08dc9b886f51312241a010c01d00363a3c4b4401d8036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc30986110f46173c24d851b156a101c1f8886d0b6d07b60f98ab903aa2acc0f6828b01164f220f6c09101fa026c55b808b152203740328a81008605dc0708a77033203245588abd05560a8424d8a9f154a2ad41058407048503f60458a9100ca1f9c540409181162a440328a8103222a2a045c1d5156607cc55c842300ca2a04021805b0c2a184c0ac81ed151603f40458a650062023c3e587f7078229c407180610122432453b43c180ca067454040918c2618540328a8103da2a2c07e808b14ca00c4021808f0f9a208c55b80d903aa2acc0f98ab90846016c03f82070fb61ba420a8ac08117022c0be8a76811707cc55c8065150207b454580fd0086016c30a86130066258c045809114e209fc28d8abd03aa2acc0c084230b4a03a42f68bf31b863a7c064427f80ca2a04021805b0c2a03f4019861312c6024453881150fee21943088abd0936075a0f6c3d303e62ae40ea8ab30a122aec0328a8102e229dc07c815908462adc021805b0c2a184406c8339022a29c43fb80e322ba20840308281040e07b43f08a9f082a2bbc56041f380ca2a040f98a9104fe03e407e898b14ed09fe55b81f3152209fc1ea8a8b079e29dc02d817314ca0f040ba8aba8783036420985d307810f560328a81033e2ac41d58ac2879f0f3c208841300b6174c1ea8884882300cc018899b14ed09fe0f98a91156e0194540827f14e2067454581751576016c0b88a7706720f4e0b98a6484ff104455e41f3956e104c13f8a77157a00cc0328a81032e16dc538886d03e60f4a13fcab700ca2a040c88a8b02f22aec0bb827f14c910460328a810a3e0f4e24d8ab484ff176406e84130062115c90b85b683e7184c308851f07d907560f985f503e6184c1e98651156e109c40e8a9102b203c4030820703aa29dc20884050a062b0455a8823104a479c40b8aab04fe2a6a40ec65109fe2ada328c1f30c264cea0eac1f30c260754560841107a507560f9861307a6055430a8069081a101455b8ab506ba2a9427f8a910a0603c441191e7102e2a6c0ea825f133513fe0328a81032e08461088a7083e713fc5488651081a101455b81f315691f9e0cb8a7083e70194540819703e51ba630a861102aa088c4c9465189fe2a4442a80370b6d193e309861107d516de0328a810086016c0c8819703322a2c5388ab127f22a9406d806b042e082c5558319153d140e308840f081a10442028ab9156e2b0455a815901e232a48f38a9f218a2a6a27fc8551002019454084ff21be29da27fc859006e0f560328a8100861854309817d02e22994545808f01fa1f2a1e7c17f15750a2e2868a768423123c55e420f8b66063a0f9c48b14e1045e04987d880cb045c54f83cf029a0c6c55881f315660194103820f04162b0455282d301de03941ea8a9080cb0a2c53b803303e62acc1e7814d022e2a7c02280651572016c30a86130c2207bc414882710da084411384ff154a16dc55b84130fba032c98385028b6f1084079803c89ff0f3c10882270c2a184408b8a9f03de20841458a77006607cc559831b156201140328ab900b6495c55b84211ece00f454880e707ab066c53842118c2a184408b8a9f03de208c40b81f315660f3c0a6806515722a6c84d82530422104c20b8ab715820d741178aa50dd2097c53242118c2a184408b8a9f03de208c40b8a9b21360f3c14588291142209c53b803303e62acc0a6804500b61f7406585b71582193c1618210851707cc55983cf06420c5c531925483e70f3c18d8ab1029a045c54f8065157218543098611081e0f5453b80ff0ca2083c1058ac1154a0f4c4308859104e21940f9828b14e22f9420f8ab507da146c09843d580ca2ae420783cf06362ac408b8a9f00b6185430883d510c22154413880103de07cc105828105162a9453880e51fce261a1e7c117153e019455c86150c222aac10681ef1046216c1e784ff15650f3e5558117153e083430a861103de208c40b881d14ee09fc54d8065157220a445083cf0fcd09fe30a827e903b019455c8aab0c2a184408b8a9f041a07bc41488a1079e2b04410880d10463dac0a48651156610942878abb103a2a440b8817d15162994018881f045a08a455293ff1535207e30a8611022e2a7c10681ef104e01140328ab900c23d9c06581f1156d207602d85d5284a06c455280cb0cb708b416946518c2a184408b8a9f03de208c42d80650beb2ae427fc6130cb5045e5318327065e045c0a4873309d647ca08bc31f15560cbc1938065157229dc27f883b1166045c55983cf1582186c4918a9a879f18443ac821b082e194208bc065063e0c9c197907309fe219c53b8aab1572298c3098611079e103c1e9886110aa2074400811715362d747d088ff0a070fac55a44ff94ee2aac55c8a630c261fe440b885b022e2a6c0e1873300de13fc32d8ab289ff13ac53b8ab90a0631ec545940f012a063a1eac61307a5075e1f88ab480cb019453b8a6303ae2a441ea84ff21ae2aac40f8521060a2a6c2fa89c70fcf186c56045f590461fe48e38a8b238a2af21eac1d71522019453b86150c222acc2fa831f153e0f543f345f58bea2aaa3f3c1ef10461fe442d91c7123a2a2c55a8535238117d655987e7103e019453186150c22145c4e2814f00b6184c411882110b620e448e933b07a60d1c55a8ab708221d5c29a85f50dce) (ReplayFast.packedGroup 6 0x3824691800f07a6175c6fd848f230d0f4e59a850d1be21404704818b0062003c6418d2300862b140cc91871bda123c9fc8dfb004e103444083131b910b4e247800f230d0a6e691800f190605dc142c191199d09ce8468fe6821303746fd80db01aa033c6d48b351762130c139410580c6017c2ac40d1822a1fdc43283e8805b05d4702400f9c122b14016814b23420f5c6e48401001e17b4298940323523074015802901ee042409f90e71be6011c0688dfb080e04141428b3503023c946e141059b92083410b821b04260f0c6c68da91c1635a40828df0850b03643f040d18a62501429b87690ee5003e00780d104fe2cd2068c00f050a03446f9428589362ec4108c0d303c903460688df1005a0f5c6e4840102fa333c60e80fb1c02051c3ff40d1805a0f5c6e48401001e06040be8ccf183a03ec70080d11b5231ec400888f0196052c56282111bf644c40698c751762382c2128be4842317c423482fd2545034660e805300c6034406f821081d3123c6fd400f9c0200b40078b3502fa10046678c1d01f60f5c6e4814701d237cc02384090fc20f0c3ff8df081d3100466780fb005a03a41eb8dc9028e052c24d828502461f84103821b1d5a382a007c3d71b9238040a38401199e00b40a5800f1be614f4142922d23d203dc60e84871bf6075422a8df105360f0c3f0400f87ae37247008147081200c402382d31e461ff42008ccf005a052c8648c1d23d205fc28d800e85a71004667808f07ae3724016814b042e086c1e18da91c160fac1ae8dfa801f38147008409008e02940188dc9028e31e4446800f211e1fac8988df125de460c07883d305a608a401f440187ae3724016814b281e47140b8851b0a7a380460c8c1d1be600cc023840902e62cd413e817517623814066840101e211947ca921d001e4bbc7c984351be11196103821b00c210a470544019c0a38046fd913108ae3d821f8c3ad1b510fae6d08df08797123c898402d9a460f2c1f58e010baa38142e8802d07e2161447083950b9d0fc669183cb07d63edc667819303e50fae6918ac508010f2e0168d2307d60fc46f9849b07e237cc2328e01050a348c0168243024647a41e5446587e237cc8e28ccf1a46064c208c49b17610fc66918ac507e210060a791c5199e06548d491a11bda04248f743f1805a47a470084091a46011c016824307960fae9ea8ccf032a0c6c6f643cb983a0f2c70043c39b92084c1e143cb9a4600cc0a28f731b92348c0a281b111122b4a016cd230486146c298853d1c0237cc0a2804708120f2c60e803307ae0fac59a802d1eea22321e1c3c31ad100b67008409008e348c0a285d11f6e1754702802d091e0fc45d8844b08ca48846f880fd8fd6217407e402d9f6e123c01643f19b9230740198e010e06382c977821b211d0fae2988e010a7a37cc691824307d63edc2ea848f1c0a2ec40bd8193199d0fae70084091a46051428d84a887af2b144b343d586ba382a1e5c53f1a46090c56283d512ce0f2a1eacac5006e00c46f88b3524aa05dc6678195064a37b21e5cdc90a62380429e8df30812011c69181450a72146c56283cb111a3edc1ea91f11bd90f56691819b03e50f2e0a480ff158a08343cd8d8c850b104c0f2c4871bf500b65d88d231b92009c56280a5033637b40c991871c12333c08391a91c020f546c6883704a600fc19682851be648b429e8083029200b4042849320e6100487092470c62186434d402d805a0f2c8a081e4850b0a1410b814308121a421eacd2303360ca46f643d383660d721e8cdc910362cd401880f1004e035c10b8c671e46382c20284091be238040ac846b15de08a46c68d69007e429c2868f9284e742ec562826b84d609cc8dd43cf891e38221e1cdc904360f0630d8e0a8537011c091828b893637ca13fc0d9019a0842121c0dd019e08466fd81f3891e2ec20f6ce0503af05d46674105820a075c1d68dc8820b089456280ff0202041489d829d053630ea0ebc58f1c02051c19e840f01ee008c0158c1d05e245a41378b3503ae37ec0f6844b08b21c0c2fd8e0483db43f41eb41d7966a45a4129910883ab43cc86440fd878610141e840918d5e0f8c8b28f37087216e47f7847d1dea03b4214866f00c215d49c3407784be01da045c6db0ce502267d591ca80cb0894044405b811607cc53b80fd1572024427f8a9100b629940b9827f1515016e07e8ab903e629dc045809100ca2a0407c81ed0086016c30a86130c22437c4b187f7011a2194538848b03ad03f6045821104862ad407e8a6500ca2a040f98a7701f207b404581d51566010c30a86130c2202343e987cd104e219c14583eb09fe2b040348a9103de05640788aef153d090e0458487157903f60328a8103e629dc07c81d51566022c210805b14c611a407680fd123e02a49cf80b10d56045412187f7158221941458ab50902188207ec08b0c0203f2145c40b0c9d090e04581d51566430c12980ed03e629dc0328a810c362a6c121881b0ffa11fc1828aab02b6160a121c1f314ee185484d9129153e3aec55541f3811603f44c5808b00ca2a040ce82108123022c0328091150107b60458033006229dc532817d01fb13fc54840918a3e2af42438ab48117075455981f31572022c019828a81172b0c0328a8101162a4455e809103da2aec2c281f3157217940cc8ab101fa)) (q (ReplayFast.packedGroup 6 0xecc0f283ad074e03f40be91e90a36100c0eb85611f4a373466c8b391c42294c04781470ab204ec443835d0cb63dac95d80aa81fb0b341d683a70766063413781d703a900e60a581e5075a0e9c0b8907701fa0b3416b824902963fdc0f9814b1fee503c01c931526c500e6077817502e605c410283f70ac2042428c80390cb618f20f9c17502e20ccc3988fdc83db0e144f540fd829605c483b817502e609f47fb83b3001e055c0f283ad074e4d940f983330e620bdc92c820b1f4e07b461080fd1b2235b459c9277037e4372105cfdd051107ce1d9800f02ae079407781bb029605c483b936502ea05cc13e810702be049c1d683a703560aec0f38c7122d2100c0f682d5039e080c14f81f324ee28841c486a1041507ce9b281f313ca03f2105c45b0e7a255402783e5095a13620f9c9ab13523cb41c486f883db2bcc0918fa71842373407e8d6d24ee2ef409f8213134602fc8d341e5829603bc1d683a7206622a4846926905ea503c7fb8333043e31c497c932b0409075e1c4838b0b7507566108dcd1ada28a466c419d99d630d46f38a291af5055e1d98e908277373471087591c5504a61f0920d0c45045639687310e5213ac8b68334821348640e183e10cb2483207ecc03182d03a686989e881b31afc35d89e081a302e433540cd885608a4857406b8856088a032c0d1001e348c1218e08801f0194700800f190601ac704851f1be610440328e01001e320c035851f1be6382410880d080d703440078c8300d62ec4066819d07ae2cd2035c0d100d605cc59a80d9079e37ea035c0d100c60194700806b183a333c70480e90302123c8988eae81d3034459a80d901d1034603280fd01a244c47db81091762003c641819d03ad0346084800f00ca380464181291be6147c0358c1d0276461c07880f9026a010c3f0811501a237c209dc0651c0210246f98129890e3822084c1091c11045621081148213019470083eb01fa019424d8df3091e37ec7db913102ea038c0328e01001e320c28f806b183a04d40198ccf03022cd4084813b084a382c6848129078504ee084806b183a003c6418965022b081c1e1815700c104260078c8300d6307409a8df108aa075207ec1f300ca38040078c8300d6307407c80431c12147c6f980fd2386079207ec00f190601ac60e80f9026a0454400888f00ca380428f8df31c12146c56280690aba1d5c07e8d23021237249778217041a36a46c6849308361eac14a91668213081c0848e0b025308641f8410982ae003c641806b183a03e409a8825083e37ec24d837117622cd40ce833903d903f60d580651c02003c641851f1be60f4c7044065805a019469181090ba2003c641806b183a04d40198043230e06440cc8ccf1bda4fe4013820b1ee60194007813b1bf638248c38407051501960dd802d9c1203f46fd800f190601ac60e80f9026a0194094827f22ba05cc5d88b35067200b213fc12900ca03f46fd800f190601ac60e80f9026a00cc6919187033231646f68027093604546f987fd0f1e082e10582171b1a0c646e44129801e320c66781290322348a0fdd18b030904a6667806501fa37ec0078c8300d6307407c8135008606740cf8bb11bda462c1d383a3166a126c0138dc901b237cc10b92d280cb03f46fd800f190601ac60e80f9026a010c09481fb199e06740cf8bb11bda0e9c1d182ab004e372475c80df0fc20454290840300ca1ff20fdc12902e62cd40ba8e05001e320c0358c1d01f204d408a87fd10be03f46fd80d902b2010c19c8bb101c6126c6f9840711de1f846f8820708460182094c0fd1bf6003c8c3800f190601ac60e8d2301ba0a0407c8135008604543fe87f9033220d44078ded03620a8415580271b1a082c9b484b9059101960078c8300d6307409a8033008637247c98065004e037c10b8f23243610541e08df081fb04a407e8cce825304a428d81f3801e320c0358c1d01f204d408a87f710064fda09dc00f079e461a094c427001e320c0358c1d01f204d401980431c120b4c0ac90f501e205cc0ba8061166a04a40268207022a09fc6f987fd15be0f541e84129884e056487a80f100c207ec50c406b850a10040358dfb01fb003c641819d03e63822035c28500d6038c5d88435199e003c0ce8c8280d703f421a8ccf095a01ac142817f02fa143459a8df108ee4aec04780d9081a482c5158f6b050a05f459a803102a2003c64180430252067c3ed8ded040e0e9c1d18061004e10ac6e340fd850a05fc7008413001e320c09d8435199e12b4142815100863814898829b166a00c422b80d9240a1fac3f88f6d0fbe21ec10384bf00c215642ae851f0c9a37cc20f8e0a80d703f4035828502fe3ff207ec06b1be20a142858e051c1214b46f9817102fa333c59a808f08b209fc07e91d280d71434704829b166a146c700800f19060f2c21a8ccf033a067c5d8806b1bd910d60b8828487970a141e5840182e2333a1e5c285001e320c0ce8bb102fe0f2a035c28507d600c40078c830276010c2ac83a70746223c2478d57078601aa1f5c41301d10f5e0b98cce853705f4142c29b05090f4e24d9186850b0f4c0078c831a4605e414243d3966a38141e98e010316348c2ea80311c12003c641813700862b140cc91871bda123c9fc8dfb004e104c4408dc907ae37c4283831287af03548ef43d39c0a) (ReplayFast.packedGroup 6 0x39d44db42cf9cea26d2151ce7513710a6673a89b0845739d44dd41f79cea26f20a6c16b0e55042e77391fa8127462c0fb80e100c207f48c4809302622d1c03889471145027673a84bd18c61e9c23888a9013a41b41dd81e501ca0c5c8c591890456118c14c841b021502768f58c630f4e11c40a6818b030a179c0a491e9062e0ed407282a30192027473a818523d205240c585450a1614bc8d783f30df62f9495c87c8854739d416a82d1210e1f241f987ac829b47ac63187a708e2462c8c480e108c642ec0a68189029247a418582cf05a2421c15183f323610c2e73a83b506aa0c2c2d787c8829b39d421c85e708da11cc95e84a116d60ed4385814d24e1118e11f82cd07860c7c1da4299a0920eec85d829908c50c5e0a683170a8912f625e8dea8a8b1c4414a44bd999a065468f42cb81be21a441a84bd00d20b2a13ed26322ee09f47bb453f863647a483945378a6217f2296c6090b5a182a293c6f10df631f2283c5070a4e2c7412e8b148a4f098c1308d588a0f35946d2825f1661140e72b8f7f1c9913fe02380430a4d13e63b98f97009913c636a89d887930f2401744df82e24072255c14f095513662d393e105f20bdc395444f88b6404c5064267846a20ac227826689ab184439244d3a23e0d1a262c4df27c10d96173838906c912fe30886c1233112e672b8e4d08a638da255c74923e512a65938b2b1ba10dc61b88d0c86ef1914323837687f3472422d4377944a16c2077c3771c1e1a4c07743b7a11a42144548ee120661a641278165076e00bc1fc84aa894f0e24249c163200912061c9904888fb2564017447586961002237c73b08c111ae29a833688d309bc8b5446583764d42230c73505ce1a02086c73105ee043426941578172062c0c6800f023a055a22fc06f0a52048408e845e83eb09040fa445f805e01bc1ee851122ca17320fac2f703e90de61bc8d5288ab0a2462c4429885203c40304449979617645e944459a0a344221ac2e70e6a2352212cf0909ca4ecc33f87e4883f1afc9cc429b88620a6a182c19b060910463318230859f462c14c82cf0821106e1d7860a85fb0554124426b84de08948b582fd0dfa11a430f422b812608ac20d82a304d64a62151c46f08be02e415182e28837131417e4411a49642ea207d3531a82034c5c8440782b61dbc373400b8016433a200c39303c90fde38f87210ced0fc6476894e87d722447e343d7a0ca23ea1eaccd719a21b7c661430597522d541828b9487a71edc0dd935c87a31a8c735434f921200ba1a6d12f069a0d3c03043cf8ade1c3a15ac4f10c5502a60198035056a43a4603861b1e6e00cc01a82b5180e43a430d861d20ca00c457b87a5079e1c3c0548708879f00cc01a82b5180e00c457b90e912f645e430d8c2a856b0f3c0c182b4879f00c401b8b410a1e0ad63c6897e855b065c5cb4009881e002204fc24b013e0ab415a43cb85ee4c321e1c2af23120ac213ac23f04f61a2413a43c182f201d21dcc217041a35fa1dbc09b25da4e9c01743b3994e353c4be819927f238921d3c6a9084610ac23a43719a42346a19cca551f7a28da19ac15500e610ac16f85ad05c242fc5d982f3066a0554039842b05be16b417090bf05aa1ed437d84a32202173a19ac15500e610ac16f85ad05c242fc3e38bb285e715942b080728043008469542d3804600a43aa854481771f24032404b809602ea164c71d11e221141cc88990af90a867a38090853f173c72b429ba766225c44d8f4325990a568f4908903090a2e36588e6850b2d6c626427f89f20f3213ec0ed0b05090e07c8e4684230e0c0f2420b87424d0a0abc0b902ad04ee179813a822b127c08a4129810e04a2084c21d021108161ca890e83e713ac2a341ed85f200a4083822083cb0edc00783b883ab4f3c99b41cf89de23020cec4d50891055e2dc87b0827716e43be411581ca3d42085d395128903f62b9857500c103be34c84a681570d543e187491205023e3339168801f0ecc82d83ad001e0e9c90380ef0366018408a808f074e0eb41d9800f240e06cc077806106620df40778c3b053a467406486d107ea111404e927d189d023e0b881751fb90176819908d1a2900e61f087bd261d003e832805d011e00e407781bb02960ecc007815703ca0eb41d382bb26ca02ac7d3838905a20b541448a2101fa00a407f810b24b20674097813b0b9e191475690191cc211846e7845a8277042c9b2812f21da173c22d90190e7a118402784b313da4ce44d740fd82963b1c8aa8d51039e03bc08a85610252196c50140ab8296373471480ab01fe47a4a01922d0a36388407e817f06ba2bfa07ece2b14fa086c2ad40ab99b2373461081d501f60c0c8909169041a364202ed0650296092416b82cd011e00e41d9800f02ae07941d683a700ba02ac0eb8595029609241d9800f075a0e9c6e680fd060630848f48561022a2bfc2108a0281fb16540f283a707662b340a583ad01fa38a48f4853112ea2bfc47d835d027502ae2ca8a27140207b466c8dcd06060c040b18c211ada293407f81090e563b1c17b833280bb094c02e80ab03da289a047c03903760ecc007815703ca0eb41d39065128a094c166808f14aa02ae0eb805d9b9a389466c817f0302308459c8d7506064bec3fe87ed00b9023e0dd8157007229540a58249059a094c2ca81bb01de))) (q (q (ReplayFast.packedGroup 6 0x20d4064802708ea13ec07e82b721ea2fcc85f840306960d6470d8e2b15b6308470880df04322594646831f0c824654751435982b200b45f982b7217e0d6487a84230192003c387854f06ea200c1e784ed0b4e164440c8901233e042446c43cf8b9e3bba1acc00f06b2009a1bac00f004e168c1acc37524d24bfc2c6817302ea173c1e740fd86b203f227dc3a30762416223ac3b120d6056400783b1004e20d406487a90746153c0168355056e43d45f990bf0806108c23a908d22de200c7148e1b1c56308447080df0432110c2d384fb12ca3232401c7f10fa6009c38781ab10060e246158e311dde282c4708e8b0886169c27d86df096632145c48e429007200c3e940fd836e03f241bc1d70fa520d60db8561046113362668e729037206c15147a9845e06dc389445f951211642298afc83732c3424781b883bf0b3411f86b1267a09ec0ed81df0b6602d4058845e896312c4307401b8b4e006c8cf479f83764fc22dac1b3036e018221dc5b90875055e2da81568f1301cc99645eda75217ac2f485ed1a8907fe0ff9273224a080c17c824b173d16262c4847c8ddf0d2c44e46af8b4e504a354c4cb26fd1a265eb85d9179d0a5e57d82968d0f0834790463f84021cc231bc985122e0e1c49f461f81ca0a7410f80172339185e35e913f096619147f583908a7f14fc19b435786ae23422c6d0851152093c12681650c2d10be36d837284cf179c3d54265841a4c9211ac1bb0f5508061bd87288217042c327863d046a0af41c582010e56265447a882f1fa602f4350873f1c5e23ac0f38645009e12b435f91c90ca239a4217906511f61b4c39490850d1a1a4c8e6861e84031afc10087290da60f5a100c38b046a1afc15e86a1210a22a43498699049e09340b2802f20f223d441788b51fa61b9405e84ad210507462e183b68217193c3a783950f061b6c08581d1069648d483b8ed102921e220e8c8fb06f61632085c39520a6099c83288fb14a61b6c08591bf118e2114461858c82171d3c36781d1046a1afc15e86450c7e080473f92a90e5a413c37485a706da042a0e8c25303a245a4821826484cf099c36d858d86e61ca2133c6bf057a1dfc2c688fb0ca218441c2913d109222d413391bf27021cb22c6c74f072a453c90c91da87371d3c7ed8373a11a0e6c17a901b0f060dcc4548ee127ae05942c683af22c248bc3cf458d8c6e22a40b2839b0b1a0d4c3c4458d915205941cd858c8c6f1d3c17a839b20660d6c110458d876a052c3c445299a9e287471244bba5664cda23dc1c506d90f6e0d981b700721ef488c806083c302d450341dda2de446429483e10242018208dc6af20ee4b548ed811b03ba078425d847b07b5140696b92c687ab16cc0c3412f8056008c0978f44879f395c5a78e4d08ae098420d437da4061eaa0a8c38306f903260db81bb019104a66d68cd51b9637dc59b40c9879e05fc0b880c902521ecc3d4850112f104a606483cf025207942b9804c82530324286876b255e03243b587c3076247a40be817102fe003c1e7850d1e3e14044bc858d167a04a419c855b161e0f541c48e0f097904a66f08e551c92380c6728b4b1b761b7c6fb40c9879e14340a885770dce049420e91e1001e45bc31181290c3e45a40128c5b0d0e03221e7c39502e205fc0be91e907460eac007850d02a2370c9a686370aee4f041e780ba8c6f47a428687570ae601841038637079f0f3c0134637966633347018dc51b4e37bc63f80d708b2481409c93670fd50f3e2e780511bce33ac6558e371cae2d3c10b813901ae098422c894b14d61fac201883d0c6e15da10ac2151af504ee1e79214807f09dc95d803f083502ce344869704f101a603483031a061554569409f8d9a1a9404f403b8b721aa40928e6700761cbc09d80b30dde31f40c6482b8f8e4fc21fec3fd188120a694391f300561a5450d43c18a1a0f022d6c1550b5920960208fd88e2710ac0ad806087ab2d9c5af86df07aa1c4c5bf819f22191c4e0d181a1188d0f565af8b670dbe1c4c1ea4591801e1642227ce75089d02ee73a80ba81b339d406c48239cea265a40fce752721207673a92c4903739d477248039cea2882400ce7513c91fde73a8b6a8fe339d44a247e79cea4ce23f2ce7519610ce673a83388fc339d492f47d39cea4d923e6ce7528191f2e73a92448f9339d47d747b19cea3eb23d6ce7512591eae73a87c88f4739d4490479b9cea25ca3c7ce7512dd1e3673a898c8efb39d44ce47739cea27723b7ce7513851da673a89da8e6339d44df472d9cea28d2395ce7514811ca673a8a228e4b39d452847219cea291238ece7514191c2673a89f08e0739d44a646f99cea2522374ce7514951b4673a8a108d2339d451c467f9cea291a33bce7513f919ce73a89f88cdf39d4527466b9cea295232dce751429196673a8a3a8ca339d452c464f9cea279a31ece7514c118c673a8a2e8c5739d44ef461d9cea27aa30ace751479184e73a8a428c1339d451346019cea296a2fdce75147d17d673a89e28be339d451b45d39cea297a2e6ce75138116de73a8a1e8b6339d452645af9cea29222d2ce751321163e73a8a008b0739d44fa457d9cea27da2b7ce751359157673a89fa8ab739d451945599cea275a2a3ce75145914be73a89f2897b39d450244639cea28c220dce7513650c5e73a89a68617) (ReplayFast.packedGroup 6 0xd7c6c5403f808e01140018d95093a001465f807b1fae00fc6c78053070a058c48940538b760e2c72f8952807f011400180471b2a001465f8aa100a20c9418d8d8500a6015c0228c09007e4bea029c54123d1000e028832900f600147eb8051063e0cbc817800323d2014c188807104060154047407180a247a40498977126601c44a9409380860114023809308b624dc49d86c109ca1d02049c38919aa4f9c0b1892a811f014400191e9063e014c188832f205e01ec002808f025204d48a4819519ed023e03d8051000647a418f805306220cbc81780051fae080c0ac8129071225dc499807182c64522029c051000647a4029907722d1014e03880c7018a0144002800300a608748f4832f205e0c7c1da814b22aa018401582f1011e079411a80778f7a132c94a407180a2001400191e92316061402ac0e3231e4552029d1e901ca0a748c7918b22aa0612001c00500a2005c038849d092a14ec03b8a8d124e000c88792188007001403b8051063e332430f8cc500e214d4670832f025e04b40498b03091633741f9805300aa32ec12f800301c6088c67487590dbe3dc2001c0050c3e01dc6628051063e0cbc097812d01262c0c65d825f19aa01c4245902f064e01ec001805701d20a04418407780a201c429a848b093a0c7c197812f025a024c30f8017205e01ec03b88a3018e48649808159033e0d7c02980551b8a23f46ff8da726920634703419f80a601546d68dcb1c3e2cdc6b58e27161e097c0c6c7591ee101de02880710a6a122c18f832f025e04b4049861f205e0c9c03d80552246070c1e580e91b5a00846958d6b00ee2cda074c0510a6a181c31b82870a8101c6002804719b638340389123031901c60238051063e0cbc0978dd31c1a001466d8017205e01ec038819f051a14ac0638e3b26023b6471f875901d1067e0238051063e374c5678017065e0c9c2a18927284e309c5148d7324321b64887418d832a34e20acc045008e116c4aa895280f722a4002cfd700a24e2c1c6800500a23f5c9c5807b093a054604d81072066228c844807d04e501ee0288fd7020e4e2c03d903300e101ee0288fd7000a4e2c77084a0800b01447eb809b27161e1c0028057008a011c2458491090a4bb46ca82a700f60aac18f8ec9184e374c8878f271ae504d60eb89328253001402b8c1f1b964f9c89040fda72e424452e40ef9e26471415a40c99a2e35244d28d548167003c1bc40878fca206c19c838b0a0d01ae37485970e5900b603581bb066e43d40db8087005a032406f81e50ece1f0c8dc85b901664bdc83a8dc323a205ac36b40b38376056419b90f501be00b40f281b700c2081c3ab80c9001e02cc25580ef1836371463f8be709a6437a077c1bb01920cdc87a8159036e018403587c32372112c1038757005a003c06f80ef182630345f580fd068e20ec7b580ad15ea05cc4c140ef83760cdc87a8159036e018403587c32372112c1038757005a003c06f8d031b9631bc6cf90df0ffa1fb40568b2d02e6067c66440ad81ae02b2059caa714f22afc8bd8aac80d706dc0ac833700c2081c0dd90f50eae021c01680c9001e037c09a806b02ea06042d381e520ea1d9c3b582b1016603bc2d181f906b24efa059c1291bd501ae0c681bb01920cdc87a8159036e01840e5800f026a081c3ab80df02a201ac10e8311056206842558787050e2afc05987f0834306ec064833721ea05640db8061040e1d5c016800f01be06840b988fd04ee07da0d0c1a113064bc46818d668343372c5d481a119910ac69a48cb31a0630ca0a8c18d0376032419b90f5039600b406f82b103ca1d9c3b5815106f64c2c480437b8e6613bc1bd415182a22b22158c0df09561cbc85e418d81920ac48ae918b03190ac60168337036e056403081bb21ea03240e5800f03f2286436c84a10d323bec158437ba1c2128a0e5c1bb02b20cdc0438dc3005a43d483a816b0192059c06f800f036e01840f2876b0ece232c0e5866086eb17e42ac435989561a3c97b8828866f021c01681bb01be15cc19b87ab03c90cde20e84270856021c0dd800f16f60cdc8fe85cf27190cde211802d0192037c19b4087810e00b40dd80df21ea1ecc0f2433782ea503c59d408781be00b406484230856021c311916f20ee1d3c6a8402d872a00b201fcc090606362a016c3370eae00fc1d581bb001e009c016837503020d640648dc322f630d21acc375030200fc1d581bb01be0d621bac1bb0756003c01f80c901be06342d38374866f00fc1d580c90376003c06f83370302169c1ca83758b9e2e6219bc395066e06ec87a841d08460564a02803f075603240078dc3004e085c61a8e4d097238dc2d58e40866f06ec01f83ab01be0e5419b83599b86379a19bc1bb0b4e060400783ab007e0564a0286e7066e037c2e780271bca0d6219bc097079e169c19b4359805a009c59787e919950cde04b9413079d00fe06481bb01be05d4a07803f06b243d4211890110320cda1acc3ab01be00fc0db940f02b21d243018336807f0e4c01f41098e3a0b3c1bd8582807f06dc0ac806b07560cac27c80c903760eac0ba815920ee05cc00790f5280a108c8ea8109007d04ee6cf8c0d18d2369c1dc8242826b1f0c09d40fd827204d460940f19c522f7c0d18caa81bf06ec06f80f1084e08c206fc3a302b21ea41d8800f0e1e)) (q (ReplayFast.packedGroup 6 0x18c0218393000e003c1d4808f228a0194121807b218e024c790819712da2bac0188335234e2f5c02b841718ca43fa049c2e10726000411283a9072a0e8400782ff24b2491c8b49003071a44bc95f8caf15d62ddc9b1833502f2183c3798eb280f70b841d493f903222a3c14540638726001c00783a9011e451400082251532018c033c0e505c61a941454063801e0ea458980311532000404783a1218e018c033821b041a355467e81c322d20cac67c863320e6040c27e4067801e0ea45898031218e018c6a28b93011a010c000808f00ca090c60080671aaa01ec209840d1a92143469b407b80621f6c7b5920b0c3634da033c00f075235145898b93218e00c404783a10c8a10547dc8ed50fd63f7c910850b2071018e0218001044a023c1d480650742003c0798c6505c6355410d824318020cd46a48fdf082e3b5201ac415081a43fc008c61b1925001e1c98117000201ec003808f07520194008817b012a05dc01a8c6521864c3a01ac00f1d9a451c90c83b315d6408c9b985d706061a1a008c00f195d0026632826a800f003c1d48c570726045c90f800100f6023c1d48065001e300407c8e47043608346aa8cfd0caa4862000c08f07520194007800719f60c0400086431801000600780070752023c004806300ce00045898a9902ee045c6578325065a47a4a138d531a92495429e8e2c800333ec10980650602000443b40098012023c00783a9000e33ec1098065060200d400883a1072603741318b13022e048c5c980930192469c05f876e81932a6402f813f228a03243a28c00812703ac0078a99045a31948b58d450dee1bb406991ff234e487404981331a920e9c03040dd80ca33ec180856e812705ec0c18cb924723002004c3a12265001e047800904260ea40328301028600441ca800f07260e348ed83430fa620ec3fc80930196018c06e80d5019e001c95f80e9195e25b45b8817708fe2baa074d3f9091e475a003c14304260c041a1883910420e0c15d8329000e096409481bf19a607bc7e98edb1e59024e047814304260ea40328301068620ec40b8393001e3c840008093065203a409a8145233633020a2c0eb071a041c04a817b187205bc21e8145238a4704295858a828b17441ca800f1d0a01d209ad19b163503a619280e527f2045c8c78185169e29a4052c149245d024e04783a901264fe408b80e88127003c657896d02ee14845754001902e3dac18082630002029a004c3a9014a0ea4032800f01262a740478329064a0cb45d18009172e4fe408b80e381c60612004ca9d0286064c6bd8cbd238a35dc3ce8c0702ee05e458c8d7924aa00246b8412f840223ea071c1490a89024e0678093022e2e5a052cc5d032e06445cb93f91979024e67d80d5163100460088117011e0ea403282cd01c6029400893f90286094c0079311091e024c84581fa81d32c040c88b048023029404780e305b20b5c1d48065001e00440748123028600d4180821306862104090806108061f7490f90288023029404780e304a60ea4032800f00210296194808f01c6050c12983a900ca2e8c09780a50f3a301a097c08f07522e8c07182d905ae094c032814900c2100c0038a9d23d20c943884007828600d418083431076205c0e990a7000e469c06780d502532e6c08b8b1a81c7094c04783a900ca0e840078a9919f60c041098129064a0ca41968cfd01c6509c8538d49102e051c43b4129811e0ea40078c57027233ec10980650602094c1a1883b102e0762008c14301d20c0410983431076205c0e9801122422baa074c2ad18b90296180834310761fe440b80a481c733ec67e8c010f0249b4853409391ca024c180821306863c8441d8b452802338a052c1d3214e00448c88c0a812731740c88cbc811f0e841d4808f165e003c68b80e31bce045c5d68193199647141d483a11bbe003c68b809301c6023c597806527f202540838bad02f6033c6f185d50362203c437838d02de05dc2bc8c150b322b4c22583071b02358a047c3a10752003c68b8031014a035404780e31bce03a400783a907420e5468b80e301260ca40948d8881d347140748184825301142e88d171bb6377c2ea8de31bce123c2438bad1baa064c2048ccb0b0a173c28d812d06ba37a4336862907dd03a61928aaf029203fc9178de6811f0e841d4800f011e038e6398d17106606449fc8cca811f0ea41d08065001e345c06a80930362203c7b5808f04c6358c12980a5071a038c1d083a9155e0524192800f014a1512071d0730fe249640c2818f0b424d8a049caaf028a477475387451bbd023e8c180a7199602349fc8bac80f70894234407182821ffa02bc6891725015636d87aa80a7050c0a38d46807f00fc04e809b208a48ec07390331ce633cc416868d02ca00bc1e3927e807f00fc04e40478d86452a01fcfe700fa02048c58c5925da4d6401f804700aa32246d68b371a56385c09b8261076a0eec1aa805323d6040402b818f0bce099c2bb86db004206c4165881280af0be40148755002e088202ac04723d63164976918b076a0eec1a58355106e2d645b984a100a600ac080818f04ce31dc96d920f03da14cc16940539fae4e22023cc7f1bd6066468f403fa31602747f3938b00fa0a5422185a71e55001636d826680070114002807b000632fc01f80470726363a023c703008a) (ReplayFast.packedGroup 6 0x89404783a900ca0e840078123001200440058907064a1d141868013020e471486c84a28027001c0008225120e007c92c8013005246a4251401f8002003c13781848017023c00783a90016001c1948065024600240088d53000e0c94047800f06520ea467e820d00ca009465c8033003e3002019c30325f50096003832d064a003c1ca80250066161401a4033820e01d4096922e804b001c196838d011e003c0008329075233f4106822500ca16cc30780f30f3a30048f481490a7216fc030835d22824d8c210920c8017003c1d48065011e001c1948123001200441ca8143019e00940898033001608346608d9b020e0e34192832d00964a142d980348097161c8f840358b9e14e43994033811e001c19483a91b3208343ce8064804b0024047800f0752019400383290246004401a8033185e00947294035801e0ea4032808f000e0ca40918009002208346608c0b1b36041c0a48325245d00ce0048193019e023c00783a900ca001c1948123002200cc5f88c35071a001c083808f028600041d483a120e600d40d885d51bba30c42c2936302de496412280a3091a49f201ac811102620f48cb924f184a186c61b40338012064c0478143001e0ea4032800700020ca40918011044a0e840a4803319d605dc0bc8b4f1cae37d42968e390ef20d747264033800e0096192801f81fe0292008c7870f0a2a645518143019e064c1068a8f15ce041c0b791c5012a2b74534800b006229ec8f481790a7a2b8c56885d52829002e1818069230100261c9800f075200045c98a750016007c047800706522e6c10681430246089403280090e8a241c0098b57179e2f140198303268100260078b9314ea007c1068143024608945eb879d16ae05240048af1006200940798c6505c601840088be10db6100c5e2862900f500965eb8b9302462f3c02b84131ee500260078b9314ea007c091822501d600240c180610096183c20180a91ee5007e86380091d99004e29a90d9225600a492c400b811e0ea40078b930286048c0038001044a019412982d904de431c5788329173608340058bc520aa2f5c0088b57060601a486d4011a3d214f45ef400b811e0ea4000800706522e6c106826f15e2003c86382531726050c032800b16ae0c0c09190db081610142a48be080170ea4000826f15e200c400790c704a6023c5c9814314ea048c003874502920ca45eb8b9b081208340128f7317c20d7402b40078002089404783a900ca003c8a2800704a60b3416c826f04e209a40088043257e004c0cb801f022a002c8638caf12da43fc018821b006a070c90c83230656090c575810100b22f142058ed50eb2509c5eb40599d82028c1e44035843600c4021914526e6090c5758025178a00d45eb84171f9100d60aa90be804b00c40a991a30fd64fd200fca7527f24c22005c0110026065c1d4800f000e0b6416692bf000209a4138826f04a6023c8a28065022a431c657896d003e4dcc106824315d6009401a8bd7178a083401880430812147c17787df0015007e0e1832b0c660e3495640138752003c00382d9059a4afc008800104e209bc129808f228a08940328a991626045401890c71726023405387eb10ae1fec4038a091802007c6aa80251a9201640958013006a34ec2048c7907da0834313921919f9016654c8fed006b12647f2402588560bf200fc04304363ee48da8d450b5a3522008c3a9001e315c000800704de2c0406a8031150e09c416c82cd04a6023c8a28065257e04540918b71011a029c3f58f6b107a203c0d8801103863184106801e80230ea4032808f001e00040038271150e0b6416692bf022a32bc1378b0104a6315c06a8b71011a029c3f587fb006a0094008802f08824cc201ac0f7020246445f64011801e0ea4047914518ae0004003826f160203541298271150e0b6416692bf022a2dc404680a71ed6203c0d887eb107a048c018801100c9009600783a9011e451462b8001000e09bc58080d504a609c454382d9059a4afc08a8b71011a029c7b5880f03621fac41e8caf024600c4032802518fa0046008801f8fbe100c1248343068e0c0c2aa8bed02aa3282008c21b041a32b43198c60800f000411283a90726018c5438067011e0ea4031805918c20834022800f18ae001c58080d500622a1c1c9914500022dc49bd8caf00221f6c7b98f6b0ba248842258035003d01ee3ac8652803f315c811801f0bba175c6498509194d00d688186fd0de6120c63e915b06de4eb2008c063072600041d483a1001e004464e8c65195a00d420b8ca0806b004464e82250b5a00d48399246802310542068011195900d6079937b150e08941718035193a120c8ad405980020ea41d08393243219f48b482ff071a003c83b832b00c6315c0038b0101aa00c4047914500b2086c1a18f21107e17446338c9700f6048c9bd89a51fe2328203dc0e509364afa02cccad00f6195402c40638002018c832916880f7070c87f937b195e445c30c8633054a4ab2031c08f00c608341d4800f26e60ea40478063041a0e4c10d8d9d0002089400780e505c6442c049406380c6010c1c98007001e0ea4047914500020894032807b22c2401c1719087019603cc121819712da32bc8118aeb006202fc0d885d70dd502fe8a2881110263ee490d854921fd01ee352807a81272a8c145937280f7)))) (q (q (q (ReplayFast.packedGroup 6 0x58c34182e70079015e014804b871a074201ec8f90ced00ee1c5908d0be900d601485c308ca157c014403387260b3401e8274806300a42e3902b0ba600a47408e85002e057c52b80310bea00cc2db83890f2a23c4422863b0cee0d9441182cd02f609d2019d2e9005100c681585d30052005c52b873d1d02057c83e88f1108a00c40b685b6806340ac2e9838b00524a7431d8676805300cc2fa80350ba61b142fd873f07163ba4478884500760e342db802902be4a748328676805300cc2fa85fb006a174c39f803103ce00ec1c685b711ae030405e93a306520c64014872503761b141c58ee911e2211477b88f310fe1e342d28b611fea085c2e085af09ca418c253816318a63d4c17482eb234900ee0148725037617ec01a85d3006617d41c5873f0062079c02588a90b6e235c01d80bd02c61e9c2e085ae809700cc2fa80350ba61b142fd873f07163ba44788ef711ea20bc01487250062079c0af803b0b6e48ec84292ff122a05940b481f722d208cc349824d0b5e23ac149802f1d7a456415d80bd0b2a10c4283855b27be130c5fd403b8d8a3ba4478884527464a7415d86ef0ced00a62fd80350ba61cfc01985f5007616bc97f85b72756425c11c88f1108a419433b8fbf02be00a201dc5d1006617d401a85d30d8a17ec01881e70076153c40f874906aa1ddc3228f3b11ea23c44588ef71e323f1c52b8f470ab500ee2fd80350ba600cc2fa86c50e7e419433b803b14ba1eec39a88f311e2218c77b875b1f8e191479b855a8077419433b8579006a174c2fd803b094e16da01dc0350ba6174401985f5071a22a45b485cf23824c0a01ac0330bea17ec1ca839d14ba1cec81585af06e616dc23089250ced00c601a85d3072a414c2fd839d103e297410286770e9e00cc2fa80310e6a17ec39d90530e4a1d3c01d82f508c216da01dc4e50e760cec1998127067a14944418638806b41942fd80330bea19dc01a85b727561cfc17393e502be124c76b85ae806b00ec313838d247622fc4549085006a1a34126928101060d4483f403b94ae1d4c01d82ed069614fc8a7403b94ae1d4c01a85b7006617d41c585fb0e7e1e4433b82e709264f942d7815f09da164c3574035871a0bd446c88a8806717ec1c990650cee00cc2e9873f007616dc1c480350096295c97e81f720164c7a025c3890cee1e544788845263e07dc11f82cd00930f0c13a40358066174c01d85b7071200d43c290650cee080c52b879511e2211436c8443263e4a240fb403d82e61fda01dcf2f006b17ec01985d320ca19dc2d784a7211a16da019d0650cee0e4c2fd874f1d3e414c52e881f0e4a1cec39a83730b6e1dfc17392df0b5e109446d875f0eb60cf432283cb21da295c26a855b207a4022018d2e70b5d00a62e886ae804b1b443b9881d18be15f2010c7370e7e1caa00fc01f00420bcc01a8030803f003c01082f3006200ec0148001004a007c16d82d500660ebc45480650fe20ad464388370b7900ee26e882a806700040f287c70e021bc4007846722be00c40148021004a0bcc16d82d505c200cc01d818b23161e9c29e842d1d9e47f4498403b8a1e424a019c4eb030a06248c585b90b4e4a648ff80990a2a1c9c49884190a8500c6014801f05be0b84000800f00e600c401e814903ca1c040c281890b721e94913403180e60b7c170803100da00a400082d5001e2ffc0c240318042003c9c940298042241436582d505be0b84000800f0062171c01981070a7a00ec01e915f08ce13f491e802880771b2c2658c5b247a246c84287a0806700841798905006600d61f983448067008400780730242082c6af40318042241435481f300e500a681987a0804b1ed436440218002007c01092f311a60b6c16a82e1001e0094014803118b20cd401985cf0b4e05ac3658fb51d62067412881c9250500ce5d788370c6900c6007802100024bcc46986af0b9e0272014c14f238247a49a58034804b0b7c000802500ba47044544021a5e600c42d385b3003e0b6c000803300e6048401d903324b202ac17080010b9e00845298029008b08c40f2402985aa0004007803f075e1c14380840f0052387c71387591b9500a60148bfd03362d52014c02919ee33c42908d1280530c14569402185aa0004007803f008a0ebc3828701009234f456a8021060614840148cf0808b0b54000800f007e0b7c17081e5007a082a01dc03300e6048401885a70b66007c16f82e10002003c2e7803b22be1c1401e80b280770b54000800f007e0b6c1a981e508ce0574378803b008a20dc69e40458fe21e9c55f87a0807700843f88dea806b04c493a829480670214170803880630b6c16f82e10002003c018812125e601d43e384b080633ed428c90fb07be48ac0da80748053066c224402585be0b841d7871310ea1c1c842401f85b60b84007801f075e1bec38086f122720494733803b06221cbc0e3834f23fe149c0c2401f80020d2c0f2401385f60dac11b831680232e9c63681971a21002e097873080132ebc9328303023d001e2b385c326a1000600480070fb2045c9fc80010652089404783a900ca003c192800b00222a645518a8f15ce29a456e8143008a0834019848f0062035453d8ad723d2176420992368023003c003800927f2045c19280e28017008c0728907029e41548d48d870a89002600080070652) (ReplayFast.packedGroup 6 0x4394039404b905a48ec02588a902e642348ae82f50762003c00e838307364bfc0d9816502ea03bc0c180550f5e45a410283b7010e45540a4418381de06cc454838316d20edc84440ef87064bfc00e839b099a173a025c01d211a0e0c1cd804b042240cc45490850d32093c97f81b702ca173c118802f07e60a3468e891a809742341c182110f164c1407882f511520c84162940e803b06ec00e80ef211a0e0c04e81830c0e4bb40a1923b009603ca0c1c183070603bc0a1908d007d060e1c180ef1aba027200ec383003905761c1803e81df012c07740738eaa01cc11040ef86b606ec1c1908d01de02ac3e2923b115203cc0c18351210a1a34819882d02b9060e1c19033211a37f41da40f3a7aa42240c183b481df0e0c00e923b037642341c188a92666316401880ef01e6090a077c0ef27e1093636f8026824b0d4c12640e3824a125c071427d94a61c8432c862b08de19ca085c06902ea1d0a036c0df03c9006621787290dd2058c13e810b0d6e09fc3678783003210e4036905d0612255c50b82330c9e1cac1c2828711f602e47df884b113245fc2ca934e850f01bc8a1410b84fe1d2c085824b1d3909fe048827d8e5a1a7c374842f0e52058c13e86510d9e00645298771112e226c7a1839704964b44327427d8e5a1ba4217872904ee3dbc52942778d7618440b1869f086212cc3b8889710e222d48cc934708ba4d5c3708239047a1924418421b875a086a139c7670e65050e0a1863483472eac36f8b9c83430f748b7405380a62d0c689414394da4f8a09fc3a507460e4c25d41398e6a1c22029c1430272014c09f8a9718aa1d145fe41499c462f640d18ca2814f052405381a11c9d09c65768271032e2efc22c8bc884e3117c64c410b82161cc2137c5cd057a1872135c01f046a0ed2125c395240647ac36a874f0f0639849dc820309360fec1d7839f0b520ccc15c824b251509a6322815284c71b641f283f30c5e079c2a5407781c60314064801f076a098c0d9807684cf19a4358866704c70b341da872320c1072611f81c8803713b400d425f8e92079c4668e5d0c8a0c7c70a8e4484b31f8c037811d09ae1442128c0ab01f1012611f80488133491c8b481f6803b026400e40338db600ca07ec6db01f901de03b801c803f007c00e424d8f12007204fc09f0039090e36d93cc846b0f6c00e41e183c20072116cf830039089613e801c8447104400e421b9222007205dc6db0175084e92e801c807300e400e420d925e0072041c6db0105081e4b5801c840b3e7c00e42018c0a00720fdc60d003907e6154801c83ef3c5400e41f58e1a00720f9cb77003907be36d903483db0fd400e41d9a70600720e7c1cf0039074e3de801c83a31b6c53341cb9eaa00720e4cf170039071e503801c837f1ee400e41b58db61fda0d0d3270039067e971801c833b1b6c61f419b8db63c7a0cac6db2545064636d9290831b1b6c93541838db645820b6c6db222105a645e801c82bb1b6c94041599f0200720a9d2270039052e987801c82934db400e41479fde00720a2d2e5003904f696d801c826f13dc00e4135a67e0072097d2f3003904a6965801c824b499c00e4123a4f6007208bcc770039044e36d91b8821b1b6c8bc41038db643c207fc2dd003903e67c7801c81ef3d8c00e40eb9f320072074cf7d0039038e7ab801c81bb195400e40db8cca007206ac6630039034e3e1801c81a31bfc00e40cf8d9a0072065c6cb00390326355801c81831a9400e40bf8db61382059c4d1003902b6265801c81571f1c00e40a98e160072053c70f003902962d985d10c1e3aac2b8855f004e036c0538c2b027a029409e80a2814f009c755850d23d2321409b8fe902ee01945a892bb015a3b2ca1240a5990a422418a8cec8147036ca104099803e0262050c7350edd02663e39332812705c41e0408f8e320fda046c2ed069902161c482c881071ac40fa407b8d3e107a039c4f507f901b63c184f080d304343a14039810a00e2033c22f0e25018e223827e80b3000c4cc405788621b143cc88f11dee15ec38f871b07a1013611482b2807b1a7c45c403b8efe1d9201ac1bb0f3e133c264804d00630efc00081e480534cdc18d8de6803b007401483950ba500a601485f507260072014c0310b5e00ec2db816320ca19dc17385f8803b00ec2db8029003a0e2402c401d80ae00f401a802900c6007490187ab01de1ad200ec063007a00ec2db80350e4a00c42d780292406174c3d582c91c521654247801c80c7015c01a80df007a00a41be81e480af00f401a802906fa00a402b8059a406174a02bc0310b5e00ec2db80350e4a2574164855b0b2a4ff457f81b703ca1304118403d873a174c01d85b7006a1c9401885af0052058c83d889307123d7c164855b0b2a13ac2b185cb1a7e3ff4411811d02420f7c068403b80524ed42e980350e4a00c42d7803b07322264014838d210a22a481980a102be05943b8802f126a156a01ac029006a1edc2e987c514ba015c3aa85b70e6e179c01885af037600f41c18393074a03f42fa88f102c64f944268ef705ca0b9c2c086770862476c2ad85c3002e4864787846b131d00f601480350f6e174c02b85b7006216bc2e1838902c6224c564803d09c6213449385f503be208a01ec0350f6e174c02b85b70052170c1c4801714ae1e5447880310b5e)) (q (ReplayFast.packedGroup 6 0x1d44647831f06520792077c0330032182405493db0b6209dc30086571e7d021e01980a90966174400c86090a9e03bc0d580870b620ce42f188a51dee3d7a043c08701df03bc2b180a90ba2006407780bb00aa00cc30480f120ca163c3e982e70902187411c81250336458c1c1831b027e0d5c2e385b0824b056c2e88055006612cc56b84eb0ac2092418983ba81e302a42e8801900aa00c2077c0a90ba200640778055056e02ec83287d30062101c118842322dd03be00c80a9006612cc2a7861301de1e142e886090e9203c43b6876b20ca15d42c788cb0d5e0be417b91f302be05ac1b6865f0c021aec08a83830726187494e8849116a4d5c0d0826e822b1d2446582f7236e0cc43e8917281df174401985b106720faa054c0190cd602a474185b10d7e187435d86010cf61824783861302c64ecc1c981148153006433580a90eaa0064019869f0b6641942af84eb0b1e170c00b93a50c020f943ba863d0e6a191c65b8739115e22c446488e303764b1a054c0190c261824019869f01de0e4c05440ef8032182401980ef1d0600643098609006616c421881632766045600c80330d3e419444d8f430c12163c08a85cd0fa6408208ac1bb112a218c44b88b525fa1dd431e86010e6a3c12085cfff233103be309869f01531874741829b0b610066815839500664bd41e980a909661f243a780970d3e40ec077867b08621b4434891eb073a249400c857d0aa20b9c39a90310cfe258412586450ee61acc1c284871c2503be01992f507a602a43a7903b09661f2404b869f23d603bc3688691073a249400c857d0aa20b9c39a810b049619fc35d903082171dcc35f83850472384c563848f11761a145da88a51e8617840c9929c81df1d3c81d839d0b2e006418789250e3a160c13b8f3305ce185444d824b1e86418c3b440a98f92196c32c872109ca10c49d9839520b60e744928895003209f4339873504960b9c952866e80f31da47e38772807741942ae4033806617c409780330be20e543a7803b25ce151a01dc0330be20e541ce872d073612f403c863101524d142a884e520b62494297803b08de118c1258558815300cc97a85f080f300cc7b785f080ef0cc48b4815280bb02ac0dd8125006100ce832852f005e12f4173803304261cb439a805d01520e4c03c88f310c61cdc00f80cf03fe118c32e84e30d821d5447a88b127b2106c064823f0092417c99e81e1043a01dc1318223063e1534247811680bb01e44788845005e12f42ac838720ca14bc94e80a902be0172054c07911e22114832852f015200bc25e8791268a03bc2ac8387253a057c35787cc81df00cc109872d0e6e41942978735015218c42a8807911e6218c3af833d0eb6191400f802f097a0b9c1c990ed08c6257c2a380c104d6054c0ec9169055e123c7eb40798066084c3968737005e3cf425e4033a0ca14bc05480790e5a1cd439b879100aa18c401784bd05ce042c9a28f1b11e6218c01980ef03ca0cf485b92ab0c8a3cfc2314033815201e439686310f220154832852f0e6a042c9a2802f097a02ec3f3803282171cdc2a88ff911e623dc43187d70eb61d7c19e81e5006200040d580270dbe1782079c7c501e30d5401840a981e24d1401784bd20ca14bc25380a881e300bc078855911f214bc74184bd05ce1f342fc40f1805e12f41c980f30b8623e42978e8301e21d543e686d3071238a420d879919aa1f1416692fd04ea23d447993630e5a118c05888b110c60a34323873522a103ce74181fb0e5a1cdc00f80ab005e4cbc25e87cd0a5e0b9c9f2933307261562078c6c12026118a054ce830a8d021e98a802c80f3419404380790a8d00ce20d8e810a5e0b9c3c8815f00660dd2043d0650a5e02a40788087268903c62bc8941097a0b9c07784eb0d7a1f344a786d30bf223d420d855911620b3497e804904be118a077c4bd07261f341ba4087a0ca1714043852e81534194297854f0ac64d1439f8ff911e621fc03c85471e3a049c5b48087894e12f203cc7910a5e1af49f092ff09b20b9425e815f0bf21b4c2ac8033083501ce3c28355064a14dc08583b480bb3a043e6404b8d2a1a3c46f84a4807f007c054402f91521e1c02590851dc21a3434c802f2492082c02e402f80960e340399033037605943c5802f1dc20bd480783bb076a179c1a8803f0bde17ac04384fd235a0f1c76e8078810f05943c59033005e126c1ee87c080e74bfc0258b69071a00741cd808700aa007c039817112820ec42e78deb183e36b48ec8dca80e70e6c0258165071a1e2c819802f05ea403c97f878700e600fe01f814280e701cc2e74087a10a1a34025838d0f0e021c1bc83bb022a3c4a043c04b071a0bd4807878b25fe0e6c98289410b9e03c203ec1e5003e086c1dd405d871a0cc410f805c8097012c4a0940e809742341c6923b099a021a00ed085049e22a41c1903305ea012c00e908d07361e1c03e80ef02864bfc0b285cf005e01ce3aa807312b103be07983832066421412788a9020e00bc1e380ee81e70e0c846804b247622a40439033020e4214127847c810f03cc9ea808681df421403e80ef15f1021e00f83b480fb3b84454838305ea42343c38fe725da01f40438107245e0542043d085211a1e1c025801d07060e6c4549033049e1a6417a815d09364bfc0b285cf005e1d5414683cd00e7) (ReplayFast.packedGroup 6 0xe4c04d401ba0ca002400d83930ce600bc32d866b00d21af404b83550e92099c36982a2812f0024034805500360e4c017865b0cd61af433983891c521b4c56682a30d6208fc1668971239d006e0048673005e196c173866b0c5617e40af81631dae1c82008c011003501a600486730cd601a43908213005e294c32d873705ce025c315816327c9025e004802f0cb601a4390866b072604a433786c1012e026e092826a812f084c5298737005e1fc47f04069801219cc3358213005e294c32d873705ce018c3158443001219ac81291fc80c71e14060801f0726027c0318699047e091c8fe93bd06d9018e00480cf09da1e1434d81f7088e07f42bf836d0d5d014e2cb869080a3007c0754009801204ba01bc9290065002621787910b3e0062002c4b30071000e04b801100c6000c2f585ce800700240028063005a000c01b8001074a004404b805500a6014454b8a85032e29ca004c02d0006018c01b83a5000a49940008ae9042e3fd42ff80690012148408f400580c600b40018097238247a49be81890bfa001201bc14323821e9a001c02d0006053c8e08295006e0272001c063002200b404b80030002039401784711fce4e243e882d102020154002818f0ada15c4858400380c60044016809700061db41d28055000a00bc238856d013625440708230806f0e4c8c5400380c6025c00185ff01ce121408980550b7215d43df4003805a0ed49ac80031b3e341c6da8da717ee01a409d8c0d05560c0c8c58ad327a212cc0194003805a0ed40298063012e000c6598d1314de31bc3b5806900aa304c2e880a2800700b49ac800300c6025c10b80af00aa00142e880a50bda352c066850d1a6a00dc2298c4a819b347c8ec8bfc815f018c01687570ed64d245fc917b00d230ca052c2170006018c0168097284a203441080a502aa142c286806903162fe45b1918b01c2073414082ab019a364c5b68d6e814b509440787f9014a31fc86f8c1a814b0294181811880d305e40bb850d00d1029610b8003185230cc0e6876b1846015430d820f180a462c12e82810b9101a623b813480a300b49328ae9042e3fd43ab87c50ece1dac0878bdd00d2014404ac095005e05ba028d385175e2ba47fa8051121618940c78261012622ac22c910480d349945748217175e3fd40bd817912161894004811f04c245f2031c069005a018c05291c10636321a052c0af00c6056c034802d06f2000405285b3027e182a057c35500c5029600880970dce50141e74069802200b404b85cf0bca01a48e084da80d3004404b85cf0bd2179401685710ada018c057849f093603c47d88069000242c411780a481e315b4057857101361154052810300ce08bc9e280c501c200bc5d28d5b00de4e2418c8033227640e45668199150d02be1058133195e3c4c88b8067063a03d4057802f253501a61ea850d01e100460a48e83005a00443b58407006100460a480110fa200b48db83930021018e01680308023025c74186af02d6059c3c281490956169c2768757005a05447bd8273098a0bdc034865f022a00041918d7d002214340bb80630372121c24d90f9163e1d340198b0b095229fc13840118ec6145c0c78e3307b204348c58b65006600445728347107620f43fc881102a62fd45a984b30361054e1a483031f2a437c244415186aa052604b8e830b4e0154016803120ca025c02a8bf3056e101c0ad94050aee108c33c80f0802300440d18cfe826b2cf401940f188ee03c2014c029190d04ce87f902304160932078d2bb0065038e27581dc81871da41048772810f42e4019408186ee196a02ec0c3034d011e0c3850d1be900e62dc80328057112c83282350056038c01880ab01e219aa015d0650b1e084c31e8735067a049401c861d0102078402e869704820914335806f008e00ac2bf82b7010d011e12282410d3222b41ee816922de1b1c300864507ca1ce402340f18c1241942c782e71dae16c407881250c3a08e41c28356807300e4118412586a60e4c11f813503c200e475b40f18c1241942c782e704d60e0c1c9835704721872071c2130c12163c17380e304d624a411a8383072600c4019861d015608e433583570b624f6c04440e381c603be0a3803281c7007c06082510b9a182411b815f0b1e0b9c3e9836910962264109866b01c603bc7af85b081df13ac3c2816702d64fa40fc40e38cd6184c7e385b101134194309866b0c7a169c3578a1302be059c0b584df0032007c044833d01c6052c04990a10dea42ca071ca13003203043c290650b1e1cd430486450196110c34d823301c644dc42340e385ce3efc1b4838304d61f4a044ca13003203042d386af09be057c3c2863d0b1e1cd430482e70c261cec33585510efa02243b088dd108a032c2218fd70d3608cc7df836907060e143e980e30c39022606086af02d6059c50985a70c8a054c0a5809307c242843308577056e06f40e2911b038604cc0ad81f31216361404491a31ba5021e0928609003200cc30985b11f8e225427285d106721dfc2e780870c7a154439d8ad9086a41942c740878b62058c2e885cf01a60a7c6758175037e1fba00cc0190c1202a404380ef0c2603c4092c5d1003503c601985b1061e3f1c44d8f4320ca163c173827720c61f2a077c087006602a42e880190c124f6c2d880ef00aa09dc30083ff1dfe))) (q (q (ReplayFast.packedGroup 6 0xb342dd804d1c5e246454186710cea1a7c19f8341009f104c4128290809b0aec99088f310c623d445a87030df21cdc35e81bb0ba219143268647009219d437282971a5634bc2f583af1a4e1d646874049a7ba079c1fc403da64223cc43187370d7a06ec2e883b507760cf4854875d082e19341bb803d1a0236b414b85ef1b5500f632681bb0ba20afc36f8e711a4a17bc695403b8706075c166804925fa078c1da81e708b604e443e402b805e00142e886a100560e0c1c4838b01024c8447a88f3116a256c9aa82bb10c61bbc16182bb000a1744015838b005e0e2404081390e6e1d6c2a787090eba0d0419f87030df2075c1c181bb095a104c0f88607104e4c8447a88f31162223401d93b908b500ee35e877b256214740e081ea80570014017802b1da623cc43188f5116a1a841298737002e1af40dd85d120ca00ec02787350da61be4381871d0b7602041c98e2f26aa1d7454192c70576085c1618413068222043ef8d2d152a34a4549889f0b36167401e8255009a33d2027c005005e419438482371da623c442288f50d421af4741804f007100ee8328005005e3b4c478884511ea1a8435e8e83007200ec3848237009f042c7888032807700143508737005e005c35e87350da6170c479886311ea22d40dd8500807315f436986d080573b4c47a88b5105e1a8415e91bf051e4a5c0f386450e6e00bc1fc85f7239200ea00bc5b30009003e374857d27b20c2a002c02b005e006c00781ab000a1a7c01c400f8b2a16e40198f9100b10016015801b000a015401883530056018401780bb001e0aec00b86bd009e1b9439b88c507e21ca200bc0010032040c070903d049203ac26083851c35003e02a8031005e00ac04f812507060c6400785b900b1003e0078055005601840178595002e006c47a88f1116a3bdc42285a701ea046406c86e100a6011c05288e901d5014e96b8728808f02143b9929d0af9003e02a802b005e165400b801b02be011c00785b900b223dc3eb85df0356014a030d077069605fc01840598032253c990872880a700c4092831b03aa475a007c15f0002003c15a848f25d63512023c02b000a006a015c017008e10ec01580478006014c03a402b808e006c01984b3002e01542e3802b1c9603b40868487091e066c71a8e3d1ca201644be8b75020e025202cc17302fa339c61880fb00e1011e00d803309661a7c00b8055008e06ac0db800f004e016428d9315005604047258ae1169a177c243848f02da065406b88a71c7a2f6c72c8e3504321b7422883e9116e21ac141825726f101660238053802e03d422180030fe64074049811e808f005c023809d0057171c0154047803600cc25980551c96015400b848f0a5225f418d8030805700cc00d8597022601ac99088f5116a44fc73186451e7e19fa00bc055003600ac5a780591cae005c01984b308b2393471b818d032a10840e8807f036e1ad49bd8df5063617ca00bc01700aa01640158ae7008e05c40d988ce808f006c6fa939523aa131c0c78031071e479409f83ba802f016402a802b00a6011c00b8090808f395c5a7801b006612cc22c8e4d1c6e011c0db819480a7015402c91e31cae006c0018e53005e4194030803300d615440294061803624a405d81090aa2002a02cc5b900c200ac02a801b006612cc726808b00ce05d484480590061019e00d80330966393404580031ca6019c0db800f02fe07bc0b68bb680cf33ac6a98c87266e064c0988bdf0726039c8c7406180aa2b9c015801b0b72043c01984b31c9a023c050806100cd028604785b902f200c485180bf01ce458c18d937a811f16e40bf90a30339019e675801b006612cc726808b1aa64cdc0c98bdf01ce122c05f85430faa428a030d337030a47940184059827e0de2015c055003600ac01984b31c9a03b4086819b00b206044c0405980aa006c015803309663934076819b1aa637d4018817b190e0c6c988402b80aa006c0158d53035a06bc01880590fde11b46fa4059817202dc02a8ae70036019c02c93951dde11cc95e819080b3015405b80671cb6056c225810d098238dc0308eb7044e016410a402b88960154007817302fa009c05d8ceb186a00ac49e8de6805705cc675817d186a03ec0c0801b0746037c9b08e530a06122c0a0810d1c82447471b4023805e01b4037802b037616cc741808f01d61dcc2dd892900661ac412c8023048a02c4942827b0242058c12480c307c23ff2047c55f000500ae05d892900661a7c017806d0b7603ac32786bd005602843f2877308622de412d808f06c24662036c1df00d100ae49480330d3e01bc39b86bd0f0a13b42d3806d0a9e3a0c990801b00aa23d42598e8b116a1b940d582bb1c390026004802a8113002404440bb801202ea092c009036901560048054823f002435740938012024a08cc0091551045600481f280eb002403a411380120ce2087c0090a09040e00487d2820300243d840f58012173a078c0090c7903ae004861c81cb002430940e180121822066c0090c0102be00485cc814b00242d840a38012163a04fc009072606d204ec009000601d2008c0090021026e9898032812f490c3564083a63e41f42dd406f8d62020c0ed8241003e09e2036d0a104b204740a6406980120e4c35882cd04ea4cf405881db00de01a402a81b502fa01b40c0851280d3) (ReplayFast.packedGroup 6 0x200485d8fba800f00040284005a7b60004109800125fe007c0028009003600840658ed720ca057c2c188fb0e120e242a880270f2e23cc47888f710c621143eb80170ade0d9c58b82610e2e18e4771833d0c8a00c4053802d1691001600082130002006c00f800505fe4bfc009801111e623c44318845227a1ca409c80c1045a001c07b864504623b8c006871c8027000497f801f00120e0c0eb80cf03ea000405680b300890016002801500124bfc14c880105ce0044478884500323de4009401980020bfc0314015801248ec00a81d7002223dc3eb80178002032400f801b019603fc1168123041a08c42568031035606cc21485df045216542768590802b00040e4401180123cb43cb90792122194439f87e0801b4c5401840098002002410980f08013419405187350012039400880a509ca00bc070877f05ce005406692a5112a0034019843127650056000801501ba056200ad06501461cd400480e50e760044052802f01c20b9c101868101d5004600082131d060024017808880134194004400d8002051a004c001001a157c00d93db00120292006c00127b60294006801b001303bc000802f01c2058c7af889b1e86002405180e1015e040c810400d800216cc0558200800f000406080cb015a035401f400584260006000802f002a0062001c38b00090006011801700020c2c35e9065005e00e2000c037001a000c0038011272e23d445a802b000244fc3228878806b17442f085db0356165403a402380460036017801700764c4c00686a112520c2a006c03b262600449cb88f5116a005c35e803d095a010437182bb0086003418580b90d6e419c23c400d80861af4008939711ea22d402086e3007a00ec989844b006a146c4588017000246fc160800d0cae19fa006c237215a233473483c52402219c4358437104e00340f540438d7a00449cb88f5116a010401e84ad00764c4c21c88b10056005c0008f3f0cfe42b446683e503ce24a41858039237e1dcc50786d9190215a425080c50a620232020c02b0e8e000201ec011005600043a3898880770004015800700224e5c47a88b500661d1c89f4035802e4f6c3684011803a0e240eb8011000223cc04b401180560e0c0f2801d002e0e2436881d700221c7445780350076010422d873d00790106015868b000100f61c1801d0712005c36880110e3a000400386bd1e3623d445a803d236e0aec9ab809a807b005c98a86d0807704b42798785000215a4139828900e500d62798001277e210c198845b04be15a42b585b5051246da008c0070a36007400b838900221b42015c3550001008e00380118ba2004200bc001002e1dd400d4017805e005c35e800100460054019843122e2096c38e88b5227e191479f845b0e7a185a00bc01700360214011c0150b2e00ca00bc1bb01e60002003c001003606ec3e2800700021f140018034802b0a840004005803a0e242dd4001800a1744000802f1e2202a2000c005005e0004394838901fa0054478864f108a005c0b1929d07ad005600a81df0009005e74186e8802b00bc00087290712005c35e80050e621a8411b80150dd2224c07e800b11ea23c4422810b023600ca00ace83000900060028e8320ca008c323864b0c9a00ec1c48ed311ee202c47888451dee00ac00280011126058c02080150ade1eb41c0855d109e4bf43b79063109a0ba417584330b0100561c48ed311ee202c0b1804111e23bdc62988450376174439a82e7094e3efc94e803d0d0619d411e823b09d224a4019801503be1e8a020c043008206a200aced311ee202c479886311ea22d439b86bd002a1f3c44588090fea012402f84b7020a04ac3728c51100a0692024ce7100b9000601186470c961934322803b07123b4c478884511e6218c47a88b500561cdc00b800503761744185857d0f1e1e6c33f873525fa1dcc94e815f02ae062c0c48033016a462c03d8e710002038c8f4400182be19140dd8caf102a24342f58001074a17bc5c186df0889008e002803b071241940248e831da623c442288f5116a23cc00b86bd0ef606ec85c80330d3e256c15d804d0a36000c01192cd0afa1cd4173929d123214740af833d0cfe062c0c48753016247a4358893904b1008e02490650045013601d83891da623d445a8049000a42e4019869f26aa12b48328e8311e2211435e81bb009a4b34011404d8d22170c4b44049a0ca00ec0158005037615bc39a82e7007a3a0c185403d87123b4c478884511e6218c47a88b50d7a418c4688317046619d41c98f391e0a08aa01dd065000a00bc0158017027206ec14c803b264223cc43188f5116a1c0c37c87370d7a174401e8001072616ec02686450c9a191c027802700920e9433a86e5095a0a5c6988cff0bd63042027c6470c9619343228299007a0e4c2dd81390e124c8447988630e061be439b81bb0ba20afc36f8e710bda013c1bf88510fbe014c1a08c5080a71be438187df0aa6113a027c065074a0dc2026c299037600ec01e83930b76000409c8709264223d445a882f0e061be439b86bd0ef6174448c8a83067a0cfc1a08031009a0afc0279355095a104c91481f12226214c019837f00b64b0c22b844d161222dc8c58283170d013e34f8086809b1af471786710cea1a7c027403d82721c2499088f5116a20bc38186f90e6e1af42e8803d0576)) (q (ReplayFast.packedGroup 5 0x2e017800900060bfc007800b003224a400980330ee61b140068737003615542578390801b0004004801b001a000c01782ff001e004c3b986c500161cdc1c4879711e2211400c80470f361e3c9ec88f5105e004485281af035a064c46b9099215500460008009000a034c00d800d0006002c39b83890f2e23d401782ff001e004c3b98019125200cc06588f1108a011c0b0815f263a1b14064879b0f1e4f6439a88f310c620bc3aa851b003e12b425a803f0c8a1d743ad8341067e0c042ec87db1e6a250c7b590ab2746460c05e81e7046a036c583804b050a33bc893806f04da04da006c003005e1b42001c0190012006c0428003005e4194384400380020064004801b010a00bc001814508b5000e000802f0032002400d80850df21c0c00680c900161cd439b851b1e5a23d447988f11162218c77b8929002600cc00185bb1f8a139c0658011095a12d4257803f0c8a1d749d88341067e3a82008c00100363cb44788ef70ee223d441788710d82094c39b90a5072206bc0d681930aaa0044119867526de071a008c0010d820a4c7e981e91e69003600280190012006c042802f0532003400185bb00ae005a006c001000a0064004801b010a00bc14c801111620bfc0058737003e0e4c783845b0d82003401986a3097e08cc0fb81e722d209a431640118002002c39a80050032002400d80850e6e00bc069801f1092238c47a80111e5a1eec041838308b61ae40ff4019803600642cb8033001a001200cc019003b41942be4019801200bc17f8019001f000400280d3001d00660008595001200bc00280d312521b44173806d046a1f9403785f902be06240c5811d016216242868258801f003c3684017801a00ca00ac001000a034c374400b8002001406986e9000200bc00280d3003641940048729010a224c03589290015004e000800501a601a2006c0010b7210fc79b83e30aca03446eb81d2800f1b449f6871c800b00041099065000a001c006800720ca0014004802f0da201b4007400d80021ba40048737019600bc012820d01fe08c411a8030800f00bc000800d002223cc431801b000e00cc009801500620cf400f83bb00120e6444c877102be3d7c7c2871b0e2a4fb4394871d0ebe1d5418d80290a9e32bc24d8c8e802b0004004839911323d7c3eb8597035600bc2dd85df00ae12b414c80cb0245004e0008009073222643b88f5f1f0a1c6c38a8873003e0a0401787030df21ca4013806500220b1c479886300260cf420040138002007c01382810eba1d7c322855701d21a9c34e845c801b00040039065003e00241c1801d0006079403e83bd06a208940e580270132) (q (ReplayFast.packedGroup 4 0x81c478801300663bdc3b48f5f0bf21a440af811e800f000400d8003000a034c010800b20ca007c2a8800d0f2e23d447988f7116221fc43187d7000e1914068875b02221c5439a852509fe148c3d6813d028e157401993c71faa0f9c13293af096a1782003c001000e006c001800501a60084006879711ee1f5c4788ef7001615440659065005e007c0cf80331ebe00442be800f05ce045c00984ad00f217842ed80350bf206ac2ca940725b100467eb80010006047c0b5816720ca00bc06080630c42052c08a83dd115a4eb2003c0010036000c00280d3004200343cb88f310c623d4458800b20ca00bc00f81391dc619140cf8033000e047c7eb844302ce05ac32f845b018218840e7847b02290036000801b00060014069802100164194017801f0706075c1c48139002223cc4318ee30c72191419e819f04d601dc0198063024e0032008c001071200bc0eb83830196007c796801108b60abc92d81ed018a031c1fd8231251500460008003000a034c010802f1e5a1e4c22d86c5040616ea006c00b005e000c00d871d1fc61b42005c00120ca001406988fb005e1ca417380030e56002400580130c9e17e40af811f094e0052005c00120ca001406988fb005e1ca417380030e56002431f83630c9e129c031801480074f6c00580030039) (ReplayFast.packedGroup 1 0x2007c0018001000a030407c4005800202ac001c0090002006c001800501a600840059065005e001c2c1871d27b20b9c1c482cf0f2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29855 : (runProg 6 (evenMask 217) (s29855,get4 s29855 0) p29855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h94 h96 h103 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z5417 u62 62),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,(R Z7081 u64 64),Z1815,Z1815⟩,⟨Z2498,(R (R Z7762 u64 64) u94 94),Z2498,Z2498⟩⟩,⟨⟨(R u68 Z170 68),Z3721,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z6193 u94 94),Z1129,Z1129⟩,⟨(R u103 Z2004 103),(R Z7255 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z418 65),Z4171,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,(R Z6763 u64 64),Z1299,Z1299⟩,⟨(R u106 Z2166 106),Z7425,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2903⟩,⟨⟨(R u78 Z693 78),(R Z4666 u62 62),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z6931 u64 64),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R Z2321 u47 47),Z7576,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5583,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R Z7144 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7790 u64 64),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R Z6440 u47 47),Z1163,Z1163⟩,⟨(R u103 Z2024 103),(R Z7286 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4245 u62 62),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1377 91),Z6823,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2204,(R Z7451 u94 94),Z2204,Z2204⟩,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z719 15),(R Z4732 u62 62),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1637 96),Z6976,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2378 78),Z7641,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3245⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5814 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7179,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2663 u113 113),(R (R Z7831 u47 47) u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u15 Z295 15),Z3809,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1195,(R Z6561 u94 94),Z1195,Z1195⟩,⟨(R u103 Z2057 103),(R Z7331 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z561 4),Z4396,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,(R Z6862 u64 64),Z1410,Z1410⟩,⟨Z2235,(R Z7476 u47 47),Z2235,Z2235⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z825 1),(R Z5192 u62 62),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R Z7013 u47 47),Z1659,Z1659⟩,⟨(R u103 Z2429 103),(R Z7687 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3307⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R Z5872 u62 62),Z1090,Z1090⟩,⟨Z1957,(R Z7226 u64 64),Z1957,Z1957⟩,(R u114 Z2703 114)⟩,⟨⟨(R u68 Z361 68),Z3861,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),(R Z6697 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,(R Z7389 u47 47),Z2082,Z2082⟩,(R Z2880 u64 64)⟩,⟨⟨(R u15 Z611 15),Z4512,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1455,Z6906,Z1455,Z1455⟩,⟨(R u106 Z2270 106),Z7513,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3076⟩,⟨⟨(R u114 Z905 114),(R Z5305 u62 62),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z7036 u64 64),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7727 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z5555,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z7104 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2503,(R (R (R Z7767 u47 47) u64 64) u94 94),Z2503,Z2503⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1141,Z6236,Z1141,Z1141⟩,⟨(R u103 Z2009 103),(R Z7262 u47 47),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z427 65),(R Z4182 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z6783 u94 94),Z1328,Z1328⟩,⟨(R u106 Z2173 106),Z7432,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2907⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4702 u62 62),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1569 15),Z6937,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2336,(R Z7587 u64 64),Z2336,Z2336⟩,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5676,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),(R Z7160 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,(R (R Z7795 u47 47) u64 64),Z2623,Z2623⟩⟩,⟨⟨(R Z250 u14 14),Z3762,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1169,(R Z6492 u64 64),Z1169,Z1169⟩,⟨(R u103 Z2028 103),(R Z7290 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u15 Z500 15),Z4280,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1384 91),Z6833,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2216,Z7457,Z2216,Z2216⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5074,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1641 96),(R Z6989 u47 47),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2382,(R (R Z7651 u64 64) u94 94),Z2382,Z2382⟩,Z3260⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5833 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),(R Z7187 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2673,(R Z7837 u47 47),Z2673,Z2673⟩⟩,⟨⟨(R Z328 u79 79),Z3828,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z6592 u47 47),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2061 103),(R Z7350 u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z574 68),(R Z4413 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z6877 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,(R Z7482 u64 64),Z2239,Z2239⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z7023,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R (R Z7696 u64 64) u94 94),Z2439,Z2439⟩,Z3311⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1103,(R Z6028 u64 64),Z1103,Z1103⟩,⟨Z1963,(R Z7235 u47 47),Z1963,Z1963⟩,(R u114 Z2707 114)⟩,⟨⟨(R u68 Z371 68),Z3868,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),Z6716,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2102 57),(R Z7395 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z4616 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z6912,Z1472,Z1472⟩,⟨Z2276,(R (R Z7530 u64 64) u94 94),Z2276,Z2276⟩,Z3086⟩,⟨⟨Z924,Z5311,Z924,Z924⟩,⟨(R Z1787 u39 39),Z7047,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2485,(R Z7732 u64 64),Z2485,Z2485⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5564 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z7119,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,(R Z6309 u94 94),Z1153,Z1153⟩,⟨(R u103 Z2013 103),(R Z7269 u47 47),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 Z2744 117)⟩,⟨⟨Z436,Z4220,Z436,Z436⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6790 u47 47),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7438,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z2911⟩,⟨⟨(R u15 Z706 15),(R Z4715 u62 62),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1583 96),(R Z6943 u47 47),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,(R Z7604 u64 64),Z2346,Z2346⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z5700 u62 62),Z1018,Z1018⟩,⟨(R u53 Z1879 53),(R Z7169 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,(R Z7807 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z262 78),Z3789,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,(R Z6533 u94 94),Z1177,Z1177⟩,⟨Z2042,Z7296,Z2042,Z2042⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R Z541 u79 79),(R Z4308 u62 62),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1388 91),(R Z6839 u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z7462,Z2222,Z2222⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5113 u62 62),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1651 96),(R (R Z7000 u64 64) u94 94),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u106 Z2386 106),(R Z7666 u64 64),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3295⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3601,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1070,(R Z5848 u62 62),Z1070,Z1070⟩,⟨Z1931,Z7193,Z1931,Z1931⟩,⟨(R Z2690 u50 50),(R Z7845 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R Z6652 u64 64),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2066 103),Z7364,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u68 Z583 68),Z4417,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6883 u64 64),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2248,(R Z7486 u47 47),Z2248,Z2248⟩,(R u121 Z3039 121)⟩,⟨⟨Z864,Z5232,Z864,Z864⟩,⟨(R Z1734 u42 42),Z7027,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2454,Z7708,Z2454,Z2454⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R Z6061 u94 94),Z1115,Z1115⟩,⟨Z1969,Z7246,Z1969,Z1969⟩,(R u53 Z2721 53)⟩,⟨⟨(R u68 Z378 68),Z3882,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z6730 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7400,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z2894⟩,⟨⟨(R u78 Z679 78),(R Z4642 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1490,(R Z6916 u64 64),Z1490,Z1490⟩,⟨(R u106 Z2281 106),(R Z7545 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z942 u27 27),(R Z5338 u62 62),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1791 u39 39),(R Z7067 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2489,(R (R Z7747 u64 64) u94 94),Z2489,Z2489⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z5578,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R Z7132 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2599 114),Z7785,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R Z6348 u64 64),Z1158,Z1158⟩,⟨(R u103 Z2020 103),Z7279,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u117 Z2751 117)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4228,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1372 91),(R Z6805 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7447 u94 94),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u15 Z711 15),(R Z4722 u62 62),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u91 Z1590 91),(R Z6968 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7626 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5794 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7173,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2658,(R Z7817 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z274 78),Z3801,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1181,(R Z6549 u94 94),Z1181,Z1181⟩,⟨Z2047,(R Z7306 u64 64),Z2047,Z2047⟩,Z2806⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1392 91),(R Z6855 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2228,(R Z7471 u47 47),Z2228,Z2228⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z799 78),(R Z5176 u62 62),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z7006 u47 47),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7681 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3301⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3632,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1081,(R Z5866 u62 62),Z1081,Z1081⟩,⟨Z1942,(R Z7205 u94 94),Z1942,Z1942⟩,⟨(R u114 Z2695 114),(R Z7851 u64 64),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3854,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R Z6677 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2071,(R Z7369 u64 64),Z2071,Z2071⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u68 Z590 68),Z4496,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),Z6901,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2264 u42 42),Z7503,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3072⟩,⟨⟨(R Z890 u50 50),Z5281,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u106 Z1743 106),(R Z7031 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2472,(R Z7720 u47 47),Z2472,Z2472⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),(R Z6160 u47 47),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,(R Z7251 u94 94),Z1973,Z1973⟩,(R u53 Z2727 53)⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6754 u94 94),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z7409,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2899⟩,⟨⟨(R u78 Z685 78),Z4656,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1498 u94 94),Z6923,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,(R Z7563 u64 64),Z2295,Z2295⟩,(R Z3104 u122 122)⟩,⟨⟨Z950,(R Z5401 u62 62),Z950,Z950⟩,⟨(R u103 Z1802 103),(R Z7072 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2494,(R (R Z7756 u47 47) u94 94),Z2494,Z2494⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z5527,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,Z7086,Z1818,Z1818⟩,⟨Z2499,(R (R Z7763 u47 47) u94 94),Z2499,Z2499⟩⟩,⟨⟨(R u68 Z171 68),Z3722,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1132,(R Z6196 u94 94),Z1132,Z1132⟩,⟨(R u103 Z2005 103),(R (R Z7256 u64 64) u94 94),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z421 65),Z4172,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,(R Z6776 u47 47),Z1300,Z1300⟩,⟨(R u106 Z2167 106),Z7428,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z2904⟩,⟨⟨(R u78 Z696 78),(R Z4668 u62 62),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z6934,Z1553,Z1553⟩,⟨Z2323,(R Z7577 u64 64),Z2323,Z2323⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5584 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z7149 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7791 u47 47),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z6448 u64 64),Z1165,Z1165⟩,⟨(R u103 Z2025 103),(R Z7287 u47 47),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u106 Z482 106),(R Z4246 u62 62),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1378 91),(R Z6826 u47 47),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2210 u47 47),(R (R Z7452 u64 64) u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u15 Z722 15),Z5057,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),(R Z6979 u47 47),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u106 Z2379 106),(R Z7642 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3247⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3587,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5816 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7182,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2665 u113 113),(R Z7832 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z304 u39 39),Z3823,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1198,(R (R Z6565 u64 64) u94 94),Z1198,Z1198⟩,⟨(R u103 Z2058 103),Z7334,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z563 4),Z4407,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6871 u47 47),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2236,Z7477,Z2236,Z2236⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z840 65),(R Z5206 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z7015 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2432 103),(R Z7688 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z5914 u94 94),Z1093,Z1093⟩,⟨Z1959,Z7227,Z1959,Z1959⟩,(R u114 Z2704 114)⟩,⟨⟨(R u68 Z365 68),Z3862,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R Z6700 u64 64),Z1231,Z1231⟩,⟨Z2083,(R Z7391 u64 64),Z2083,Z2083⟩,(R Z2881 u64 64)⟩,⟨⟨(R u15 Z615 15),Z4604,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1469,Z6908,Z1469,Z1469⟩,⟨(R u106 Z2271 106),(R Z7521 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u114 Z908 114),(R Z5308 u62 62),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z7038,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2480 u64 64),(R Z7729 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5556,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R Z7106 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2504,(R (R Z7768 u64 64) u94 94),Z2504,Z2504⟩⟩,⟨⟨Z175,Z3729,Z175,Z175⟩,⟨Z1146,(R Z6253 u94 94),Z1146,Z1146⟩,⟨(R u103 Z2010 103),Z7263,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z428 65),(R Z4184 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6785,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u106 Z2175 106),(R Z7433 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2908⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4704 u62 62),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1573 15),Z6940,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2342,(R (R Z7594 u47 47) u94 94),Z2342,Z2342⟩,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5678 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z7162 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,(R Z7796 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z253 u14 14),Z3763,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1172,(R Z6493 u94 94),Z1172,Z1172⟩,⟨(R u103 Z2029 103),(R (R Z7291 u47 47) u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z517 u27 27),Z4283,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),Z6835,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2219,(R Z7458 u47 47),Z2219,Z2219⟩,(R u121 Z2938 121)⟩,⟨⟨Z758,Z5083,Z758,Z758⟩,⟨(R u96 Z1642 96),Z6990,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u78 Z2383 78),Z7654,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3261⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5835 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z7189,Z1924,Z1924⟩,⟨Z2683,(R Z7839 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨(R Z1208 u32 32),(R Z6597 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2062 103),(R Z7352 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u68 Z577 68),(R Z4414 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6878 u47 47),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2240,(R Z7483 u47 47),Z2240,Z2240⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z851 65),Z5228,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z7024 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2441 103),(R Z7702 u47 47),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,Z6036,Z1105,Z1105⟩,⟨Z1964,(R Z7237 u64 64),Z1964,Z1964⟩,Z2709⟩,⟨⟨(R u68 Z372 68),Z3875,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),Z6719,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7396 u47 47) u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z2891⟩,⟨⟨(R u78 Z634 78),Z4624,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z6913,Z1473,Z1473⟩,⟨Z2278,(R Z7536 u47 47),Z2278,Z2278⟩,Z3095⟩,⟨⟨(R Z938 u27 27),(R Z5312 u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1788 u39 39),(R Z7050 u47 47),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2486,(R (R Z7738 u47 47) u94 94),Z2486,Z2486⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z5567,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z7125 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7782,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3735,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z6313,Z1155,Z1155⟩,⟨(R u103 Z2014 103),(R Z7271 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2745 117)⟩,⟨⟨Z440,Z4223,Z440,Z440⟩,⟨(R u91 Z1368 91),(R Z6792 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7441 u47 47),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u15 Z707 15),(R Z4716 u62 62),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6945 u64 64),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2347,(R Z7609 u47 47),Z2347,Z2347⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5703 u62 62),Z1023,Z1023⟩,⟨(R u53 Z1888 53),(R Z7170 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,(R Z7812 u47 47),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z263 78),Z3794,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1178,(R Z6537 u94 94),Z1178,Z1178⟩,⟨Z2044,Z7298,Z2044,Z2044⟩,(R u117 Z2787 117)⟩,⟨⟨Z546,Z4311,Z546,Z546⟩,⟨(R u91 Z1389 91),(R (R Z6845 u47 47) u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2223,Z7464,Z2223,Z2223⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5136 u62 62),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1652 96),Z7003,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z7672 u64 64),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3603,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,(R Z5850 u62 62),Z1076,Z1076⟩,⟨Z1935,Z7198,Z1935,Z1935⟩,⟨Z2691,(R (R Z7847 u47 47) u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R Z6664 u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,Z7365,Z2067,Z2067⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z586 68),Z4419,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6895,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2252,(R (R Z7487 u47 47) u64 64),Z2252,Z2252⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z885,(R Z5233 u62 62),Z885,Z885⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7028 u47 47),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2465,(R Z7715 u47 47),Z2465,Z2465⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R Z6092 u47 47),Z1118,Z1118⟩,⟨Z1970,(R Z7247 u64 64),Z1970,Z1970⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z379 68),Z3883,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z6734,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z7401 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2895⟩,⟨⟨(R u78 Z680 78),(R Z4643 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u94 94),Z6917,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2282 106),(R Z7549 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3100 u122 122)⟩,⟨⟨(R Z943 u27 27),(R Z5361 u62 62),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u103 Z1796 103),Z7068,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2490,(R (R Z7753 u64 64) u94 94),Z2490,Z2490⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5579 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R (R Z7134 u47 47) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2602 114),(R Z7786 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z6361 u94 94),Z1160,Z1160⟩,⟨(R u103 Z2021 103),(R Z7280 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u78 Z472 78),Z4236,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1373 91),(R Z6817 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,(R Z7448 u94 94),Z2189,Z2189⟩,(R u57 Z2921 57)⟩,⟨⟨(R u15 Z713 15),(R Z4724 u62 62),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u91 Z1592 91),(R Z6970 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u62 62),(R (R Z7631 u47 47) u64 64),(R (R (R Z2371 u14 14) u42 42) u62 62),(R (R (R Z2371 u14 14) u42 42) u62 62)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5800 u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z7176,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,(R Z7824 u47 47),Z2659,Z2659⟩⟩,⟨⟨Z277,Z3803,Z277,Z277⟩,⟨Z1182,(R Z6553 u94 94),Z1182,Z1182⟩,⟨(R Z2052 u39 39),(R Z7317 u47 47),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z555 4),Z4391,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1393 91),Z6857,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2230,(R Z7473 u64 64),Z2230,Z2230⟩,(R u57 Z3002 57)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5185 u62 62),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7007,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7682 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,(R Z5868 u62 62),Z1082,Z1082⟩,⟨Z1945,(R Z7212 u47 47),Z1945,Z1945⟩,⟨Z2697,(R (R Z7852 u47 47) u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z351 4),Z3858,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),(R Z6680 u47 47),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2072,(R Z7380 u47 47),Z2072,Z2072⟩,Z2859⟩,⟨⟨(R u68 Z592 68),Z4499,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),Z6902,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2266 u42 42),(R Z7509 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u114 Z897 114),(R Z5283 u62 62),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1744 114),(R Z7033 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7722 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1126 u94 94),(R Z6168 u64 64),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R Z7252 u94 94),Z1974,Z1974⟩,(R u53 Z2728 53)⟩,⟨⟨(R u1 Z392 1),Z3910,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6756,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7410 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2900⟩,⟨⟨(R u78 Z687 78),Z4657,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,Z6926,Z1505,Z1505⟩,⟨(R Z2316 u47 47),(R (R Z7565 u47 47) u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z952 91),(R Z5410 u62 62),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1803 103),Z7076,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2495,(R (R Z7758 u64 64) u94 94),Z2495,Z2495⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z5530 u62 62),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z7092 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2501,(R (R Z7765 u64 64) u94 94),Z2501,Z2501⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R Z6224 u47 47),Z1135,Z1135⟩,⟨(R u103 Z2007 103),Z7259,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z422 65),Z4175,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R Z6778 u64 64),Z1302,Z1302⟩,⟨(R u106 Z2169 106),Z7429,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z2905⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4671,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u15 Z1567 15),Z6935,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2325,(R Z7585 u47 47),Z2325,Z2325⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5585,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z7151 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7793 u64 64),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z228,Z3759,Z228,Z228⟩,⟨Z1166,(R Z6453 u94 94),Z1166,Z1166⟩,⟨(R u103 Z2026 103),Z7288,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4248 u62 62),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1379 91),(R Z6828 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2212 u47 47),Z7455,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5069,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1639 96),(R Z6981 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u106 Z2380 106),(R Z7643 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3258⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5821 u62 62),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7185 u47 47),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,(R Z7834 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z317 103),Z3826,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1203 u32 32),(R (R Z6568 u64 64) u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2059 103),(R Z7340 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z564 4),Z4408,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z6873 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2237,(R Z7478 u64 64),Z2237,Z2237⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z7021 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2435 103),(R (R Z7694 u47 47) u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,(R Z5989 u94 94),Z1098,Z1098⟩,⟨Z1961,(R Z7228 u94 94),Z1961,Z1961⟩,(R u114 Z2705 114)⟩,⟨⟨(R u68 Z366 68),Z3863,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R Z6704 u47 47),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z7392 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z631 78),Z4607,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z6910,Z1470,Z1470⟩,⟨(R u106 Z2272 106),(R Z7522 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3078 u64 64)⟩,⟨⟨Z911,Z5309,Z911,Z911⟩,⟨Z1765,Z7042,Z1765,Z1765⟩,⟨Z2481,(R Z7730 u47 47),Z2481,Z2481⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5557 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z7115 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2505,(R Z7779 u47 47),Z2505,Z2505⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1148,(R Z6284 u47 47),Z1148,Z1148⟩,⟨(R u103 Z2011 103),(R Z7264 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z430 65),Z4187,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6787,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u106 Z2177 106),(R Z7434 u94 94),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z2909⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4713 u62 62),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6941,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2344,(R (R Z7596 u64 64) u94 94),Z2344,Z2344⟩,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5685 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,(R Z7164 u47 47),Z1865,Z1865⟩,⟨Z2635,(R Z7802 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R Z254 u14 14),Z3784,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1174,(R Z6524 u47 47),Z1174,Z1174⟩,⟨Z2030,(R Z7292 u64 64),Z2030,Z2030⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u91 Z529 91),(R Z4305 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1386 91),(R Z6836 u47 47),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2220,Z7459,Z2220,Z2220⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z765 15),(R Z5086 u62 62),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1649 96),(R Z6991 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2384 78),(R Z7657 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5837 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1926,Z7190,Z1926,Z1926⟩,⟨Z2684,(R (R Z7841 u47 47) u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),(R Z6600 u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2064 103),(R (R Z7359 u47 47) u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u68 Z580 68),(R Z4415 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R Z6880 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2241,Z7484,Z2241,Z2241⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z854 65),Z5230,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u113 113),Z7025,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u103 Z2444 103),(R Z7704 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨Z1965,Z7242,Z1965,Z1965⟩,Z2710⟩,⟨⟨(R u68 Z373 68),Z3880,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6725,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7397 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z2892⟩,⟨⟨(R u78 Z635 78),Z4636,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,(R Z6914 u47 47),Z1485,Z1485⟩,⟨(R u106 Z2279 106),(R Z7538 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3097⟩,⟨⟨Z940,Z5328,Z940,Z940⟩,⟨Z1789,(R Z7052 u64 64),Z1789,Z1789⟩,⟨Z2487,(R (R Z7740 u64 64) u94 94),Z2487,Z2487⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5570 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z7127 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7783,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3737,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1156,Z6316,Z1156,Z1156⟩,⟨(R u103 Z2016 103),(R Z7275 u47 47),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 Z2749 117)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4224,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1369 91),Z6797,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7442,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u15 Z708 15),Z4719,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6956 u47 47),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2348,(R Z7615 u47 47),Z2348,Z2348⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5705 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),(R (R Z7171 u47 47) u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2647,(R Z7814 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z268 78),Z3799,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1179,(R Z6541 u94 94),Z1179,Z1179⟩,⟨Z2045,Z7303,Z2045,Z2045⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z548 4),Z4376,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1390 91),(R (R Z6847 u64 64) u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2224,(R Z7465 u47 47),Z2224,Z2224⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z797 78),(R Z5163 u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7004,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u78 Z2389 78),(R Z7675 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3613,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1077,(R Z5852 u62 62),Z1077,Z1077⟩,⟨Z1937,(R Z7199 u47 47),Z1937,Z1937⟩,⟨(R u114 Z2693 114),(R Z7849 u47 47),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R Z6669 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2068,(R Z7367 u47 47),Z2068,Z2068⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z587 68),Z4420,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6898 u47 47),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2259,(R Z7488 u64 64),Z2259,Z2259⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z887 u50 50),Z5234,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1737 u42 42) u50 50),Z7029,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2467,(R Z7717 u64 64),Z2467,Z2467⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z6100 u64 64),Z1121,Z1121⟩,⟨Z1971,(R Z7249 u94 94),Z1971,Z1971⟩,(R u53 Z2725 53)⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6745 u47 47),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z7402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2897⟩,⟨⟨(R u78 Z682 78),(R Z4644 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1496 u94 94),Z6920,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z2284 106),(R Z7556 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u91 Z945 91),(R Z5388 u62 62),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u103 Z1797 103),Z7070,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2491,(R Z7754 u94 94),Z2491,Z2491⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5580,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R (R Z7136 u64 64) u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2605 114),Z7787,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3743,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z6400 u64 64),Z1161,Z1161⟩,⟨(R u103 Z2022 103),(R Z7282 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2753⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4239,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1374 91),Z6820,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2191,(R Z7449 u94 94),Z2191,Z2191⟩,(R u57 Z2922 57)⟩,⟨⟨(R u15 Z716 15),(R Z4729 u62 62),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1594,Z6971,Z1594,Z1594⟩,⟨(R (R (R Z2374 u14 14) u42 42) u62 62),(R Z7632 u64 64),(R (R (R Z2374 u14 14) u42 42) u62 62),(R (R (R Z2374 u14 14) u42 42) u62 62)⟩,Z3243⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5809 u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),Z7177,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u113 113),(R Z7829 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z281,Z3806,Z281,Z281⟩,⟨Z1186,(R (R Z6557 u47 47) u94 94),Z1186,Z1186⟩,⟨(R Z2055 u39 39),(R Z7319 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z6860 u47 47),Z1394,Z1394⟩,⟨Z2233,Z7474,Z2233,Z2233⟩,(R u57 Z3010 57)⟩,⟨⟨Z811,(R Z5188 u62 62),Z811,Z811⟩,⟨(R u96 Z1657 96),(R Z7008 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u78 Z2394 78),(R Z7684 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3635,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1087,(R Z5869 u62 62),Z1087,Z1087⟩,⟨Z1948,(R Z7214 u64 64),Z1948,Z1948⟩,Z2698⟩,⟨⟨(R u4 Z352 4),Z3859,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,(R Z6688 u64 64),Z1224,Z1224⟩,⟨Z2073,(R Z7385 u47 47),Z2073,Z2073⟩,Z2866⟩,⟨⟨Z595,(R Z4506 u62 62),Z595,Z595⟩,⟨Z1447,Z6904,Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R Z7511 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u114 Z899 114),(R Z5290 u62 62),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z7034 u47 47),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7724 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1127 u94 94),Z6172,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1975,(R Z7253 u94 94),Z1975,Z1975⟩,(R u53 Z2729 53)⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6758,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),(R Z7422 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z2901⟩,⟨⟨(R u78 Z689 78),Z4660,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6929 u47 47),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2318 u47 47),Z7567,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u91 Z954 91),(R Z5413 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R Z7079 u47 47),Z1805,Z1805⟩,⟨Z2496,(R Z7759 u94 94),Z2496,Z2496⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5554,Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z7094 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,(R (R Z7766 u47 47) u94 94),Z2502,Z2502⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R Z6232 u64 64),Z1137,Z1137⟩,⟨(R u103 Z2008 103),Z7261,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z424 65),Z4176,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,Z6781,Z1305,Z1305⟩,⟨(R u106 Z2171 106),(R Z7431 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2906⟩,⟨⟨(R u78 Z700 78),Z4672,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1568,(R Z6936 u94 94),Z1568,Z1568⟩,⟨Z2334,Z7586,Z2334,Z2334⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5586 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z7155 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,(R Z7794 u47 47),Z2613,Z2613⟩⟩,⟨⟨(R Z249 u14 14),Z3761,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1167,(R Z6484 u47 47),Z1167,Z1167⟩,⟨(R u103 Z2027 103),(R Z7289 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u117 Z2781 117)⟩,⟨⟨Z493,Z4252,Z493,Z493⟩,⟨(R u91 Z1381 91),Z6831,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2215 u47 47),Z7456,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5071 u62 62),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1640 96),Z6986,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7649 u47 47) u94 94),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3259⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5830 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z7186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2671,(R Z7836 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u103 Z323 103),Z3827,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1206 u32 32),Z6581,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2060 103),(R Z7342 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z566 4),Z4412,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6875 u47 47),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2238,(R Z7480 u47 47),Z2238,Z2238⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z845 65),Z5226,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z7022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2438 103),(R Z7695 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,(R Z6020 u47 47),Z1100,Z1100⟩,⟨Z1962,Z7229,Z1962,Z1962⟩,(R u114 Z2706 114)⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z6708 u47 47) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z7394 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u78 Z632 78),(R Z4614 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1471,Z6911,Z1471,Z1471⟩,⟨Z2274,(R (R Z7528 u47 47) u94 94),Z2274,Z2274⟩,Z3084⟩,⟨⟨Z917,(R Z5310 u62 62),Z917,Z917⟩,⟨Z1773,(R Z7043 u94 94),Z1773,Z1773⟩,⟨Z2483,(R (R Z7731 u47 47) u64 64),Z2483,Z2483⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z5561,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z7117 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2506,Z7780,Z2506,Z2506⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R Z6292 u64 64),Z1151,Z1151⟩,⟨(R u103 Z2012 103),Z7266,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z431 65),Z4188,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6789,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u106 Z2180 106),Z7435,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2910⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4714 u62 62),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1581 96),Z6942,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2345,(R Z7602 u47 47),Z2345,Z2345⟩,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5691 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z7166 u64 64),Z1871,Z1871⟩,⟨Z2639,(R Z7805 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z256 78),Z3787,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1176,(R Z6532 u64 64),Z1176,Z1176⟩,⟨Z2041,Z7295,Z2041,Z2041⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u91 Z535 91),(R Z4306 u62 62),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R Z6838 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2221,(R Z7460 u64 64),Z2221,Z2221⟩,(R u121 Z2941 121)⟩,⟨⟨(R u15 Z767 15),Z5103,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1650 96),(R (R Z6998 u47 47) u94 94),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 Z2385 106),(R Z7659 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3598,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5845 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z7191,Z1928,Z1928⟩,⟨(R Z2689 u50 50),(R Z7843 u47 47),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z339 4),Z3832,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,(R Z6644 u47 47),Z1212,Z1212⟩,⟨(R u103 Z2065 103),(R (R Z7361 u64 64) u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z581 68),(R Z4416 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R (R Z6882 u47 47) u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2242,(R Z7485 u64 64),Z2242,Z2242⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z859 u113 113),Z5231,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1712,(R Z7026 u64 64),Z1712,Z1712⟩,⟨(R Z2450 u79 79),Z7706,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3663,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z6044,Z1114,Z1114⟩,⟨Z1966,(R Z7245 u47 47),Z1966,Z1966⟩,Z2717⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R Z6728 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7399,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z2893⟩,⟨⟨(R Z651 u79 79),(R Z4641 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1487,Z6915,Z1487,Z1487⟩,⟨(R u106 Z2280 106),(R Z7543 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3098⟩,⟨⟨(R Z941 u27 27),Z5333,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1790 u39 39),(R Z7065 u47 47),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2488,(R (R Z7745 u47 47) u94 94),Z2488,Z2488⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5577,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z7128 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2598 114),(R Z7784 u47 47),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,(R Z6340 u47 47),Z1157,Z1157⟩,⟨(R u103 Z2018 103),(R Z7277 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 Z2750 117)⟩,⟨⟨(R Z464 u42 42),Z4227,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1370 91),(R Z6803 u47 47),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7443 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u15 Z710 15),Z4720,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1588 96),(R Z6958 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2350,Z7621,Z2350,Z2350⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5707 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1893 u39 39),(R Z7172 u64 64),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2649,(R (R Z7816 u47 47) u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3800,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1180,(R Z6545 u94 94),Z1180,Z1180⟩,⟨Z2046,(R Z7304 u47 47),Z2046,Z2046⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z551 4),Z4387,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),(R Z6853 u47 47),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2225,(R Z7467 u64 64),Z2225,Z2225⟩,(R u57 Z3000 57)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5170 u62 62),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z7005,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u106 Z2391 106),(R Z7677 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1079,(R Z5864 u62 62),Z1079,Z1079⟩,⟨Z1939,(R Z7201 u64 64),Z1939,Z1939⟩,⟨(R u114 Z2694 114),(R (R Z7850 u47 47) u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3840,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R Z6672 u64 64),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2070,Z7368,Z2070,Z2070⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z589 68),Z4488,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1433 96),(R Z6900 u64 64),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2261,(R Z7500 u64 64),Z2261,Z2261⟩,Z3052⟩,⟨⟨(R Z888 u50 50),(R Z5256 u62 62),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z7030 u64 64),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2469,Z7719,Z2469,Z2469⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),(R Z6129 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R Z7250 u94 94),Z1972,Z1972⟩,(R u53 Z2726 53)⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6747 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),(R Z7408 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2898⟩,⟨⟨(R u78 Z683 78),Z4647,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1497 u94 94),Z6921,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2293,(R Z7560 u64 64),Z2293,Z2293⟩,(R Z3102 u122 122)⟩,⟨⟨(R u91 Z948 91),(R Z5395 u62 62),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1799,Z7071,Z1799,Z1799⟩,⟨Z2492,(R Z7755 u94 94),Z2492,Z2492⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5582 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z7142 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7788 u47 47),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u65 Z214 65),Z3745,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R Z6409 u94 94),Z1162,Z1162⟩,⟨(R u103 Z2023 103),Z7283,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u78 Z478 78),Z4240,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),Z6821,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R (R Z7450 u47 47) u94 94),Z2198,Z2198⟩,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z717 15),(R Z4730 u62 62),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u91 Z1597 91),Z6973,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u106 Z2375 106),(R Z7640 u47 47),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3244⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5812 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z7178 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2661 u113 113),(R Z7830 u47 47),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u15 Z289 15),Z3808,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1192,(R (R Z6560 u47 47) u94 94),Z1192,Z1192⟩,⟨Z2056,(R Z7329 u47 47),Z2056,Z2056⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z560 4),Z4395,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,Z6861,Z1409,Z1409⟩,⟨Z2234,Z7475,Z2234,Z2234⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z814 1),(R Z5190 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z7010,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2428,(R (R Z7686 u47 47) u64 64),Z2428,Z2428⟩,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R Z5871 u62 62),Z1088,Z1088⟩,⟨Z1954,(R Z7224 u47 47),Z1954,Z1954⟩,Z2701⟩,⟨⟨(R u4 Z353 4),Z3860,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),(R Z6692 u47 47),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2076,(R Z7387 u64 64),Z2076,Z2076⟩,Z2878⟩,⟨⟨Z599,(R Z4508 u62 62),Z599,Z599⟩,⟨Z1450,Z6905,Z1450,Z1450⟩,⟨(R u106 Z2269 106),(R Z7512 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u114 Z903 114),(R Z5296 u62 62),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u106 Z1749 106),(R (R Z7035 u47 47) u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7726 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1128 u94 94),Z6176,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1976,(R (R Z7254 u47 47) u94 94),Z1976,Z1976⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z415 65),Z4164,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z6761 u47 47),Z1288,Z1288⟩,⟨(R u106 Z2164 106),Z7423,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2902⟩,⟨⟨(R u78 Z691 78),(R Z4665 u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6930,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R Z2319 u47 47),(R Z7575 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z956,(R Z5415 u62 62),Z956,Z956⟩,⟨(R u103 Z1808 103),Z7080,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2497,(R (R Z7760 u47 47) u94 94),Z2497,Z2497⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29855 ok29855)
