import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s32563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 1135039056419192944) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007083520195) (lf 9371972922318135263308) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859747) (lf 78074720927756) (lf 1859747) (lf 1859747))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1144031961552699436) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 8486529212276024311894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 104463134605326) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 100064484294710) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7896044233139708969014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609772716176) (lf 1022407285298987028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 114359544709146) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832377997) (lf 1026933973664432206) (lf 14832377997) (lf 14832377997)) (node (lf 69823216705591) (lf 9298086856935755857978) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725987057749) (lf 1022421580158320678) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 103365904662576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 837769590141796396) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8412697195586731589710) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 102263507337260) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 1144040757645852716) (lf 7583703087) (lf 7583703087)) (node (lf 5436465223) (lf 9298194960918998990938) (lf 5436465223) (lf 5436465223)) (node (lf 8389501029) (lf 103364025614356) (lf 8389501029) (lf 8389501029))) (node (node (lf 819738705199775878) (lf 1144014369970962486) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 8043708257722201391158) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1022421579084578838) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7674692299359418548256) (lf 2056419) (lf 2056419))) (node (node (lf 2214780943) (lf 138547391594580) (lf 2214780943) (lf 2214780943)) (node (lf 139650796011694) (lf 8855419042361449857082) (lf 139650796011694) (lf 139650796011694)) (node (lf 1135030266232520908) (lf 1022435874480783408) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 104465953177656) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3391845) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 1080966172666970156) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1080981565829988436) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 5682272792713718054926) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 927837190347636870) (lf 125353251864620) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1532083) (lf 9371783754641110941742) (lf 1532083) (lf 1532083)) (node (lf 1071970524325265550) (lf 9372026978707803340900) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 7231844335302459260950) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 1080966174210916410) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 8265123229802647207990) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211594469526) (lf 1022435873004388378) (lf 118211594469526) (lf 118211594469526)) (node (lf 15638143161) (lf 118757993938976) (lf 15638143161) (lf 15638143161))) (node (node (lf 1318945) (lf 1008926172358901850) (lf 1318945) (lf 1318945)) (node (lf 1441185969377509408) (lf 8043708269816829296716) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1040475) (lf 15235252284) (lf 1040475) (lf 1040475)) (node (lf 3309863) (lf 108864402407486) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3375473) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 1080977167783411756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 1144039658134208596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855486620552901755048) (lf 7010483402019495477262) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 95666437783598) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 1144009971320127534) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595529) (lf 1022435872064864268) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 8117459187627968741398) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698373275) (lf 1026932874152804428) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 9372026953419035902006) (lf 16980091067) (lf 16980091067)) (node (lf 104576584816600607743361050) (lf 1044959918857977888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347548) (lf 7010609516003201613862) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528357437477) (lf 1135030260460388448) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115941660810297348) (lf 8486466156383682871372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944727638820388896) (lf 16845946950) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326265) (lf 120960238452816) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 1144052852743716988) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 981897974504915022) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 7231799293808627335180) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1080983764853276716) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 9298239994716249522262) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 114358739402766) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 9297996782744185028662) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107619411) (lf 1022424877485293588) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 8117315077937450762272) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14832607381) (lf 1135020364721520718) (lf 14832607381) (lf 14832607381)) (node (lf 4228309039) (lf 1035930175722389562) (lf 4228309039) (lf 4228309039)) (node (lf 12839492374438441861204) (lf 1022435873809694758) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 981884780365135916) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 9371927887421373104206) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 7010609501709550452748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758472331) (lf 113258623778860) (lf 13758472331) (lf 13758472331)) (node (lf 132503030849705) (lf 6863008546213539004462) (lf 132503030849705) (lf 132503030849705)) (node (lf 5302181903) (lf 9372081016405773746266) (lf 5302181903) (lf 5302181903)) (node (lf 8389500973) (lf 114359142055956) (lf 8389500973) (lf 8389500973))) (node (node (lf 963870385950048390) (lf 927843786880041018) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639145) (lf 9298086854736732602422) (lf 12416639145) (lf 12416639145)) (node (lf 5973401671) (lf 1022438071759241238) (lf 5973401671) (lf 5973401671)) (node (lf 1859763) (lf 104464342564896) (lf 1859763) (lf 1859763))) (node (node (lf 270351) (lf 139646433132551) (lf 270351) (lf 270351)) (node (lf 4228358177) (lf 8486511182484352008250) (lf 4228358177) (lf 4228358177)) (node (lf 794715) (lf 16845766704) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 7969849227131725791292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 112155823800364) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1026940568519524436) (lf 6107553867) (lf 6107553867)) (node (lf 16175145191) (lf 7010438366023221690382) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473615) (lf 131950455947308) (lf 3288473615) (lf 3288473615)) (node (lf 12282388643) (lf 8043699246124900122670) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 9372081028500401651824) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 6936723451720333836310) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 1144016568994218042) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 9298140897932261146678) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 16845586458) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 15571026104) (lf 7010555471708161441828) (lf 15571026104) (lf 15571026104))) (node (node (lf 794657) (lf 1080983766262743130) (lf 794657) (lf 794657)) (node (lf 13356277955) (lf 9371873843126332932172) (lf 13356277955) (lf 13356277955)) (node (lf 1040463) (lf 1022435875420307518) (lf 1040463) (lf 1040463)) (node (lf 3522861) (lf 120959030493246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 123151745450028) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458688525) (lf 1144046255204073556) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 87970459942926) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 981880385204600878) (lf 14027071633) (lf 14027071633)) (node (lf 101167016476820) (lf 8265123225404600696878) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556937) (lf 16845471756) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 118757322850326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684894363) (lf 1135019265209892940) (lf 12684894363) (lf 12684894363)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 1126020867820241050) (lf 1022413883442593828) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852565098911132447113276) (lf 8117450189224807006246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905424130211) (lf 1035953267681312868) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840344261) (lf 8265123241897275113548) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 15235416144) (lf 123709622460577) (lf 123709622460577)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447494) (lf 927837185984806956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 1144027563506171982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 6051252709085342334988) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1035951066443415596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 8486511200076538052698) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 5682272796012252938260) (lf 2056363) (lf 2056363))) (node (node (lf 1220755) (lf 1080963975187660854) (lf 1220755) (lf 1220755)) (node (lf 105015642841239) (lf 7896125297933001785398) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 1044959918052671508) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7969786161343779700768) (lf 958547) (lf 958547))) (node (node (lf 990895282853200020) (lf 117656804573268) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911309487) (lf 8043744288718243676218) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305051) (lf 16845684774) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 8117504237917893689392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1135007169977434156) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 9298167932724164952142) (lf 14564270279) (lf 14564270279)) (node (lf 1044962122311188646) (lf 104463000387596) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5301985295) (lf 9060384812) (lf 5301985295) (lf 5301985295)) (node (lf 131953275027600) (lf 8855256906177794457646) (lf 131953275027600) (lf 131953275027600)) (node (lf 114912858267791) (lf 9371972933313251541088) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 5903651740395191353366) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 1080963973643927606) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 1022405086678351898) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 8560172043696106668064) (lf 8389566549) (lf 8389566549))) (node (node (lf 221207) (lf 1008923973201428566) (lf 221207) (lf 221207)) (node (lf 4094107697) (lf 9298185936127558189114) (lf 4094107697) (lf 4094107697)) (node (lf 8523620431) (lf 16845832248) (lf 8523620431) (lf 8523620431)) (node (lf 3211543) (lf 107764756545596) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3260777) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 1026932871938015276) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1144034160575987796) (lf 13758980291) (lf 13758980291)) (node (lf 15638257833) (lf 5903651735997144842254) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957261) (lf 139647037456428) (lf 5435957261) (lf 5435957261)) (node (lf 12685090995) (lf 8043708253324154880046) (lf 12685090995) (lf 12685090995)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 6936804516513626652694) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 112155823800327) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 9298167919530025418806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272279) (lf 1022418281220735008) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 104464611000356) (lf 1040507) (lf 1040507))) (node (node (lf 123156108083344) (lf 1135026961925505114) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 1026932871938080844) (lf 14161600707) (lf 14161600707)) (node (lf 6510321697) (lf 1022425980218163268) (lf 6510321697) (lf 6510321697)) (node (lf 3457327) (lf 8117504248913009967172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3424627) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 138546787287084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 8486484176279750525014) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 8117360104038119899150) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 1080959577141149742) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 8486511175887282241582) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579089) (lf 1022425976594284558) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 7231844337501482516506) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832328853) (lf 113258623828046) (lf 14832328853) (lf 14832328853)) (node (lf 4228309039) (lf 8855355991966666555450) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1022431475628900388) (lf 1810525) (lf 1810525)) (node (lf 139104999932092) (lf 120957419880486) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 9298140910026889052236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823778976) (lf 15235481688) (lf 123709823778976) (lf 123709823778976)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1008901980485435436) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 8855401038958056620110) (lf 4899528773) (lf 4899528773)) (node (lf 1062975421309026468) (lf 87970325725196) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13624369291) (lf 95666437472300) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 1035953265466703916) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 8855464095949909688410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 87970862596116) (lf 7584194661) (lf 7584194661))) (node (node (lf 5838921751) (lf 1135007170716205110) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552530070) (lf 8486421108292781178934) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51132995624981) (lf 1022405086409916438) (lf 51132995624981) (lf 51132995624981)) (node (lf 974899) (lf 7010591498306157215776) (lf 974899) (lf 974899))) (node (node (lf 2214813719) (lf 123154362794068) (lf 2214813719) (lf 2214813719)) (node (lf 105015844192430) (lf 9298122885732774887482) (lf 105015844192430) (lf 105015844192430)) (node (lf 139103322218701) (lf 1022421580829409328) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 120958090969136) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 963872580610506796) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 9372026966613175435342) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 5534689832924518449166) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198697611) (lf 123151745122309) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959873587) (lf 8043618181331607306286) (lf 3959873587) (lf 3959873587)) (node (lf 936862535504150670) (lf 9298240000213807661152) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135039063399366860) (lf 8117261029244364079126) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 8412679167994082541622) (lf 32439015923739) (lf 32439015923739)) (node (lf 118761685926086) (lf 1022420479841370138) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800631) (lf 7969930276531855818784) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228046863) (lf 1135024762768031830) (lf 4228046863) (lf 4228046863)) (node (lf 11806195463340117327904) (lf 9372026955618059157562) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 8523571287) (lf 1022435875286089788) (lf 8523571287) (lf 8523571287)) (node (lf 3227941) (lf 120958896275516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3391851) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 963883575726948396) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 1135030259721961556) (lf 14698537163) (lf 14698537163)) (node (lf 15638241481) (lf 8117261024846317568014) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956877) (lf 837765197262700590) (lf 9731956877) (lf 9731956877)) (node (lf 12685041813) (lf 981880382318870574) (lf 12685041813) (lf 12685041813)) (node (lf 123709085573325) (lf 1022420478901846028) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 8117423158830949711894) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 963882479503720524) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 9371972910223507357750) (lf 8389107771) (lf 8389107771)) (node (lf 15101272217) (lf 1022425977802244128) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 8560081975002093977638) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1144026463994544204) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800657) (lf 16845930564) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408183) (lf 127556503011396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646761) (lf 3449251) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 1026938369496236076) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114897932) (lf 8486511197877514797142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 103363622961166) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 15234875406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 96767358402586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805747853) (lf 981897977390645326) (lf 10805747853) (lf 10805747853)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 51133398294605) (lf 16845668388) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114808558) (lf 101166881374256) (lf 17114808558) (lf 17114808558))) (node (node (lf 88859811120682653817520134) (lf 1135033558861054054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 8855446073854818779212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 16846127196) (lf 843875) (lf 843875)) (lf 3522881))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 1135039056553410672) (lf 100617059360931) (lf 100617059360931)) (node (lf 118211393167559) (lf 9298239989218691383372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 131404458762415) (lf 1008926169741606956) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 9298185951520720978006) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 8117450176030667472910) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 963870384741597238) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8043618185729653817398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 1022408384810631188) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 120956614574106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607393) (lf 1026933973798649934) (lf 14832607393) (lf 14832607393)) (node (lf 4228341807) (lf 981886979388637242) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057741) (lf 1130507971215212582) (lf 68725987057741) (lf 68725987057741)) (node (lf 3416479) (lf 7231979457584931782704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 918834384642424876) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 8486484171881704013902) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797105876965343236) (lf 102263641554988) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 1135039055815114796) (lf 7583703085) (lf 7583703085)) (node (lf 44535523106831) (lf 9371981937213971415130) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 104463537258516) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 918836587491065914) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655849) (lf 8265069186607118663734) (lf 3825655849) (lf 3825655849)) (node (lf 51132995510293) (lf 1022425977131155478) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 103364830920736) (lf 2056403) (lf 2056403))) (node (node (lf 4228128791) (lf 138547525812308) (lf 4228128791) (lf 4228128791)) (node (lf 1144019321196298414) (lf 9298140900131284402234) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510305367) (lf 1022438073504071728) (lf 6510305367) (lf 6510305367)) (node (lf 3178773) (lf 120958627840056) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 1135009369000722476) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1135024762163740756) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 5903633721598635327502) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 125353386082348) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 7600977388355065577518) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 9372081021903331885156) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8117288050842128351254) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 1135009369605242938) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 8412697182392592056374) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1022438072027676698) (lf 1777753) (lf 1777753)) (node (lf 1900760) (lf 120957017227296) (lf 1900760) (lf 1900760))) (node (node (lf 270361) (lf 1026940570734198874) (lf 270361) (lf 270361)) (node (lf 1441184869865881632) (lf 8265069198701746569292) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8523538511) (lf 16845865020) (lf 8523538511) (lf 8523538511)) (node (lf 3375405) (lf 8117504245614475083838) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3408241) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 1144027563506122796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1135033558256894036) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 7231844330904412749838) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 95666572001326) (lf 11879456909) (lf 11879456909)) (node (lf 12684927125) (lf 8043744282121173909550) (lf 12684927125) (lf 12684927125)) (node (lf 132506252353743) (lf 1022438071088152588) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 108861718052886) (lf 16040714415) (lf 16040714415))) (node (node (lf 981886983751221386) (lf 1026932871938015239) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 15235022880) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347516) (lf 103365233573926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773096719422698307588) (lf 1144037459580928096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681115943860034904068) (lf 8855401037858544992332) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 1022435876628267088) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 120960775323736) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 1144052852877934716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 1008919572671791182) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 7674521151578461880332) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 1135026961187029036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 9372026971011221946454) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 118756785979406) (lf 1859787) (lf 1859787))) (node (node (lf 1243006692703223812) (lf 1026920779524898870) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091751) (lf 9371783759039157452854) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 1022425976996937748) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 6789194540624220913696) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14832607373) (lf 1135020364855738446) (lf 14832607373) (lf 14832607373)) (node (lf 69823216672815) (lf 1080966172667183162) (lf 69823216672815) (lf 69823216672815)) (node (lf 12839492374438441812044) (lf 1022438072832983078) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3178761) (lf 8117450194722365145136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1008906378532012076) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 8412724217184495861838) (lf 7047159881) (lf 7047159881)) (node (lf 1071984270166999238) (lf 103363488743436) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13758505101) (lf 113258757996588) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849681) (lf 7896026214343152943150) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912858300615) (lf 8486529217773582450784) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 118757188632596) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 102263507550266) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 981884780365381686) (lf 12416639129) (lf 12416639129)) (node (lf 5973401623) (lf 1044959918186889238) (lf 5973401623) (lf 5973401623)) (node (lf 1728691) (lf 7305793446681575456800) (lf 1728691) (lf 1728691))) (node (node (lf 516129) (lf 139647037456468) (lf 516129) (lf 516129)) (node (lf 4228325425) (lf 8855446063959214129210) (lf 4228325425) (lf 4228325425)) (node (lf 6510272591) (lf 1022420481854636088) (lf 6510272591) (lf 6510272591)) (node (lf 3293461) (lf 8117423179721670639676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 963882476215304236) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1035947767908483156) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404873) (lf 7231799294908138962958) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 138547391594540) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 8265060175009817395246) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1022395190134030348) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 7010555464011580047382) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 927853682350473292) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 9371927874227233570870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691792317210438467608) (lf 1022407286104293408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15571026104) (lf 96768029491236) (lf 15571026104) (lf 15571026104))) (node (node (lf 6509830169) (lf 1135026961187028997) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 963882476215369804) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1022438074443595838) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 127556100358206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384581) (lf 3539313) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 125351037141036) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 1144052852273938516) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 90169483231246) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 14027202705) (lf 14027202705)) (node (lf 103366039732372) (lf 8855419035764380090414) (lf 103366039732372) (lf 103366039732372)) (node (lf 132505178579145) (lf 1022399588314824718) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 120956346138646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832378011) (lf 1135019265344110668) (lf 14832378011) (lf 14832378011)) (node (lf 4228341807) (lf 8265060181606887161914) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820175514) (lf 1022420480512458788) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020088509751603462204) (lf 107763280150566) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15369281699) (lf 1080989263820882020) (lf 15369281699) (lf 15369281699)) (node (lf 918844288368394372) (lf 8412697194487219961932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709823844560) (lf 16846028880) (lf 123709823844560) (lf 123709823844560)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 95663149137964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 8043744299713359953998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070778040516) (lf 7231844329804901122060) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1080987063388209196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 8855446081551400173658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 7010438369321756573716) (lf 1663147) (lf 1663147))) (node (node (lf 1253525) (lf 1135007169977434117) (lf 1253525) (lf 1253525)) (node (lf 100617327796375) (lf 8043699250522946633782) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 15234924564) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 8117360113933724549152) (lf 958515) (lf 958515))) (node (node (lf 990895282853200012) (lf 119855693643860) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866551) (lf 8265105217603160948794) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103053766861) (lf 1022418282294476848) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 114361021104176) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1144014369366392876) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 9371954909019137376334) (lf 15638012103) (lf 15638012103)) (node (lf 1071983720075411622) (lf 107761535320076) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 96216999387275) (lf 117656670355500) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026295952) (lf 9371765740242601426990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 131405666967695) (lf 8855473106447699329120) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 7010456384819777716246) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 981886982274367546) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 1144014369366638646) (lf 1515689) (lf 1515689)) (node (lf 119311441748119) (lf 1022407285701640218) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 107762877497376) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228079631) (lf 1008923973335646294) (lf 4228079631) (lf 4228079631)) (node (lf 4094107681) (lf 8855473085556978401338) (lf 4094107681) (lf 4094107681)) (node (lf 794703) (lf 1022421581634715708) (lf 794703) (lf 794703)) (node (lf 3326231) (lf 108864268189756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 1080976068271767596) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 1026943867054456916) (lf 14698520779) (lf 14698520779)) (node (lf 16175145189) (lf 7010456380421731205134) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288604689) (lf 819750798618968110) (lf 3288604689) (lf 3288604689)) (node (lf 12416606373) (lf 8265069182209072152622) (lf 12416606373) (lf 12416606373)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114734831) (lf 7010609507207108591638) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139161) (lf 112159246417996) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9371954895824997842998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384969) (lf 1022420480244023328) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 120957285662756) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 1144034161046044762) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1035940071327039564) (lf 14161633475) (lf 14161633475)) (node (lf 6510288977) (lf 1022431477776384068) (lf 6510288977) (lf 6510288977)) (node (lf 3522863) (lf 114362363281476) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3506547) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 139646433132588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 8855419057754612645974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 96766553096206) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 1135002772535476270) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 8855446057362144362542) (lf 34638441930775) (lf 34638441930775)) (node (lf 132506252353737) (lf 1022431474152505358) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 8117288053041151606810) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12684845197) (lf 113258758045774) (lf 12684845197) (lf 12684845197)) (node (lf 516151) (lf 9371864826031473524794) (lf 516151) (lf 516151)) (node (lf 53332555817045) (lf 1022438072698765348) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548160517701820) (lf 6936804530807277813808) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 9371927886321861476428) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709555343520) (lf 16846094424) (lf 123709555343520) (lf 123709555343520)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1026916379263352876) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9298122896727891165262) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 7010501415318493364236) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 95666571690028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1080989262411497516) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 9298185953719744233562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 96766955749396) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 1144014369366392837) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 828762948696850582) (lf 8855355989767643299894) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 46734814781461) (lf 1022408384944848918) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 8117396142730743578656) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 125353251864660) (lf 2214813711) (lf 2214813711)) (node (lf 1144019321196298414) (lf 9371909862027747311674) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305037) (lf 1022424879364341808) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 127555160834096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 981886979388424236) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 9372081009808703979598) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227497) (lf 5682263785514463297550) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783705509597364358) (lf 123154228576300) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840803) (lf 8264979110216524578862) (lf 3959840803) (lf 3959840803)) (node (lf 8781587041621250719886) (lf 9372026976508780085344) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 84672461881366) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 1035930177802911802) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 8855401025763917086774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 118761685926038) (lf 1022421579353014298) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986798679) (lf 8117504229121800667168) (lf 7986798679) (lf 7986798679))) (node (node (lf 188431) (lf 1135024762902249558) (lf 188431) (lf 188431)) (node (lf 1441185969646010416) (lf 9372080998813587701818) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 745559) (lf 1022438074309378108) (lf 745559) (lf 745559)) (node (lf 3260709) (lf 127555966140476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 981897974504865836) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 1144037459110920276) (lf 13893197963) (lf 13893197963)) (node (lf 15638241449) (lf 84671925010446) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715087) (lf 918829990421299246) (lf 10805715087) (lf 10805715087)) (node (lf 12013838485) (lf 1008901980485746734) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595533) (lf 1022421578413490188) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 104463671476246) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 981896877879017548) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 8855473083357955145782) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 1022431475360464928) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 96768163708966) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 8043744298613848326220) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555800609) (lf 1022435875957178438) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424567) (lf 114362497499206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1035945568885194796) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 8855446079352376918102) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 7231979438893234110478) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 837769595174993974) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 9298239972726016966702) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855378520966094717072) (lf 16845488142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 103364428267546) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894357) (lf 981897977524863054) (lf 12684894357) (lf 12684894357)) (node (lf 1040447) (lf 8265069188806141919290) (lf 1040447) (lf 1040447)) (node (lf 68725718605909) (lf 1022413883576811558) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204511707326) (lf 7010609521500759752752) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 88859811120685952419553286) (lf 1135033558995271782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 9298167931624653324364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 15571116136) (lf 1876195) (lf 1876195)) (lf 3547567))))) (node (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 9372081008709192351820) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 1026940568519524396) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 9371972927815693402198) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 107761669537806) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 981884783251111990) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 1022413882368851988) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 127553684439066) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684796045) (lf 1080977169192976462) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705583) (lf 1008908577555513402) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718556749) (lf 1022424878693253158) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 8117423173124600873008) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 927841584031383596) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 8117360102938608271372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797121270128132100) (lf 112159112134700) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703057) (lf 1144046255204073516) (lf 7583703057) (lf 7583703057)) (node (lf 5436465167) (lf 9298239996915272777818) (lf 5436465167) (lf 5436465167)) (node (lf 7315693613) (lf 7674728321559367811092) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 918836587625283642) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 8412643139197063512118) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 1022431474689376278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 7231979448788838760480) (lf 2056371) (lf 2056371))) (node (node (lf 270359) (lf 139646433132549) (lf 270359) (lf 270359)) (node (lf 4228358201) (lf 9371927876426256826426) (lf 4228358201) (lf 4228358201)) (node (lf 6510305359) (lf 11811971120) (lf 6510305359) (lf 6510305359)) (node (lf 3195157) (lf 7231979464182001549372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1144016568389681196) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1144031961552699476) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 6493929531958414721038) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 126452763508780) (lf 1140973581) (lf 1140973581)) (node (lf 1466515) (lf 918829987132964910) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 9372026979807314968678) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 8560009908611962896406) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 1135009369739460666) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 8486484158687564480566) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 1044959918455324698) (lf 53332287348821) (lf 53332287348821)) (node (lf 1900728) (lf 127554087092256) (lf 1900728) (lf 1900728))) (node (node (lf 6509830169) (lf 1026940570868416602) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 8412643151291691417676) (lf 1597507) (lf 1597507)) (node (lf 712783) (lf 882809988824203326) (lf 712783) (lf 712783)) (node (lf 3391789) (lf 114361960628286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646727) (lf 3441009) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 117653516222508) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1144040757645852756) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 8117288046444081840142) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 963865986695086126) (lf 14026940557) (lf 14026940557)) (node (lf 103366442500260) (lf 8265105211006091182126) (lf 103366442500260) (lf 103366442500260)) (node (lf 123709085573265) (lf 1044959917515800588) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762097385646) (lf 8117504223624242528278) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805797013) (lf 1035940073407561804) (lf 10805797013) (lf 10805797013)) (node (lf 2072765) (lf 918836584202731578) (lf 2072765) (lf 2072765)) (node (lf 121510733373595) (lf 16845635616) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050675216444) (lf 7231979452087373643814) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348921001831055364) (lf 1144037459715145824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907571876035) (lf 9298122895628379537484) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961569) (lf 1022438075651555408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 127558113624156) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 819750793317302316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1035941170838667342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 8117243009348296425484) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1144034160575987756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 9372081014206750490710) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 120955809267726) (lf 1859755) (lf 1859755))) (node (node (lf 10182981044251920580612) (lf 1035927978779656246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 7600977392753112088630) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 1022435872601735188) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 6936768493214165762080) (lf 974965) (lf 974965))) (node (node (lf 846764701211852940) (lf 1144027563976278094) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341879) (lf 1135009369000935482) (lf 8523341879) (lf 8523341879)) (node (lf 123709890977997) (lf 1044959919260631078) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 107763951239216) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1026920777309929516) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8486511193479468286030) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166999206) (lf 7231979437793722482700) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918813498284261508) (lf 8926167084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 8043600166933097791534) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858300559) (lf 8855464099248444571744) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 120956211920916) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 102263641767994) (lf 1677910037) (lf 1677910037)) (node (lf 1515703) (lf 1008906378532257846) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 15234940950) (lf 48934106488855) (lf 48934106488855)) (node (lf 137454121795762) (lf 7674728328156437577760) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1812127759) (lf 981902375437156438) (lf 1812127759) (lf 1812127759)) (node (lf 4228325409) (lf 9298167921729048674362) (lf 4228325409) (lf 4228325409)) (node (lf 8523620439) (lf 1022421581366280248) (lf 8523620439) (lf 8523620439)) (node (lf 3326229) (lf 8560145037491505184828) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 981896874993221676) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1080983764853276756) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 8117243010447808053262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 138547525812268) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8855355985369596788782) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 1022399588180606988) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 8117360108436166410262) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 112155823800325) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 8412724203990356328502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210304249880) (lf 1022408385615937568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056315) (lf 7010609514903689986084) (lf 2056315) (lf 2056315))) (node (node (lf 15100813465) (lf 1135026961791287386) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 981896874993287244) (lf 14161584323) (lf 14161584323)) (node (lf 6510321753) (lf 15235268670) (lf 6510321753) (lf 6510321753)) (node (lf 3408175) (lf 8117459212916736180292) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646725) (lf 3359091) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 126450682986540) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 8265123247394833252438) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 91268994875406) (lf 909411) (lf 909411))) (node (node (lf 7674638256168252850316) (lf 1035923580733145134) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366442385556) (lf 9298140893534214635566) (lf 103366442385556) (lf 103366442385556)) (node (lf 132506252353741) (lf 1022401787338113038) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 127553416003606) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094669) (lf 1144026464464650316) (lf 10403094669) (lf 10403094669)) (node (lf 516155) (lf 8412634134196832010298) (lf 516155) (lf 516155)) (node (lf 9224362949183415074970) (lf 1022424878559035428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105000063196) (lf 108862791794726) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 15369314469) (lf 1135032459349426276) (lf 15369314469) (lf 15369314469)) (node (lf 8412634141899923931268) (lf 8486484170782192386124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 1022438076188426328) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 963865983540641836) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8265105228598277226574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070778040484) (lf 7674566187574735667212) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1135030259721961516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 9298167939321234718810) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 5903651739295679725588) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 1135007170581987382) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8265060179407863906358) (lf 105015642742935) (lf 105015642742935)) (node (lf 981902380672499858) (lf 16845537300) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 96767761055776) (lf 974947) (lf 974947))) (node (node (lf 990895282450497676) (lf 119855827861588) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866543) (lf 8486466146488078221370) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 1022420481317765168) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 8117540266714912718896) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3195229) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 927843783054671916) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 8486529207877977800782) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 114358605185036) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 119855693643820) (lf 113809185431691) (lf 113809185431691)) (node (lf 131953274978448) (lf 7600896323561772761134) (lf 131953274978448) (lf 131953274978448)) (node (lf 113813078204559) (lf 9298194964217533874272) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 7231817313704694988822) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 1515673) (lf 8043744286519220420662) (lf 1515673) (lf 1515673)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 8560181050895361425440) (lf 8523800679) (lf 8523800679))) (node (node (lf 221199) (lf 1026938371845161046) (lf 221199) (lf 221199)) (node (lf 4094042145) (lf 9298194943326812946490) (lf 4094042145) (lf 4094042145)) (node (lf 1040481) (lf 1130512370738184252) (lf 1040481) (lf 1040481)) (node (lf 3178789) (lf 114361826410556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598033) (lf 3342697) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 1144026463994478636) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1035951066443415636) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 7231817309306648477710) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436088337) (lf 819750798753185838) (lf 5436088337) (lf 5436088337)) (node (lf 12416606357) (lf 8855364992568851546158) (lf 12416606357) (lf 12416606357)) (node (lf 101553901350691461298454544) (lf 1022408384273760268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 103364159832086) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 963882476215304197) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8855464076158700388406) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1022421579755667488) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 6936768496512700645414) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1080976068271833164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 1044959921273897028) (lf 6510288929) (lf 6510288929)) (node (lf 3211569) (lf 118760409858116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384601) (lf 3539315) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 981902372551442476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 9298140915524447191126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 614443) (lf 101164599672846) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 1135002772669693998) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 9298167915131978907694) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353681) (lf 1022435872199081998) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 87971265249306) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832328845) (lf 963883578881130574) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 927843783457488954) (lf 8523341879) (lf 8523341879)) (node (lf 53332555817037) (lf 1044959919126413348) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 7010591507102250238000) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 1080990363332509798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 14764761180) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1135002771930857516) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 9371909873022863589454) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 90169349013516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 100064484048940) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 1135032458745249836) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898083468) (lf 9371972930014716657754) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 101165002326036) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782161559) (lf 1144014369836744758) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552431766) (lf 9371864823832450269238) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133264076869) (lf 1022413882503069718) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 101165807632416) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 126452763508820) (lf 4228128795) (lf 4228128795)) (node (lf 139650796044470) (lf 8265123232001670463546) (lf 139650796044470) (lf 139650796044470)) (node (lf 16980386013) (lf 1022425978875985968) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 7010609525898806263864) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 1008908577555300396) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 981902372551442516) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 7010429358823966933006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927820697673220230) (lf 123151745122311) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959840787) (lf 8486340039101441851438) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074416656526) (lf 9372081019704308629600) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211047) (lf 6493974572352735019030) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 1035930177937129530) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 9298122883533751631926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 972895731106496662) (lf 1022425977399590938) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 114359947362336) (lf 7986798647) (lf 7986798647))) (node (node (lf 516119) (lf 1144031962022789206) (lf 516119) (lf 516119)) (node (lf 1441185969646010400) (lf 927853679062138956) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8523571279) (lf 1130531062436134972) (lf 8523571279) (lf 8523571279)) (node (lf 3309861) (lf 8117450202418946539582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1008919572671741996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 1035953265466703956) (lf 14698504387) (lf 14698504387)) (node (lf 16175145161) (lf 6493974567954688507918) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456911) (lf 927837189676056622) (lf 11879456911) (lf 11879456911)) (node (lf 12685090981) (lf 1080959575597416494) (lf 12685090981) (lf 12685090981)) (node (lf 114912858316945) (lf 1022425976460066828) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 7674728322658879438870) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 1008918475643289676) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 9371981917422762115126) (lf 8389107757) (lf 8389107757)) (node (lf 6241869899) (lf 1022435873407041568) (lf 6241869899) (lf 6241869899)) (node (lf 2056379) (lf 6936804525309719674918) (lf 2056379) (lf 2056379))) (node (node (lf 8338730055520019054755) (lf 1080987064931844192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 8265105227498765598796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555735073) (lf 1022438074980466758) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473719) (lf 120959567364166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 1080981565829988396) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301387) (lf 9298167937122211463254) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 7674701296663068655630) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 927841587722567734) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 9372026949020989390894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906966672) (lf 1022399588717477908) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 7674701303260138422298) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832378005) (lf 1008919575154917454) (lf 14832378005) (lf 14832378005)) (node (lf 34638576148527) (lf 8486430117691059191866) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718605901) (lf 1022420480646676518) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114808510) (lf 8117414165925346115632) (lf 17114808510) (lf 17114808510))) (node (node (lf 100617059377319) (lf 1144040758115811430) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 9371954907919625748556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 16846225512) (lf 1892579) (lf 1892579)) (lf 3195205))))) (node (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1144046255808168048) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 963883575726997582) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 5903633720499123699724) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 1035947767908483116) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 8855473100950141190230) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 108861181181966) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 981884783385329718) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8412553067204515938358) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 1022421578950361108) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 90170691190816) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832279693) (lf 1080977169327194190) (lf 14832279693) (lf 14832279693)) (node (lf 8523341883) (lf 1026922976333430842) (lf 8523341883) (lf 8523341883)) (node (lf 12839366271999406669900) (lf 1022425978204897318) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3547567) (lf 104465416306736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 963870381587218476) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 9298140911126400680014) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 96766418878476) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797121270329483268) (lf 112159246352428) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91882494582086001678942224) (lf 1144052852273938476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5302214727) (lf 9372026973210245202010) (lf 5302214727) (lf 5302214727)) (node (lf 8389501005) (lf 107762072190996) (lf 8389501005) (lf 8389501005))) (node (node (lf 963870386017198214) (lf 927843786745823290) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1405154423445192728) (lf 8855364996966898057270) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8117423164328507850784) (lf 1859795) (lf 1859795))) (node (node (lf 4228128783) (lf 139646903238740) (lf 4228128783) (lf 4228128783)) (node (lf 4228358193) (lf 8412724206189379584058) (lf 4228358193) (lf 4228358193)) (node (lf 8523620443) (lf 15235153968) (lf 8523620443) (lf 8523620443)) (node (lf 3227925) (lf 7674701321951836094524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 927853678659469356) (lf 11745452195) (lf 11745452195)) (node (lf 5302214723) (lf 1008926169741606996) (lf 5302214723) (lf 5302214723)) (node (lf 128108608659625) (lf 6936651389728249266190) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2214731791) (lf 131950321729580) (lf 2214731791) (lf 2214731791)) (node (lf 12550856883) (lf 7896125293534955274286) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 9372081023002843512934) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 87970996813846) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 1144016568860000314) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 8855419040162426601526) (lf 105015911276699) (lf 105015911276699)) (node (lf 103971162662587912732344344) (lf 15234973722) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1769656) (lf 7010510435711887654948) (lf 1769656) (lf 1769656))) (node (node (lf 270353) (lf 1035947769988956250) (lf 270353) (lf 270353)) (node (lf 4765294659) (lf 8855365009061525962828) (lf 4765294659) (lf 4765294659)) (node (lf 1040471) (lf 1022431477373730878) (lf 1040471) (lf 1040471)) (node (lf 3457325) (lf 118760007204926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3457393) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 119852807913516) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 1135039055815114836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 8560009904213916385294) (lf 1007725) (lf 1007725))) (node (node (lf 11879587985) (lf 963865986829303854) (lf 11879587985) (lf 11879587985)) (node (lf 103366442500244) (lf 8855401021365870575662) (lf 103366442500244) (lf 103366442500244)) (node (lf 132505178595473) (lf 15234859020) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 114359276273686) (lf 1974385) (lf 1974385))) (node (node (lf 10805797005) (lf 1080976069681348684) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 7896125300132025040954) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241098) (lf 1022408385884373028) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050138345532) (lf 104464745218086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11342749859) (lf 1035953267547095140) (lf 11342749859) (lf 11342749859)) (node (lf 125907840311491) (lf 9371909871923351961676) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 1044959922079203408) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 918829986595848236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 1135020364117213262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132901) (lf 82472767504396) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1026943867054456876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 8412724223781565628506) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395))) (node (node (lf 1243039678253408260) (lf 1080963975053443126) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107859607) (lf 918834385179476022) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1022438071625023508) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 7010555469509138186272) (lf 958563) (lf 958563))) (node (node (lf 990879889287708812) (lf 1144027564110495822) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341871) (lf 1144016568389894202) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218715) (lf 15235072038) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 108863462883376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 1080963973643681836) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 8855446074954330406990) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 8117423153333391573004) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 5637505031) (lf 1171471) (lf 1171471)) (node (lf 131953275027624) (lf 8412535048407959912494) (lf 131953275027624) (lf 131953275027624)) (node (lf 131405666967751) (lf 9298185957018279116896) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 127553281785876) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 1026920777310175286) (lf 12416639145) (lf 12416639145)) (node (lf 5839052823) (lf 16845553686) (lf 5839052823) (lf 5839052823)) (node (lf 8389566565) (lf 8117450185926272122912) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228079639) (lf 981902375571374166) (lf 4228079639) (lf 4228079639)) (node (lf 4228259873) (lf 9371954898024021098554) (lf 4228259873) (lf 4228259873)) (node (lf 794711) (lf 15235219512) (lf 794711) (lf 794711)) (node (lf 3162391) (lf 104466221613116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1008918473160097836) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1135026961187029076) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 82472901722126) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 139646903238700) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 927837186387722286) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 1022401787203895308) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 96767089967126) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 112159112200268) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 8855446061760190873654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1022413883174158368) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 103365099356196) (lf 1024123) (lf 1024123))) (node (node (lf 15100813457) (lf 1135026961187028999) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 1008918473160163404) (lf 13624729795) (lf 13624729795)) (node (lf 6510321745) (lf 16845881406) (lf 6510321745) (lf 6510321745)) (node (lf 3440943) (lf 108864805060676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253521) (lf 3391859) (lf 1253521) (lf 1253521)) (node (lf 91276186993368266130636814) (lf 131948912214060) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132727140365) (lf 8412697199984778100822) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 7010555459613533536270) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 1080959577006932014) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9371927869829187059758) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 1022405085873045518) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 7010483408616565243930) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684845205) (lf 1144026464598868044) (lf 12684845205) (lf 12684845205)) (node (lf 8523341883) (lf 8486421110491804434490) (lf 8523341883) (lf 8523341883)) (node (lf 1126020317460381850) (lf 1022425978070679588) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105000063164) (lf 114360350015526) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1026913085091496068) (lf 1135032458745249799) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026930679425286276) (lf 8855419052257054507084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823844512) (lf 1044959922616074328) (lf 123709823844512) (lf 123709823844512)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 981880382318559276) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 8412679181188222074958) (lf 1646665) (lf 1646665)) (node (lf 1044961022799544484) (lf 8117288045344570212364) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1144037459110920236) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 9371954915616207143002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 7010483405318030360596) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 1135007169977434119) (lf 3691192343) (lf 3691192343)) (node (lf 855785096552530086) (lf 8412634131997808754742) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972369477) (lf 1022401787874983958) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 6936804522011184791584) (lf 974931) (lf 974931))) (node (node (lf 990895282853150860) (lf 123154228576340) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551833775) (lf 8855401027962940342330) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353243) (lf 855780692867924016) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 118759067680816) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 102260219002924) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 9298239990318203011150) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 120955675049996) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198713999) (lf 119855827861548) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656582) (lf 9371981940512506298464) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980484301) (lf 7305604289999667413014) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 1008908580172857402) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 8265105215404137693238) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1022413882771505178) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 108862389141536) (lf 8523800663) (lf 8523800663))) (node (node (lf 516123) (lf 1080981567239487574) (lf 516123) (lf 516123)) (node (lf 3825606689) (lf 9371981919621785370682) (lf 3825606689) (lf 3825606689)) (node (lf 6107619407) (lf 1022431477239513148) (lf 6107619407) (lf 6107619407)) (node (lf 3195173) (lf 118759872987196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3359083) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 113255335444524) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 1080987063388209236) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 7674539167076483022862) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436219409) (lf 837765197128482862) (lf 5436219409) (lf 5436219409)) (node (lf 12685041829) (lf 9298086850338686091310) (lf 12685041829) (lf 12685041829)) (node (lf 101553901350691461164236816) (lf 1022413881831981068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 7231979443291280621590) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107389979) (lf 963882476215304199) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 9298185933928534933558) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 1022424878290599968) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 8117360117232259432486) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1026943867054456837) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1135019264605585484) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 15235317828) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 120959433146436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3252619) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 1008923970718318636) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 9371927891819419615318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7010609502809062080526) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9371954891426951331886) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609906966728) (lf 1022438071222370318) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 8117360110635189665818) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832607387) (lf 963883579015348302) (lf 14832607387) (lf 14832607387)) (node (lf 516143) (lf 7896134307331279798330) (lf 516143) (lf 516143)) (node (lf 68725987057755) (lf 15235055652) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093884496544902529086) (lf 8117396151526836600880) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 1080990363466727526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8486511192379956658252) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 15235514460) (lf 827491) (lf 827491)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1144009971319816236) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 8265123242996786741326) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 7010555458514021908492) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217707533) (lf 100064618266668) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 1144039658134208556) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 8855473103149164445786) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7969840197942238478356) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782145171) (lf 1144014369366392839) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 927841584434233398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133264076821) (lf 1022420479572934678) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 7010609512704666730528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270363) (lf 131950321729620) (lf 270363) (lf 270363)) (node (lf 139650796044462) (lf 8486484160886587736122) (lf 139650796044462) (lf 139650796044462)) (node (lf 16980353229) (lf 1022431476434206768) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 103366441533496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1026922976333217836) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1008923970718318676) (lf 15638143177) (lf 15638143177)) (node (lf 13282128667113555558440) (lf 81373390077966) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927837190414786694) (lf 123154362794028) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1499315) (lf 9297996778346138517550) (lf 1499315) (lf 1499315)) (node (lf 1071971074416623758) (lf 9371981942711529554020) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523751535) (lf 7010483406417541988374) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 9371909859828724056118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118761685827734) (lf 1022431474957811738) (lf 118761685827734) (lf 118761685827734)) (node (lf 7986667575) (lf 8117540257918819696672) (lf 7986667575) (lf 7986667575))) (node (node (lf 516111) (lf 1144031962157006934) (lf 516111) (lf 516111)) (node (lf 1441185969645944864) (lf 7896134317226884448332) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 745551) (lf 12617277500) (lf 745551) (lf 745551)) (node (lf 3162407) (lf 107764890763326) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1026933971449659436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1135032458745249876) (lf 14698504331) (lf 14698504331)) (node (lf 16175145129) (lf 6936696425724523053070) (lf 16175145129) (lf 16175145129))) (node (node (lf 14026940559) (lf 927837189810274350) (lf 14026940559) (lf 14026940559)) (node (lf 12685090965) (lf 1135002771931168814) (lf 12685090965) (lf 12685090965)) (node (lf 123709085573321) (lf 1022431474018287628) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 8117450180428713984022) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111115) (lf 1008918475777507404) (lf 14698111115) (lf 14698111115)) (node (lf 1548475) (lf 9298239977124063477814) (lf 1548475) (lf 1548475)) (node (lf 6241869851) (lf 1022438072430329888) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135030260326170720) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8412679180088710447180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 15235334214) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 118761215164496) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1135024762163740716) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9371954913417183887446) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 8117423154432903200782) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 927841587856785462) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 9372080992216517935150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 1022405086275698708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 104463939911706) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684894349) (lf 1008919575289135182) (lf 12684894349) (lf 12684894349)) (node (lf 4228341815) (lf 8855364999165921312826) (lf 4228341815) (lf 4228341815)) (node (lf 53332555767885) (lf 1130506871703568422) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204511707326) (lf 8560136023695180660784) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 127005338443943) (lf 1144040758250029158) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 5682236762817187397644) (lf 1859779) (lf 1859779)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c3a290fb0eb21d746d8865d0cbe441c1db83ad1b52373c155839e938727144e1807a982f16e42de8c1696db07cc3ac875d07362db23dbc7b70f192db61088d828fb3401c3ec43c3a072192432e90fb07862db46d486ff22120cb419a82dd1af2085c6c89043055640aa5b6c21f05ba35e23f2c75b0eb2139c27a8c2b196216f464743c3a0721d046f986490cba43ec882868507861c1c3f28d6516da060c3ad8df918ba15dc4404c5d8eb631225b6cb6d1bf2147c0bd8d148fcb1a143838df30eb61f945b68df90bb615ec2c28c8f09da2faa5b6c1891a2a14846ec803f09060fca3f2cda906aa1d643a6875d16da15c45c38c6118ba0ebc3f2909e8f231e44086885f0f51416e02d905b104d2db634287071be61d6c6fc85db11033124629857d09da2f421e1d0390e8237cc87d86ff0786062c0bf81851bf235942fa8d150bb6147c62943c3a1f640e437f91090e8237cc6f58427052e192432e8321220a0d543a6868f0dce33a401880d116da0fcc23184990ae2442c39883ef0eca0f244408de11106011c3f983c3027a177c02d84d717ff2ffc3c7510b88c6442c0c18d64a217109c09e85df0a9a135c600c82517ff21dc40a4b6d99d237ac3ac868f0eba125c6ec846d17fe2db4600836f1ff2427a884cdeb0d1e00fc01c84971bb233a42368960a07343ec34287030e021d0c075843b02a61d6411c91070eba0ab419690391b9e44241b78938a2131a44342904300f6012414a50398eb240e23dcc8770f71441e4f889f300f544163ad87591986170464d510381be01ea7fccff9077544061b78dcea1ff054c03d50fd8b7a306a87dc7210ca61d1416e8614a1f3090c1ad833ea1ef142c1e8840ca1eb03a40e8807709fd3c9e0b481771e4d0b3e16782cd2115426e3ac86e1213543ce3ac86d90ef5435639f90d4a1e3039c0e850ef82a608e4075807aa1db1fec3f650eb90d2213a835c755070241aa874c29904e5439e205862aa1cb22343f190e38ea21ddc38c833aa1c313f443f50df8eaa0da483550258eaa0db40ab90dd067a19d481250dd86da3ff286dc3f71bbd41be2fc906ea1b3037405e50d78d161c9c2b650d582320c0a869c6370ddd434626d84baa19f0d7414c83bea19b113c24950cb887201ea7f9c75d1fde0d447f982cd059e423a864d05b00b53fbe3ae8693049a093c7f747df90721f7a3c4c7890f85431e3588700a18b1b5c38350c390b619da860c6d30ef142363ae872b059a0b3c846856e8f071e0c44050bf898e1bc285ec72f21771e2443f8762a173092434a50b7a1161a52416c88f105942d62058feaa1671d3c354835d05321d9c858c3bf1077220444187f28f0b1e1441d50af81fe04a2158c23b05590abe1588071055d42b639890ab8d4e4292854c6cd0ea21ce41c58776a14f116c22b802ca14b1d443b090a38fa6427a850c40b0c66130425b828901be02ea84fc7510e6a1b143bb46238bf2188a84ec5fd0db6102c319476b8d4e1cc43b5509b872a1dea84cc3970ef5425e118822b0c2942562fe86010419424e3c488570ced216633b827110b2220c3e650918ed219dc43f888f10ad20ce3c28832905f220c417508f88be423622e802ca1171154228802ca1131a7c446878910c2421e15186eea10b213444950838bfe1804016480f90d2203a840c4c3097941fe377907d9102220c431507b9fee218283cc6bf20ef1d443bb507585461bc2839c5fb0d6618523e9d06111191e1e3c387d2a0e318843e7884d90f221327ffcfff0ced41be1fb8622a0db19dc418886910b541ae15c833aa0d3051c09050678a161502832c245054209c2831c82d20c3223c43f47d190d21f4282fc7d110d2225282ec20b0dba083a82dc85f0f214166165872d02060c6282bc3c9081d4156026822d04fa082a829c50b0ad103ee07e80fb0e594146160834aa09f0afc18c504d885e12bc27d504b8e5614e2824c03b029601ea314c5fd0c521a5279ac1d503dd3cc602783cf089e1032795cf2b1e6a10647984f2b883e10947955047885a10bc2495045889e1a52000c0090002148c1ee5043809a08bc03d504187321b841ce503f88a61a5281ec04f086601ea81dcf450dd63cf281cc75d073940de0b2816905d540d60bc817f05d51ede43e87b6a05b01348165031845640c2819c14f03a140c602681d5041d40be13e902aa05b083c00a807aa05701341168210900b21ec40250298bde17ac0e681cf204f13a403d50258e3a1582811c7570d661dba810c43d00f5407e332876910db21fc3c487e310da0cec339871e8ccb1994335871f0676407643888790fcd402e3ad900aa03701bc2ad50198dc6130227ec88f0fc513de27b807309f93fb67f6856e9f4f3e94714846d1f4d1f9644688910f121e0c43f87e50eca1c4c808501785820baa40cc82d0a0e0f6c3c488190a4940562fd86128ff31e1c3fc5013886e1d0a808c7670cd60cea807c3e7005940363ad850b201711642b350038eb6400a802c33d0e264012804c891200f220c3f25005867e19ac3b1500388b2142c2b750018ea21b3412087770cee22447ffc88310b13ff63a98157067d3fee14c86cd06f20eec3bb8ff98fe23fde447888c9feb1aa41ae87669fe715b439583509fe315fc2924fef8ada3fb6288851300593fae2fe86dd041218ca7f4c3cf08293f9e03780750569) (ReplayFast.packedGroup 6 0x37aa6d8c27d041934be49e88810e8d1ebe43d87ae920f156403d4881829e220247fc6850d1e012402784bb11fe1d044838d911a5d21be441886f0e3d36466f58de1094633ea697c7230096013c29e89771be614b46f04907809634ba47fc68f00921a1402784bb009a012c3ad87590e4a0c6c47f8d2f120e0bd46d84907809a364247fc921120e16f447f48e789a6271488b90fd0e8e1bfc32f88e722091e463c8805a91cf37cc6d487230d221a140258049009a013c6978cfb1b220a3c6f0853d04d214b4473511ba236043488fc8230f4b21f43d2511d8af6325a88bc9c50786134c87e80e501d213d42789116a237108c2a651178c0637cc6b2911719d144666da878ca22f1d6c1f985a11bb237e428e84710bb62f3a87ec6ff0e8243f40748db1222e36a2887c577221d43f63a086ff0cbe36c46d490fd00f6054488bc3b71ac94456623858517d1443e2be857b179d43f634280490d220134147804b0e4a0c6c6d88da91a5e33ec6c882f504d2235262ecc5d0b4616942d38c1c98bb317461985b718fd31762dc85bd18292afe60f85c318d916ae63b85ab185124662d685b118251f9626986490cbe27143ad87590d0a1f9438390fd157e24625b6d10f16da2fec2bc8c5896db15cc2ba8bd692331d1c88089190eb21d7462e807b01be2db41cf4c5d8aaa31725b6c6910d0a2db4147510f992a2fc42bf8c4e96db1d1c88089190eb21a3c342875d073a0c545b684e70982443c03d840718bb054462e4b6d8eb61c8c3ae8b6d0a82103c012802902c633ec0da8d4898bb1d6c5b684db0b4231746b291138ba237e262ec75b0eb232f462e8c94a21f139c03d85552217104426051018ab2305e27a807a957f27445058c170b4e278248cc7471b9e1d64392875d06ce246455f807b028e0c648804abf86ce1a443428abea1fb1a143f2870709a6197c4e2869121fa0d9c48c910f066201ec55fc0df05221d643ae910b17760de455f510b86de442a887c7590eba44065848bbb06d22d8a48cc3670eb21c943ae804b009a282c4a2831f070224623edc8790fb543f6269865f138a43f4880910ea22316840cb50fd8d0a1f9438384e709a61d046e790fd061a1c8c29d8b6ca21f1d043ad87590e4601ec81e804b13a2282c29e85b91375442643c88710e3d440619890fd8eb21d741ce8dce9aff0e741464b6d8eb61d644eb8ca9187616dc64649d793ae43f463a49d78b72170c61347e589a627144eb8747066a1f92584c36f06ea2c223f2c65f0c921d1c88486ff0eb61c8c34786850fca0aac03d903d009614f46bf47e58cbe19243a391090eba0cb481587e522022ed455f8b0906f22db2880c7590eba0e6c88047e58eb21d741cd89fb11ea24641bc87e4a21b43ac3f45109a2120cb43ac875d17762bfc1b58cc714162db45b151098eb2282c1559105866a01ea4ebc4d30cbe1bfc4eb8759220a442465e510b86d62bfa884c7590eb632a434786850b4a168c61d8c8d096e12f42aa80dd207944164e284d30cbe1d644eb8a0b0eb632a437f868f0d0a15642a8807b191a037425e85b7187543ee2bc8c0493af134c37f865f138a1d6c347868513ae15642a88d7e9b7b204c6dac87d0f31360e1cf83169aff35fc2dc85bd1376306c03d80dd097935fe4e88c7500f6170c06e84bd184d275e26986ff0cbe27143ad868f0d0a275c64a89d10b6216b46138c75097a155406e807a93af134c37f865f138a1a3c34285a713ae155462ec5b918f9275e4f0807b01ba16f425e8c30927b0544440c0e700f5134e1e189c50e421a1438187010e8a134c11c80eb127a275c03d9043009e18b444089fa982f138c2de898a927b24f44ebc03d007e37f46bc86051bb124f6075874504720a5c269807b20861a14390862d009e1cbc350874506421d643a6875d110224f44ff835906de0eec41d8762910337f46c8861d1bc11f960f98d8287872714390868507861f9444086530e061c043098745047203ac01f807b2086275c3ae8dc306ba0d6445149d78d0a1c84316804f0eba27ec4a289d706ae23324ebcdbd1afe18746da49c58d0a197438089c388761d0a4c1c0e900f522061e1875d1102370c1ae8359147d22061e1875d17622a741ab8dc28fcb0f0c6e183350e8e36c40a883b31ac9134e3a181530e890f0e1e1874709a61f940a88d648fcb134c1e187450cba197c87d91051aca22043f281831bf1220634786850e0e37ac88480e700f640f40248de1097633ec251898289a70f0c3a286490cba197c3a390fb220a1d6c34286e71b62271488588810e0e37ac88480d51386305c2a889d713b2317403d8df901ba134c610c4a519f5305e884868f0d0a305c03d903d009227a44da8de109760fdc4c14c179bd61d6c347868501ba33ec25e84a5182e30824e1c5d71bd5220637f83b71b511f963ad88810eb615ec2c087e51385442e4e283c30e8a192432e874721f644143ad86e700d201842ac8555028e05346978d150066442c88684db0b420fcc6fc8dd90a4622064408577189144363ad84131bc2305c2978c6ea2171d6c6f580d518ba37e42699039893e321620984a11bc131762ee8c8f0af6314a269cdeb0eb61a3c2d0817708c6062c6a48ce9092e02041f780a307921e646f0887d0836204c26949c587861d1c87d875b0eb232744e285590aaa32c42d18c84938b)) (q (ReplayFast.packedGroup 6 0x3eb43ba805d002a01ac4ad8d7904160e6c7038f67111a23ac46b88ed0d421cbc1ac883e911b22341ac893b03e623ea446c6cd0e9e3d9439c81f30eee279c44686a121793eb674f803f09a6017400a806b1af2082c7038fad06ea0de44694fad80ba01ac00a820b1f5a23ac47686a10e5e41841aa883e9f5b1d3c01d803d1f5a243416090610e720ba41aa83211ff623127d6d06106aa3eb2830c03b007a405a7d6cf6503e60d7c7b14f6592161cbc7d64e9f8fea017403580151af2082c703803f09a63a7c7a3c05d00d60054105803d007e247447b89f113fa0e6c4a383710bee1b2439e81f31eca3d1c1ac82450c0a437c8868620a05b1b5427184be9f5b242c48686a1107d3a7e1cc88fe9c5b091486f47658e9e1d92703c64911cd37ae36a84e30e0d371632486d10e0536361c988fe93bf1d8c83090e490e321c47d649699f9618147df495b86f20dbc46b48718c0a3e9242dc37b107d215e85d87e2909f222c3fc83ba907f1d3c85187628ef7148488d474d8a621cb228dc1f105190ee61dc87290e9a19244fc8635007e134c4f6803b007a232c6bc89150e7a0bac17487411342145c1af89428a2f1ccc35285f70eaa364415c87e30fce223c43c883f10e2181c38f851b0a2e34321dcc95b11961b5c1dc874d0c9227e41e18d79122a213c42b894306d236443f687fb112e1dea42bc2490582215c828484f8e9a19244fc8d79122a232c1e183670fea213a42bc16906a50ee64ad803d07860ee46bc891510ae25a44a183691ea1215e6bc83c310ae1fd601d803d094f0b041af82ea8773256c46586d70e9a19244fc803f09a627b40348067007600f4035806d078635e448a902d07721c1c25382e905821fd4427c9431b221fb43fd889710b51dee3bd884e90b74304427d09f1411129e6bc89150c6a1d0439e88cb0d4a00ec25389430eaa0d5c15c8d910fc61f9c4478879107e21c44d085f70e66181c38f85030a36145c39682d11d3d129e033801100ba09241478695095a02f21dcc74d0c9227e401f84d313da256c4658d79122a1cf435286d70c6a17dc01d803d07861bfc1dc82e90582250c3aa82431b221fa4434884f10b6215c3bd8a090d8a187c33b83f50882129c25b898890af43041ce43b99af224544fc863506421d043fa83b90e6626823fac36706ea1dec50443b9922a1a942fb885713be3ca414b891500d2004c02e82790d2a048422087f51286090c1ab90df104a0ee23fac73d007600e401e82c121360bac3968a0906aa140c3a886c507721fdc3fa886910f2213c42d88710c4219dc38f825105ee381a4b4c24906be414242bc2970d4a17dc01d803d0c0e20fc420888f11061f8c42b87f31b1a36444a182c105d60d541dc81a912d13646121835721bd363601c803f04f60a0434a877b1b8a38b42208a0904a21b1433b4969807e3a123f2c2990fc9256e4ad89691bd533a6344870692d323cc01f84d313da00e44d083db12d236346c8849692b70f0c479895b0e9a19244fc8635007e134c4f685f71af2245467490398532232a80ec7d10fd1277e0e489df0bea166c4b483db134136362278d8c9ed7109c4e24df3a03a1c7a6f5c06b00ba1d343248015041a23cc4fc803f1ed607cc6eccd791229364626d8d8d816226226bcc03b007a2ffe15f8bfe99d31b2439e81f320e209d23e5c88f0f952ffe19682e893a7085c6c649c5a232016a4b2c6d509c61c024aec06700d60ab24adc36706f2282447fc6d30ef5239e368862c8e9b0f0c3a690c11411209627e87f08fcb0904138474d8e9a262436a870109c616d44ef474d8b62170c4ef89b909af15443a144d38bf6194c30943c38eb21d6c1e184d309ae1d343f2882509da239a3f2c039007e1a3c24b87e512d11d3626b8039007e134c324863507861d6c3ac874d0d1e1d74350872f11fe125c4ae87e512ca248c4ad894f06de15ec852495d8e5e1a842fb89d3128e25b44d3857d06b20f6c3b48c210c0d23fe1e184d7007200f4269875b0dfe209426d895d129623fa4aec039007a1d644a588ce91ff22a42de88b491cf27344738a08904b19243ad875911fe20944e68a0911ce138c2de898891cf169c4ef48258d4618d42fb875b0eb21d343ae872f104a239a422c8691089252e6d48d7904aa33a247fc96d12b6169c4ae84e30b7a252a473c92b115a253c4d3899d13260d6c12186c5088a15f484848258e5e1a8401d803d0bee1d3439283db0b0a181c4218879110a1da41aa82ea8fcb37ac6ec846d19d1187e362861e8f1f21dc3c7805a8f3313545ff805a89af135c4e284d30cbe1a14473870707861f9447f8d2f0c9218d43a687250dce35943cc8741104a01ec0a68c848f6f016c3db81e2990b1cbc35085f705d20b9c0ef83550c121d8c610c84310f22212412c0dd055633ec3ac875d034e0e7c6e747999bd634bc6b280d50e8e37cc213813d0bbe135440a881310ee21f441287990a9a152c2938c2108220f246ec803707b6148428e8d151bf241240c380dd19d233ec03f80a2984314a46f044d7938a134c32f868511ce1c1c47f8d2f0c921b9c24f8deb1aca035461087471be604f42ef8c851bd637cc213849f0e46149c2a5882510ee205426b90391b2214f406e90fd828a01ea81cc463081e415c0128dd908da33a407180ac984337ac81c855500f603746105039a072) (ReplayFast.packedGroup 6 0x207c42351418b2e1db289fc583227b1a9c3b0509988b2426289dc5b50b662d847fa8b26a20b167c35b8772a20313dc87cc6b72187167c3b650ad8b1a159a1c7cafb071e1de434386df164e16fc2d98b47169e428628590998b22159a814ce690346393a5afc23b0cc12d6e285856f0e5a15040829068963715443a34ab1805204821c7cafb15622d6c5b0838f0b8216d42e48b47169e2c9c22c850b0ace15c42c7858d16622d7c8568b1aa03f03fc09050118a7e14e42878120a00b142c2b34ffb87b6181a7fac6df0ef13fb606e80be89731a1c25c4db1879210426c6c5c71675321636d90a0911f1d3c64248838b3640a2440c74f203d21f63a79010812b012404a487b8032441243cc4f32201199e3ad8fec8ccb199c33248778e9e401243ac7511ff5184e2fd86128c4317e431048738eb23632434c7592131187e2fc861e90cf01346d8485f8472220242ec75521f121463a78ff49093038c15a433f8eaa0cfa303c5f70c0d042e019810a83cb00d40f241e3806a078a1efc03707bd0f7601b83dc87c300dc1f040a580620292050c0310141028e01880a2814f00c4053411b8086046a0fbc04503ed07e602281f883eb01140fa410f8066043a1f1c03707c507ee02281fa821b00cc08643fb808e0fea1fec04707f90fe602383f887ff011c1ff47c591061f12420c883108120f644788489003217c40047bb90be1eea3cec85f0f39202642f88508fff21dc3ff47a790ee1e9a3fdc87710111f263fd87c8903f20f440f4811907a204242ac8692185210e4348866903721e440d483790f2210a3f7c7ef106d200e3f7880290a71fbc42a482b8fde20aa40bc7ef102d20363f7880c907320e442947d790721f5a3e0c8390f811ef641c87bc906b21f441a47fd90fa1ff2007c87b001d1efe43d87be8e3f21d438f479590e61c7a33bc85d0ced016e3ca805a8f271e4c02d478d8f1a016a3c5c78b00b50cee3aa833a867b1d5419e47618e9e1d823b4c74f0ed11d9e3a787668ac31d4c2b046098bee1822305c5f70c1544a60279128a24f01248935069809641a247fc75911fd436602490d891cf17f447350a389b6428a7a3c6b11e8d256e358895a87871d5c1e150f7809e43da860c75921814176026905ca12f17ec84b5057809e415a857c04b215d414e3ad9052a0a31d748284f3584563cd2105c04d04150836026820c841f01341074213809a084a208c04f082110560278414881f013c207440d809e1032209c04f08253fa60278fe88efb1d643be477f8eb21dfa108c04d042107be01e81ee8ad71d6c2b545698eb615a21a9c75d06a515be3ad856e8acf1d6c2b3456d8eb615b23b8c7570ee1077630081dc87ab17fc1ea40c180920302319c5fd0c65048e0258122824b012c0924129809604a2093c04b024d02fe02480be8177012405d40bd809202f2056c0390159048602581208c2b17ec30a46178bf6185a318c5fd0c6118be2fe862e8c5b17f4316462b8bfa18aa1f6c03f07d90fae01f83ea87e300fc1f843ef807e0fba1f9c03f07e50d2e3ae834a869b1d741a6434f8eba0d3a1a8c75d06a118662fd86188ee71d5c3b9476f8eae1dba3b6c7570ed912b602484aca22f1d3c88b44d38d5a134a86bc75b21ad42560269094a27319e43bc4e1d84ae094c70e4afb967644e457d8b3b0dbe1714593478183923c52007c781001d44e659d877915f7171c5b047798eb21de204ac0bb0126025434a4aa380b6042c3d2878c943b2a8c15082a314392a8e57d8299154544de20885ff07a21cb289ac72d021244ba899c68d049e093439691318a1a143c016512f8d1a44ba3bdc139006e1dea897c68b0136420a896cf231f3e0edc7c0512b832e064404580ac8c431b1431044ad81be12b4893512989560f3c2075127812a02f2892c049009a0a3a703c5fd0412381a891c5c90b8e306a890c6530e85446e2da91198b82325288bc7530ea232a2873c6d50bfa192487350e5a1ca4436027853e84d33a041348f66a0e30cc48385013a02616c42d68c1aa02730c42e18c7c8c27404c309510b823a4242882c02508b6442a872c53f0a760f4420750bd8bea241e2ab8906a177051c0a28746a1471b5422784bca123155429f5071865e01ea778c65f065e1d12760c04b009a0c7a731ce631d8206b47784fad9de63b0c0d68e649e8f1b5426d870692d317e4364873d12d1277e3978245111b0e14446496983e61882446c6cd10af1d3c4ef47e39246161449547898f121f8a3f6c5330e8d1dde39786a10ec71d3c3b146298bfa381a1dcc88d0dae0ee43a7803f09a60f0c3fa8fad10ae25a449c88c104860dbc6bc890b0e7241ac3f687fb112e427c3bb89e70d9617f4324862d1b8a2604380862b04ee12ac31449698772215c44687f5007e134c350872f1af23d1c4b48f6586ea0dbc47d49699f5a1d3c350872f0ec621fc44787e3007a00fc41f8f511eca19244b44f479f5a1d3c3b1887f111e1f8c01f84d306ce20fc7a38f659f5a3d944628d911275215e1dc87f5078635e486088569f5b0d741ac88a090af1d3c01f84d3128e27c4467891d06b21a8439788571b213d1e2fe8f468f8f21a43e34f478dae1924316827d1b89256e01c803f09da1272446c3b9007e134c1e1888d0fea17f46bc839911fe3d1c4ad8dcc9d3f07246b1488d877200fc26983c31d3e))) (q (q (ReplayFast.packedGroup 6 0x196403d504f865a413a947c50b2339472e3ae91caa51b16043988760a51749f40a3812320d24a26299928786221cb2942c31120d14a0e941928514ce15dc53852858ae6160454543b98cbe0ee403d528394d22a0c2bd8a94a50313dc28080df098109b613681f4a40310442068f31240149fe092927d82060404396527b804e008c06d81430176080c0905255828e495293cc6790d0e125a93bc6330cc1127624e867f092949d6166824d06a143d620c83c7021a43d41ee41f78c3a07da822c3ef07d61ad4822460d8c1a12141f652738d021a4c24c47b3829e036c86546fb887a140437bc6fb0dee1a5225fc80d0f6512e625c84be8faf1e4c3eb82a690070de41b5837116151e861ee88030f41270e21e89c2a4e307247a0526f89161402936c0e509fd49ae03c80750ab549a60a881d0a4cf0acc11c823b0e9549963cd80a2a4c710cc209525d8cf21a1c24c50f590061eb2267c4cf05460a848a38ff50b6628423c0c07900e213fa1efc63707bd133e8a38ff50dce172c267925d21ea3e5c21d84ff01d21e02267d1472482133a930c0e7056601d40e852418dce0aba267d14703921de4344877d1f263c5426784cd0ba6173c7cb8f990302389c7cc818302fa05ac74d9241025a04dc7678f79061a0e64834810106a149067cc817d02d63a6c77c80f301024904085507f8d3641fa92fc41f0f1d43d62e585d521ea3c5292ec0eb09fe496e03c82b2a4b30afc18b52278dba0824316448d88fe123434a47bd81b2489a3d5c1050e5901662f1855a80af015c02a805903c61ef43d5879f24af042c00280a0a4ab14d409152538d6a1852928c5270ab5493e189872ca49b1ef43cf524b8c220fba924c48307d5491e3d2810ca48b1ef43d55243879236c432283eea48347dc051523f83763afa91ecdb5014548ee04480d90179438e7fb84fd21c548e63f987f1200e3fdc87152378e520c6a91ac7550e2a21543f4889521c51c5638a871b246741dc918d009067541fe83f8760a45f08d40f7522d8e6216043b2522b81ce40ca865c03f219548a630883f2a44f02240565225816e0e7a911d22318aa15dc62552238b0215ec64852218a1614ea90fd0e11b21487651e835d1759486e6108606a4330c2c14483a09bdf376c6c4861d1bdd485e18681268c831e4c41c8640a42b14242828c50a10b1aa439887628c3f1cd484f90850c3d484e1228272a423022405d4db1885a36c2907c1d303c52e6614080dd055929fe5cc835714fd483601f8039092d482e3548766a3cb1d748f251f5858e47d2904c143024d481e06d80bea40b1b6c901c2070c651ec608587a50f61480636d8694a3ff06b473051fd86c20b043b7868106a147ee12491cca2af1cc48ab51f98d4647428fbc79d0f5147d61c8824906a547261638391239147ce3538766a3e303fc09150b386ee42ca8f7c377048246c28e4c249239245828f6c32d23c147ae0ab836d10ed47a61c9877ea3cf1a241a9487786b221da8f2c2c70e59478e36d840b0c55478615f82e6a3bf1cc43b248698dc221a28eec2c90419476e1968746a3b319ac3b451d7857e0cb417251d5819a029a8e1c393058e470c3bf51d38d421aa454d51d187b6182a8e7c35f058246668cc91b8a39b0d7c82851b986be46e28e5c2c1226641428e4c17706a50d0e1a1872c8cef1e1c33b51c7a2660d428cac6db2329471635a9014a3871a241a9817706954706044802ca37f050409051bd83e609c28ddc5f90e7a44228dcc2c1069946de127834ea36b18d43164bc7889211145e351b384860d6c86f51b181621b3c13950d58572435219ec2b9067946be0a38126842308bc10851ad80de14028d5c2c105cd46a60a18120a34f1ad41f751a58cd21d827f9c1611fe5468e1ab8243067d46863718694a33f1414292519d88a616542b6519b85821cb28ccc35104920e828cbc8910f061d82856c6a10e5e1d82593c6db08b2403420585390bc612da1c7c38f231e2c9c5b04b5b829e01ea59dc45321592c9e2e085c90b8e2d1c5938b3b0eb62d6a8cac40b096d464e322874296b711642fe850b08162d6c29c5191879a0faa8c7c6d90ef14636354835d0ec5462e3fd8814a31319148c1c62b0c6219e436e90972306082a3e9c7d30ec5461e40f8888a30b037c148518383aa18528c0c3c9081945fe3b1917da1c20cf28bdc59922a145e60cc8edaa2ef16743b6515d9e7a3cdc2518e68a27708c4105438fa27645748bb838f09be155c8bc5177a2ba44ec1c78077164e17142e48b3b16c2142c2a787790d0e45da8bcc5910bd545765a3917922ba2c9a8bcc5bf168d45762e0915c8807100c80851778a76407c2b7517587ba200c02d51738d661db28b8c43108661d0a309c6590c2545be4198794a2d31acc80a4afb812202ea1c7cafb22760e3c2a891691fea2d842e08b470a16400c29d916d81fe45ae0a28120a2d343940a28121202200a42075167847a19828b2c35f06a1458e1488293048e083a8b0c2490695457e04880c0a2bb3fd45b0515b8b1e40327fdc6a31ff545668318768a2af1aa43b451558b3617d27f8c3db0a8a14143998ff0a2930d8c1cc4d8d82361ebc3c5438f871e451c5b091491b19454e2ce8770a2a31adc3b6514f812243628a6c0910179452e26c844f096d452658d913ba2762d3a8a3c6e10ef1451630391438a4a) (ReplayFast.packedGroup 6 0x9405653d784660ad282ac30b20a94f561f5925307dd4f4e044923b0dc602ea9e8c6e315f54f3e80a81eea79b1b5438293cb8cfe12f29e4c5510a7d4f1e37184baa45310e491453c58a52174c2a543dd827e1532001c0370ffe1e3c00183dca787037457d53c1803e0fba9dfc03f01ca121c03d801f07d94e5e0729396a04308ec81040978132025c34a462581d21402257c625095e103a9dec2c300594eee36a844f27731ac434a49838286260a3ecc2b906061f6419d519b8eba466a9dbc2c3058a429a9dac15d02b2420a9d9c6b1089e428c9d8c28501ba02528cfc585233d4ebe2218472a75b0a8c8c693aba0fa1bc29d4c2a10ddd4e9e217840e85270a4c60e85bf18ed0a4e2e285bb18510a2e1498689051509ce3618272a74b191491353a38d661dca8d3d1a70931125624a84990d6a33ea9d0c2c722c14d4e06d914c80134d4c2508008a73f051418681209e6312e46d893731e621b6c25e539d87d64dcc1e584b6a73746041e49044a73336d49b65397890e02b241cc8390c7d4e56206808f08211eae08387aaa72711bc9c7c07f271d4e4603a807103a14e3e06280a2a71b0f1c9b5538b886201ea9c4c42f096210329c3d0c9104e152a9bfc0df26fd4e1637384f6a707118c1f55381810203444e2936ea6ff12c405e44bf823612fc1fe537d804e082c165872ca6f7189c107537988720fba9bbc43308214dd601483c50246149c1fc5373879210b41f55371886e156a9b7c0d108da028a9b6c0810145002640a88130ff636d4004936b88360fe29b4c23d00f54d9e0a880db03a14d9633f84c0a6c7194c3568702a6c349f4091535f886210329aec0f702450c16182872ca6b708dc81e40098012028a92fc04724bd4d66009801b00f54d5e008801900f54d56169872ca6a7106c25084d0a6a311c4051534f887603a427c5175808e0f1c8ba42d585aa1cb29a6c4e5120d023e36d862c811b02340478694a49710e4925479180661e429a5c3c70c3a0fea9a4c14723e14d1e01c80e100f54d1636f877ea68712e422784b724ba1b8c908534186de090c871510f879a0fc25b6d10f16d943ee87d8ca8a22b1ab44b24b6d96da44542c085831799443e8878b6c850b09ec1428694a49b03cc29190f4814b0294926920e84c703cc085425d84ba19ac13141f98f8207e299fc0f30272147c88fc10d223e151a99ec0ff20d1406e039901aa677008c05d5339842e074c0f2533789fe13e4358849aa04303ac8105335806e108c8645249886a4922999c5970325364e6c98d95076e36aa6c9c3b3076a364a998c09121054cbe025804d246d4cb65a98369175d4c960638cf29bcf33fc09c8d5c9bab11b406880a69ba704dc0854d759ba637542108de693a74c944e98d74a65704f409a8d0ca6530364908532781020282992c223043a359a6e9c429084a374a3dbc1d30f6d4c86990878ca647033406a8cdea4af1e3c3c6879b0f4a495a990c7a5021d342601980371a114c7e37f9166a63b03cc3bd4d578c0a355a98dc0470086348a98cc7270a75176698c8d5f0bb2357298cd3190bbe17746f653199bca176c6f151458d460f6c8a253179bae14846f853159aae14846ae53138bf617fc1f753118bf617f48b38b5f260520e641c8792a61f0c841dd530d9be237a42ef8d62a61710d41f645d98bb2356a980c03b26014c2621a80e5090e1402983c5fb0bfa0194031866093b717ec2fe89db13b218dc4ee526f81ca49ba982c20d063530562e48c14957f1dd462e8abea607358c6d783b71b4d4c0607c808b21054bfe2fd85fd25fb01dc03a8660a5f7057c0ad802ca5f30da46c892f7904a0efa97ac5b90b4e2e4a979cb910b5a2e72189c0430626393a82dd05b0a8d4bc633c868105214ba60b5900299f70f241f74313808a39b40238e8719f633e497481470a6a10c493f804b06260c3c3a28627226d4bb622c84bca5d34ba4734814319f633e497692efa4fa0482976d2e91cd2050c0228e6d008e3a1c67d8cf9062a0c4c187905925d6048a974c0451cda4ba418a830f1d020eb473a52e9808e3a1c67c92e919f649f409492eb8a6e1cb2974c0451cda4ba40238e870626076c972820ea5d308b41178e73076e39d2973c22f041d4b963138742a49f493c09052e3859a09341a5513b8c6644ec31552e18c3208dc80a4ac3899a132c56152df81c603ac24b52dd81b62bea96dc6fd0df21a5296cc4530b1a15aa846c72b21194b5e349824d049e199a408c3db10214b5639c9076a5a7114c2b352b18c523714968822d25614b4636886490e014b3e357870b86c21dba384c70b0cf21c22966c6b109da1c02965c14302454b268318560a58f463483e9086a58b0a8c6d352c3828a049a960c88710861bb2846c56f08be423295fc50b0a714af6205853887ef0fdc77152bba1da225c83b52b9841a0c5a95bc459096d4ad61ba9076a56718dc35e90868fab08cc15642a7844e033c05082a71b6a1f52958c0eb05594abe83b867106754ab6151825ea5570b1c1a550878d3e421a954c46904c14a9e8c883eb079214e2423c8451061204630384731022211a952c6bf06de48d2951c82507754a863ac929f857e1cb294ec2a307754a6e0ea820aa19b136486648419082218a94cc151252f03a40e852959fee41da949c2c502220b9a948c6b50926126c80a80e50cb6)) (q (ReplayFast.packedGroup 6 0x1e5e15c87310f2d530e16091332961423e161908ea9830f6c31a85250a8652daa5fcaef0412328aa5ec6db0c5552ee9de872ca9730afc196904f26ba0ba29fbd40727ed2206339871b06751e7e193879f01451e5e2828880801f003c3cb52218aa24882a59c429296552de1968748a96b2d2c1b88aeea85715eca1554b381a236f405154b185824592a57c4290f1d52b637184bca9572a042e28a62a9530e848e647df885208a440b479f8fbe1e7aa53c423270d52961ae8a44a94701140208274a9430d74546549fa1c24632a4ec35929371cc42bd949b0ec9220639f8880a937409443f54998c6a489a812c4fd105a0d648125497809a013c319547185421b0c9f2947124255256a39887ea04b15ec812549395120a64575549186ee46c26decdbd09a1523e0cf8f74a91b075418d548b83aa0832a44c35f27e94a768c6883b2539521e2c8816120a547a60b08e6ea3cf0b1c1c991e723d152160cf83bea53b0d7494e5483833e0ef286ec24321b952061b6833aa8ff0554a3e541185925042a3ec4590ad551ee125824700594ebe26393ae908f1ccc34e88471ff53dfe31b8f7ea8f31d5415c8d910e7e37ca374c3db0e6617dc22285790d3a211440788551ff61ba423953e586d6091419f42618d4a21143e393e504c20f5c04e849ca7cb1a94303433d86d20cf240fc36d27c91e56292881f0f2951de285872ca8eb0db419f5473905a13f481242cb859600b2a02c6e308b2502c1239404a8e3066c1df546f8dc6116434a546d82aa414aa35c3ef093951a637184b6a8cf1f1c13051b58fa2210c13886ef03e246d2a32c7e909fa1f443f88271077607c41908316a547091415092a30675518e36c862ca0db10dc1f54f758af23dd2762c75502ae15e4222906c9ccf399c0dd8ec4a8c30a8c97c545f85460efaa2ec247040a07729f2c50702ae15e422293e51ff9516e25e844110a9516623286f0a8ab1864a2a8614a8af13a41f7545588720faaa29c4d928a3113c24c523da47a1e32a27c02902c540fe358903e8c1715e4305544d86e20efaa25c07500de0ab2a24c0e3015941b68368f74a88f1aac42a544584720ab2a21c3b51c8d510607f939e9ccb39940dd8ec29c8f06940d48e46a17f1b0485f4ecb83423b2a8b7c249069d3df696b908d06a139be2b4856b0e561a4c1a84491835239ba240c48109221a527bbcf7d1eee0ecc789460b8e660f6c3058f758a0e11142b04f199f3a3dd41da8f18908f2104377460b908e182a17bc5070e6617dc1ed857905ed3da69cf812102260b9a1e5c6790d0e124a17dc3cb07e10bde2228edf1ed2158417d82f722dd50fe21b83eea87b1b0c377543b832e038c895500f8d6a40548078614a87307ac01653a187224e8240bc05b102e1342a1bc1991e2550d62c89052a84f185430b842d07921ad41f54afd95fa509c5524839885220e2204c04f081200b2a19c637198d50c6261849c907b20f4430542f851a0a2c371914ca85b051c0914afd85460a6457e5405a80a159aa15c5070ac150a607582b487a70f4c28a54278542287aa12d04b20d2150284bd0970419508e34f8260801311bc004486f8ea6141c437542181ba0ad2807c1eb201d1f761ba92d485fb091415c81f305fa09c43e887dca83f3d4412c8e30a83b0514091541b8c6a1bbaa0cc24920a1505e8af80c101260d42a0ac6cf0532090433b45098572055c2848df30679504e39c8ff709fa41dc33890dea823091c10181dca81f1ddc43f84fd1fee1cbc350917f067e1c6433890768c131a843978608a11f1cac162908f0add50362c8940aa6fb1b0c9be540ba80e4bec2b4856b0a26502622f802ca80f144422e8566a7df00ac1e893eea80b1c9c34a502789de409aa01c11103214fee9fd8762a8031b5425e4677889219dc8d853ffa4ea07ba955d1e90d124aaa9fec359048a1ddc9fdd0e121bd4fe61ac876310fe13f41b7873921be19c43e953e390fe19c49f153f79fd6489c219840ca1a70a8486953f58b223fca9f9c50b16751f263e4888aa7e31d2c2f487088fa71f4c83b4c1789e6305a9f3c63712d10ee632e83b8a38f1d748e34c858bfa321204cc68f0131465e34d9196a78b1a6c9f3400981a200229cdc42d273545d620c9174814b085c05251338eba44ca89bc04f226d4aee39c92baa75b10749e2519f8e62467a9d4c69b27594df634d93a8a6830d5c9a052f5a12a4df2979d2f525e51c563368714a7df1b6489d52d58d7e4b521eec42b07b94efe21a93be9307012c4c153ed826e098a9a5c42526951ece11e87b283ef08740fb41e38442078a921c43924854f5e07193d68c1b10f430644af886612ba9aec14126b94dee118937aa69f17a49a7520f842e483a92cc32d24b14a160809284a7d708cc0f75217828a485a8e9c69b23a5188639a862090cf08b44334849847221229e9c0d927a54a6e115929a862701041894cfb885a33ea9f4c437262546062169180a25310bc89443c38cfa0f0a82bc42d20ad3cd601e8f34a5770e0495d906a81331eac04c8162a5570e4c9555197a32e4b529dec2c527790b3e84582cf02b20d429f3c7d325a94f963f588330ac1447e09c911ea7c713f419d53e188a616542b553dfa6e618aa9eeca690d4a314c3548c590d562f3c2cf9172a467198c3359232a7b705940b680eca1ff08e487f53d987da) (q (ReplayFast.packedGroup 6 0x2ea42c795fb173d53e62d985b52be12dbe2ca900c957b581c5ca95f917522af45b794f90b522e7ab03d5f90b5e2ea2afcd607172a57e42e38bb6abf3581c5ca85c52bf158263298700ac0f2af45b793f3173e581cafd8bb6ac0f2af45b793f30b822e7a55ecabd173e16fc2e095f1abe22df25d9c4b7171310c42084abd971255444438843157a2df45d98ba90b6a57c25d9c591201a2e542e395f0957b17245db90c1228e2ecc55e82a1217d43be356865326c64484309870121de1d12b02c0e7056941f683e94d6ac07095c71b560181fe57fe0488162abfb128c7735369887a4da2afdc5bf2bf33fd45be51418d5e4502afbc2a3217d57d62978fdca8df091ca3755f385420efaaf8cff5176d57be39c92b4ab7315447fa95b884ef08b40ec827704151ede10b87b6abdb14cc39655eb9f2e3a6c2908f8cabd30ebc7d044738a86148423955e7889e136c24955e582c251f2af1c5f302fa17aa863c4db0daa431a8d0c249234118263048c212159574e35895d2abbf0d64aef549fa93e3642af0c44510a9577e803878321be19ac3b150b98eba42e28e8c73323a151be3ad946ea07f1d6c81f55dd89c65002a77c6ad29dd48364ad920cab171d6cac555db8bf6466a8fcc73323f155463989550a9cf1ac4a734ffb8e663fea3d9c0490f65163e2c795d9a2721db2aebc57b0b0a2fbaaeac6790edd4b362768499093a497422893792599574e2768706aba3130c24c51b38d5246caae0c0772b81573e94d9426ab9b0d948a955cb8ef21a1c85055c98d665352ae3c7790d0e165c8024ea78a3a3a9aae2c06f09f12c9e2858b26ab8715fc60255c180de13eaadfc6bd0dd9412e3ac872d0a82412c0a392ee88e711cc26185f2ab7b401caddc245067542fe34e90beab7317ccadbc53f085e43928bec35922fa1d92adacc210ec156ce1e483ecab63133434e86f0ab5f1afc37654ef8da253ba181c04500860c0aad6c4590add56ae343849a978b132c2668bc4ab5315e44d155a78f7a512422d84bcab4b171c63a55a38dae0a3aad0c693051d567e2c885f0ab3b1abc6f5559b89c651f40b485f0ab33102c2a0551f85720e04a8f55978cfe1a1c38155958dba18b2ac8c2e1032d1e5627687088c5f1b4431746918bee0f6c3ca42918d220a42845c6b521165644016559382820492ac8c3e70925563e3569438ab1b48cc3e9558b8bfa51da655ccab07b62fdaac4c6dd0c55561e36a9502ab0b0b048e35583ab060cea8d9c35b2366560e8708768ab031afc9e2520d8d6200fc01c94e7241955fe34d8760aafb101c1ea557ba02a4dcc8c1557984864aeaabbd27d0251465e35f9196aaeb55c48014833848a20caab9c24306b6555c870833a9cdf0d8c73754478886511aab8c40b257a55be99e8540aadb05548bf556b86c2472aab4cf350635559e84b831aaacb142c8f255638d3e1a74527509386ca1dba73bc1a91ced20ce367844321251fae0ab857b1ffa1fac876883311161da4334942aa5d34ba480652d38b2a4b4aab0c6ad2029557e39582cb08ba15baaaec3e707a95026a0394090acd556e0af845f0add22361ad82430d5222328d2c82f0f064694a15555988a64012aabc35b210955560c881970116058aaa9c0db017955462c2913c85970b24165532d86de4cb2aa7d0052a9b1a1c3bc554b81be2beaaa4c77d0ef20d043439534aa8f1df4aa2d0410ef1550e9a087c2aa831abc3b6553fa1c22172a9ec6cb2a1d54be355952ea8735354a1c42d785ae1cb2a9dc435096d54e680388811ffd54de2b381770add46f61208299237939be0b085971cdd54d6285856eaa6705848015531807a00ec175552f8d96110c91a552d8bee2fd289dc40b0db644eaa95c3792a3547be14c91eea7bf1b449ef48598bf21b240f98858aa53190c8f153df8c864f7c80a55278b8e31b2a92d4e315260a6457955239d5a3f8c2908fd6a43b540490e5521858205848cc462383e6188a38ac7510e29547e91993f8aa3b1a7c83a551b8d9a41daa8cd09f18f151ee86b947b0ad94abe0b093e0982b171c60a471f8d7e1a6c3e947158ce61c7c88490ed11264aba339c6730e29545ea8b85c90b82307aa8bcc970b7e30caa8ac35f2741544e73c81a91e4542e636b90b8aa233edc7d885211d41543e354835d0fa5543621c9312aa1710cc29f55099e863e8c1db8f98aa0f08b41565505836a39e2a81d3b31e8d54061ac94ff86ae2a52a7ec7590dc242e2a7dc161237153e622985952009496e039925aa9ef0d8c3b954f5a2e60fbaa79ce7903763b52a78c0b11cf153be3218704a9db141433254eb88a616548ce90d728f71444289947b0d294836036803f0072019c99b920ca9d31ac426d9450a9cf136c2278496a9cb0f6c5d354e385460a8450c54e1881244eaa6fc1c9077d53761b193a0a2c30e548b0432b857e044c19582e6a9b71b64315543d854250f2a6cc43707e51f2e1b5886310c221ac80387cb0ff251c240fc24306ae207aa6bc2a10d861bc2a6ac03f007a1862a2ac5fb29a950e6a1c9454a9ab466c160850d238e51540ae81eb2261534e2d48ba0877b07241b983bca9a3036c04a54cf89da1ac42c68453093153360b082492961532e36b83a0a9931e9c40a54578b0a15ec5f9486d8932515c24d466586b21d3c1b482b90e7e19944368762a98f423ca62c68b0e59) (ReplayFast.packedGroup 6 0x1a341c891ccad2b3664394969105c95a4e553835717755a46394968f82f60ba2b46c1510e8d5a2e07483b8ad13368c6b9825519c55a1640283f89b335a146cc86830cf659b49888704ad0b1d1cb4296878bd24a62b42cd990e8a1bfc98156838c6a59aab40c5fd0bfe14d4208567f9ace18146c2567d8b02160c5ec4e9fa1e23a7a427c84f0eed48de9da835090cf1ca42fe86010632219c91b4d83ac42360a6abcd571a9550cea198cc288f31a2c33d8478a4ef08dc9ad843f24ed59c630085ff2ce156d6ada86069b3734142908d9aacf735dc6d3825519cd59e62fd85fd2cef01cc0388660aceb1af4963562f8bfa17fcb17567380e60ad2b38d2fb21ad59be3758da69b271ca4140827f062d35466c98d531aa20ec46a753118bf618049f54d99865a1d146cc832d0e5259b417491db087e05ec988566d8bf61804a3b4d999b3259ae1968744acd31d1c21f8b5ea66303fc9984dad887e19826ccc5fb0c0251dc8eb4d559b5a36641db8d54accf10ec27f566587261df2b30c6810d121c0a8e5d5312395597e0739444a20710ec8814f079e0e386412a8f14a9f30de41508f869fc73d0c2eb8fe08bbf3d0c7f185df1fc14f2e1508f98a6cb19e49e5502d85320a8c477443988724e7249ac3590ecd0b2e165872c926324d44988a34926b24d48168a3a926b170449a502da01a28e42e389359fea2912498c5c50b7e172451c8a3b2a9e2912494c65d0cbe01ea492c9252cc224dc02780490aa224c481689290b8616dc4a4858f126940b625c85e30eda19e49b2492d8e6e53e2492c049009e598449b8925125a24a42e285bf12624fcc49a492d89b212e2492c945124a40b44a485c92cc224dc024804f125212e42f485e3009624b449a857d2beb3a3477581a11e8524b6027804b201a24b449885852bea3baa816d02d1282249402f80651fea24a427d84c7009e01247edce8909523f6a816d65f0092013cb308937205a17244945661809e012cb30893520ce172cb2e56638a16595ab30c04f0092598449285a70b4a252449486df089e1302b30c04f0092598425c85a51251598623185cb00be019428085a72cbf43044a4565d80ca01842ad50d18daa013c024844f21a1596e49b85811259596636c9496aca710c421d84b6ac1f192431555358d52583a9adc03d26b543a612090e8a5af16d42e48c2e96ff2dfca9a9653290e4b5ab2bc04b009e1502855c99f0e6242aab2ac987130a00b2855c967215627d296bd2d70b6a1724a998c2eaacb400c28595652ae1594ea9a8b7f25ae594c2e385b518f5594ea9a8b7f02c24b5cb1885c70b92306296bc161140a281c96b94b096ff54d45dc8b7f0b6a2eaa5bfc5912a6a2ee4b2985c916fd594ea9a8bb9201a171c5cb565185921cb2ae7c6452b9d54d6a9a9651175616cc7fa8b7eaca354d47fa8b7f0b8a572c5cb55359fea54d2b27c1612c631644a3e55358efa58c42e285b30ef21a1c0b095350ad6164463d5631930e2614b188161296141361da83af1f5d12ae217904d09f612ac34a51bf81ee46fa9c5c04f2715593622784872c970f2425d56498a1655c213ac4d90bd509be13a867104dd38b63648e2cac8f0d6c12183852c8b1b3442b56438afa44f286ac37f21a946de05d8afb236d52b622794acac8310bc20854bb8e261d8a3ecc1190fb14fee39893fa88bf1d6c345845f297553163ad94c50add531e3ad850b298e54d2b1fc5050e6e1c52b1ad35d2ad1586628885130cfe58d28d8c5971ffb0d943b84669848a46c480e8ffc88f302a424d447588f219a423a53f9ac3221fa610d551184247e296ac72f27f148c6121835b06de215e42b92d50e2648c296ad0770e1a215a1c0c38125a958f634d8762ab1b1abc8494e2d86fa38b40f9901d04e151de11b81eea7c71abc3b752958d9a433c41d87f10e1a4a5242cc24105322162837c6c720dd1c76045802c8e2f1d6ca3b47118e3a1c5c388835906de48ccac693e30ec558ee01e803b05d158e69498111245e405a2d5cc5d0b5558de2278c84ac6b117c2299438ab9f1b64ae794daa307190c8c195cfab9e18b23dbc0450f6d50561bb9414a1c30d6c42e90e10eed58ce1ab8d91104a0ef2b18c34925ad20ee8c6883b219d58be219840e90671d544195629ac52124ab16c6b109da58ae229858d092558a60c58496ac3b58747fd56278d26124ab12cf8d0c0a3d2ab11c5bf1951588606e827f2a0d587e2d98c28871b0e34a87519f86b20dbc3e9518787b655448c3919eac3b3084aa8553d86ea54f2b0dc38b232d58667fb90a8ac2f1704b0ac5c71879584e36a84b6853f0a7c86455dd88b25772158d0c729d23d1c07182b0ac23113c36a84ed0d6212dc2cd8cfb2199094633a8250ac1f09047ff5205ab32102c8ca9205023e429a8aac7372a5541ae2769154839703340e5879e90e321c47a647b181e204b43d84df38ea20ae46f9906aa81f0dbca07507da0fa44f2b06d25b2c1703ac27d560782aa2edaafdc5851ff630843b455f98c6e56faaf8c2af06ba3e02859c1c92165555e39c951eaa7f1b5c81f54f986f6543a8d2c15520c542e634d928ca0c73dd48319550976f54fcaab4bb58af646925d4c7cb26f92e7e35890b888ef194c384425184a211da5cac6d321dd2df655e8bb529f22ea4af88bb70b8e17242e08b9516fa456c5cf55f1a9f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4e33d90c28c0f0a743a28db30dfe18d443385fb06fa2d6439786a1262236ac14b891b123e0a746e68daf1aee363c3bb8de90442074c443888b108a1fe430383bf084204ec06a87930f8207d4132835f073525261ac829f161523e6341867b2d161c1a1bec37d11f235446e88d5526220a7439482e902de0614088963b0bf637344a48281225d37461af88f89b670a742fd85fd2cd21d126d5c5fd0c0208b41074d8182a243c24a4c9f314162524468872f293d35fe68c81ad19dd3556346868306fa23e443385fd06be35548188d7e9aab23e41af829d10ce5a441ce8d5495f30a743a2437d91f20d7c1be8d5115fe17ec57c872f1582527c50f4d5186ca23e265fc67b0ed927f62fe86010462083a47cc9fd10ce0a743948dab0bfa23e24fec29d0e520b942fd860113fa2a8603181ee93fb1ca41be868d13fa0d44a5287290d1a0df44fe835110ce17f414e82e520621a0c5508ac1262235fa550c29d0e520b9c172867b06ae2a9c3b9931102fa35424fec8670bfa0a7439482e520620b9cb1d86830d1a19ec07c908301222a844fe833702e21dcc1ce829515fd27f614e87292c760b9c07c908310ce17f4172903113f92a8614e87292c760b9c07c908310ce17f4172903106b227f604888670d061a349da8ac1073a0a5247cc2e505ce40c48df90ca86fb219c2fe860104ca084c47c839b1b0207cc1be89fd1b660d5c55049fd8bfa18044338265042623e41cd8d8103e627f41b28cc693fb17f4433860104ca084c47c839b1b0217ec0f98cbf27fa0df247cc7290d1a45942fe860110ce09941098dd104ca219c2fe88f903e627f49da50cb9a3e0bd46be437d96fa07cc56042fd8e7a1b241be82fc87db363cb4c8dcc853b0a741f693e90e853a7e6ac8d4d0c3a35826f5d11d18b535ee6bd8dfa9ba30e846c04d9b8bfa18049734d898a5a4e1a6b7cdd10c0a35ba1f6c29d0cf60fb4341870326221c040758239138617ec3a181531982441a6c2d0d716d935ee6c7861d1bbd23e649089ff03e623e21f6c6010bf648bc1f64d71847250a2684d31519fd33066fd8dd70c0a35da1f6c3ed19820a742fd8dfb1bae35dc30287431962054c74f4cc187da17f443386010472083c14e87290e4217ec3a185570aa244dc6fd8dd71aee363c6ef861d0c0a32fa632cd571ac10fb614e85fb1bf6375c6bb8da70c0a33041518a9e853b17ec2fe823d0e82473414e930725fe459cb3c90cb087a0fb41708c650e52061c81a85f498cb1a2c33d8497056a37a46eb8ce72cf611b452a43ed87da08f42fd86010e522b860f782ea87db08f414e92ff0bf617f48b3843d260e59e4865874105be0fb4424944a8a9b1cccafd43ed853a4c1cb3c823d25fe432c43382df05ba17ec2fe9167087a105c3a08601041e35dc1f68de91b4e342406b8df11b1e344c09c82a30f6d145e6cd8da087db0a749839679047a4bfc8658741262e31a21a5cd13263a351a14fc68d0e5248da14ec741053a4c7c14f86830d161c9c2fe804b0092013c4ff84bb0a7a263c86d89be853f17f44338601047a083c6c7829f069617ec30083ed0bfa219c11e820f265e1d042ff9379262e269cb4e43ed86961d042fd85ff26f25a5a1a5c29d0cba08f4433868d0e5219ec82482df05561dbc1d08ab3143e2bfc1a5835d15820da46d9429f90ce1a343948265053e0b7c1d0834b2d350a7e3a085fd10ce17ec2ff9379262e31940f98b32853b19748e685cb0e8217f44338601047a083c34185fb0cf617fc38395d31bd613d41f6962f0a2e4b14824829d053e15340f98d708a9b17ec2ff865d239a1a0cae983ed047a19ec38384f50bfa219c300820f0e8237acb178517258a412498b8c64853f17ec2ff865d239a1a0cae983ed047a19ec38384f50bfa219c300820f0e8237acb178517258a4124b4b429d9a1236246bd8d851b0e340c211804702721484570854d053a0a7c41352c590ce17f4025892113fe23e498c81f3137e362468d852d1b0d145e2fd865d239a1a0c11e867b0e0e13d4346912520921d0431a88670bfa0cd460b83b9220e24744fe88cf134e4b3c39e8517128d47362fe88670c0208f410791cd2d2a278c4f292c5265e5a7619a8928a65f1a0c346867b05564cbc14752c5ad2a59e411e8cbb152e0ad4962531f8bf617f421e931ead2b473434686830bfa219c300823d041e5a74b4a86ff051e037c81987411be217546b15695ad3a1d04986922b2d295a763a085fd0bf6459cb3c89c320664c32b4cc2671b4d47368e6886707414736b4c88670d1a4734b4dc8031b995a66433868d1566473456083691b9934be11e85fb0bfa459c6979694ad2f4c5c5704d71a62e2cca6b6cd7119a611b46b656958d0619ec38354a586b25292a25c68b0cf6125c6f48ce71bae4c5ca2555fb8d4257ea98bd3171a25541e3a085f4a89711b45ec532f81be1c1a6ccccd11a9e09546a54867865a5a5443393029a2f345c67681a11a61364e118820c9b0734cc69b8255199d219eb4a88671ac637041d98dae90cf3664997872910ce58ec174816f022206148978d931b05219eb4b895d2896219cb4a932f2d061a0c345868d0e5217f42ff950706a65a6c1568b9900e6038c075912f01ee047cb4c818f26ee12ec3a3855b0b220a4ab4dc23b2d3335140cf8d60aa0f4cbc3948341276a0c5c0339506ad2f) (ReplayFast.packedGroup 6 0x54c2408c8690096012402789211022263c80c845913aa16ec2d489bf27922792408c8691242204214ac04d00921a4c3438294924324845f08c5f8b8e17244bb4be1809e012c2a0850b154717042e4897a9243013c024901908b22084027804b0b8216d49e489c09043171c2e089ae9023013c02585bf0b8a275483389be90174e3c2518dbc8a2f0f1c02d880d24a20fe225fc42d2b65078e0f1924527d907e61bd836d158107de7fa918f0825014e351881080a3022439387290bf6180402980511a3205e40b38109013e33ac06485171a3901460298051011205e46b1405180a6022402880551bae07e40b3817302ea33fc6af80f10a4604343d1880507c6353c06480d719de356c0fb8d5924760f1c2978aa287c71ca42fd860127d60baa0fcc05301121c9c3948109013e07e439387290212014c2fd860107c6032425f8517a7d640d225fc1ad1a6d0f8e04f81b119d907e61f68d30813f00e430085ff1aa9014e04480511bae0f5c67380cf07c62f8498c8b5d00a636746a78d1d1b4214b40fc817d1a0a145c07890f5013e29920fccdd707ae1a2c33d849b1996368a029cbe107c64c645ae88210112030c6eb83d70bf617f488e8c5f00a60bbc6d590331a3235746b08e9f1ab214b4490405398be208467380c50112030c0298af9206633ba029cc5f17c244741f1931916ba2084044805100aa014c0618dd7190240cc6ae8d4d1d3e35641e3852d07fa12fc405800b03f1320662f88210112030c8198d1898bf2f8488e83e30e912f864108ce7019e034404480c30e52356c6cf903303a2052498882e887c72f8467380d10112356c0a8882107c52f86061882124d2339c06780c5011233bc6a781f70112447457c8e9f1ac2356468c8dd707ae1c9c2fd85fd0a8214bc490cc812622355a410cce7019e031406880891bae0f5c345867b0bfa20844908c5f0bd22d742f18d1919de353c6ac8d5f223a2be429784711d3e126c5f04c5f81a237a2490cde90e4e17a467781f70a812086393853b19ce033c06280891bae248462f8ccd199e208468c85e71a46332c6944ccf9bae17f46ae8cf51b42179c88e8af91a4637b46f7847117c133366eb83d70d1619ec24d85e71ac520862e580cf018a022402880551bae17ec2fe8ccd19de353c6ac911d15f20f1c2968e9f07fa2f84640880507b620842a34ccd9bae179c6918ccb1bed317e4908ce7018a0344341868b1a4a33cc25b8c5e999711c428e8bca98bf030c0d8914d1a7d24862fe85ff26ee1d0a1f1c0c303a10226066808907c6069466643e3819a022466b9323223a33940638ccb15f233540fb8cdd0c3a2484024933107c524866eb85fb0bfa00f44f3860519a50f8e0668089033e333a044c0d50112335c6eb922307ae24846db80c312360ea46e34089818e33e404481f7896234ca044c67b19ae07dc0b981750ee6375c02493010e4e1a2c2b38dcd0072022484180ef15f2447430085fb27d617f42a08d35093e34ac62f83e319fa34046818d0b0c0a18742978c8098bf069469443e380a201546eb85fb0a4604343d187a9100a200469e8c4918be15f41f14d3d9bae0f5c6b7934b2cfd34ae0d28d2a9a6b335c04490d883ef022466b81f721b134ce2fe85ff274d07de66b911d03ee067c6a241f78c02335c2fd93eb0112127c25880c3033e2be46eb86830d1a1ca42fe8d351a6634f49a581d3265e1874405877f06a634ec5be87c1053a0e140fb532f850202ea88ec43d22394c961e383f899af034c66b81a51a3a37340cf8d369ad3085411382231ad14c7e20d90c8a637107c8644d698bf618040f78d68929303744a45315a7321e32983cd871b364c6a962c0f30f2148de37382b4a45f13c4b3c51858d061a342fe8601045e08341079043061603ac8c24b6180962d8286dc42709a230042a34cd781a6033466b4d27827a04bc6934d87808e01146c34ddda1b63772911c0d52649412611e90489baf375c9f48dd72a1a1d0a4efc6a506b6277a908c49f0b62545a8e6c79d014147063ce938ea2cb050c0e851378bf617f427685e922ce1d1a88ec5fb0bfa1bfc5af4d9b861e366a86dcded0a5a34a2865c35b0ed1430e350872f107d2afe6fd966f1bd1246648c8abea12b1cbc35095b49a474254294852b1a4542566ed852f1a4d37460a191f09b9b012c07f871c9b6710c4b404d7f8e4e012c027853c98c7488c65a8c630ae632826aac0492381354621d855a96c303dc8414b5d8bfa17fcb204b339b6a4c9a38ec6010bfe00e438e4af9845a09fc84a4aa98102033c0504aa3893e0fe24fec07f014125261408afa92431a2c33d818b09261ef248fc0f11545246e140921091f30964907486784360bd40fa479386ea2aa21f6cd7f0332066c675437d8092013414a429d86fa0dcc433879316c60df41f6829d14664c441ae8daf1b820eb4b488d628f270a746d7867b0eda1dbc1be83ad0306358a303c6350e890fb6433837d06ce17f4300860704260fb45594607853a0df41b388670d061a3414689fd0e890df614e867b0f26181c9818dc106fa060c3b6437d90ce17ec1be8b5916c61e4c3038af90c6a1cbc14e93030bfa2d74490874702a223e45b0967514651e4e433837d123a248433d83550ede25245b146079b820df4433860716c6219c1be85fb16b20a743a393e91bae1e4c58e83db1665)) (q (ReplayFast.packedGroup 6 0x248c1c2871506aa248202ec2ff0026235c1c080179af2234a009c6730d4a118c28d80110fea0bfc47088ad1336277c495401180ba004c00880172b1d1d86368960e8d4b1a9428d88ac8e2b0914b2246a58a361a9235cc35b10ad1a964a7866d13361cbc17f88e106ba0a641bc888d109e24ac19082c12c7519ce4cf851b8ce6146c3988d7905fe234c366806b002a082c01f84d30c52242c48686a10e6a467c3fa88fa8ce7146c6bc890e8a370bfc28d88ef0d9a0e2c39c87312a1e231a28dc51b0e620bfc035801505de082c31488ed0d8a1ce41ba950f1131146e28d8731007e42a444887832aa2134c339803f09a61cc4229920d0ae226b43b04673807600f44b085930eee248c1aa90168c4300fc269862913cd146e39c873105fe0dd42e088e90d9a543c45a45199196572446043018642213a17fc5191af220444d382ff0e661cc44d883010a3626f466782c1132e58ec19088a88a370c044d38d7913620dd4034806d2af2504c35f86cb0d8a21844cb86210d7226044f589e70c92439c4b2855b0e850c061aa835720c226f217fc5191af2269c33982b7058222cc7b2830106ae23ec17f909f0fba241217fc8112b920b0449c90f912460f6c35285f7134e35e447d8739007a00ec1aa82ed06420adc0348039007e22544498891108a1f6c45d886f23a20bfc499825904a604542cb8e21244243c40cb43018a3219cc15b82c111660c044d38715118a146cabc958d127d146e6bc851b27c6243a462c8c50a3219cc15b82c1116657241808d7900ce01ac03686e70546240c15a86611362146c7bf890c918b146433982b7058222cc180806700d6231415a88fd0546240c28d8f80920722cc4d3803b007a22a41908cf491fb231430d8d79134e2414abc890e8e2b0adc16088b31af220444d386bf0d961b14482963f0e2a240c48788fd21ce2432482c2c1127e231449d4715934e1ce436586bf056e0b0445988112c7e1c542838967118a24144db4967934e1b1435f958d13e924163958d79118a2614aba89c8918b1abc3248cd50e8922ce1808d791022269c48a894316120d5cabc963f0d7e1b2c36289b91402262487389f88ce714641808811134e54c41aa851b0e720dd43fa83651286090c3399579057237cc362963f0a0e27e44dc958b139922a61ba82a31ff21f72336c03d007e1ad430c451b9af20d9448a43019af246341ae887f11161fe445983010a3619b4a6688fa8cdb58ec19084fd134e0dbca4191a28a3735e440889a7056e0b0447d836f2ae50c06459835d0d52269c39c8375293e5604a87883f16fe1b2c180851b05822af487389268a37142ca9887170d1654da180c9a70e720dd4a87866d293e0d74ac088b3231a2dfc354883f1152221c87588430a3622143ed877511760c044be897486030c040f88629299a2df245dc811134e1d4415b82c1221214144974301934e0dd439c88112c760c8418094cd127224bc491852b230d22ce454835d0d5235e44d38013002e241439c8375293e5604a87883f1266272436589c70eba0b044bc85fd0e5a439c28a451b807a00fc269851a915317044d345199af220444d3889d06ea146446587310b26228483083552b02264c46388bb21861b5c45a88c50b7a16e4b0788a9081622ca45dc9a71af2227428c88cb10221cc42c994cd1141164e39c83592a3d14664d38d79113a1ce4408875100ce00ec01f806d0ebe572466788c1114217dc39982b91176259c46386990fba22544498891101e44244378505116a22cc2c9900d114a22a427d83db098e4ebc28c8ea4917733fc4d385a70b3a22ea67fc5971169268635f86ee92cf550446546b98d2e1abc35b8961134e019c01c803f00d60ad44f586bf05461bc47c6846d1c4d18864d3803d007e572430b89970c6a256a28dc6190d6a1d7c40889a7007a00fc35c851b0c2e161431a895b12cd146e34086790ebe269c033803d007e01ac15a86b90c2e191431a895b215627d41b3851b0c41256e35f90869023256c035806900ce01b44084997807e27b42698a00932700fc46084d3118d256e4ad89a7007a00fc480899b09a6267c30b8635115a25c635f908720f61f724adc9a7007200fc4b88997120233fcae689a10e5e264c4a7895b093a267c26188ad0d7e4ea24c9c77706aa1a84397803b0072590c4c9819502c24b544954cff92e2265c2b890ad0b3a26824cec6490e85265e4cb89a692e3269c4cb887f1fee269c4808739256a269c35d86bf0d961b144cf8971133a18a432484e30e021c2433f827f097933f61ba91968b271adc01c803f08a6164c24d4cf586ca0bb2679c0431b1933be26692c099a7334c24d4ced8d2e1a8434d94d513d533ae34d876699cb06c47214cdd9dde47fc75f49a7a28e269a66bc17720053356168876e99a7113c27f49e386ae51824d3c06700d601b44d38a091ffa233cae690930b3e278c357896d140a0ad428082a3099a3e4a4d3cd79123a269c39888cf293e1fd44a34ccf86c24182666c2bf2c7526f649c95c9128526c648595c9122926b635086a911812636399914492fb00e401f94e70b5a170c4bc962d12f925d64de8039007e539c4c68975135a16c4b1689b0931b33342dc85b7131933364de85bd12e9320615f8716932f16d44cb47eba04a1fac43f91d897c31a6c8524811902235e403d4921857e) (q (ReplayFast.packedGroup 6 0xad4892486f9c1211bc76e486580c2017c0e8485789b2452c25c93d324b9213e86384db089e1b542ff85fd26ee12da41bc011218e3d1c11d84db0daa113c85184b72a06037481e87270aaa42ec29d481180221b5c8778f3483c7074c0f147f581b640ca3f1c01120b242da001c4230a3a000a3c7c257155102fe25680bf017a13fc27c80930dae4ee2336c01126d11886018931487c30f1c20c83e08c2f108401b80d502761e3228dc2e1086e1d049ea83cd05a9146600887430e8e08f45ad4319863a477418c44a78022408437f8fe687b309640524361819a4db2180c0330062380a17fc32d058e3cd4174425b84860d5ca4040b981723ca41d58f1c81730edcaf4406d861a4bba035c2c505d501a60b58169028603fc0908dd125ba024406d93a1017a40340b14067849602e404d403f802201ec87f823b0e8900f600880eb204243fc3a2403b8d5a194c30a40398022012c87e40159f8638bc2368fbc80271cc42bd9159285500463fa82ff007a00fc00888d71af2234c00988eb0c32185c356803b113223bc6c886450fd223b442186bd04b5004e3fa82ff0022235c6bc88d300721cbca4f88988023004c00887f505fe35e40364013802600ec1b5803906b2091467680690eee1d8c38987312b761fa4421899f13361b0c12d401380261fd4450401386ee004c17f829900720d7400887f5002a01ac03389390e5e213c190963b057e082c180893f0d864b1c31a946307b10c0617f83212c760afc00887f500db0e6447f40678026090414c803906ba0bfc00a806b00ce01a43bb89eb1af2082c48582710c4101a643f888b09fa1fe419d83bb056e0c84b1d4067848200e41ae86a900ce4a743b1832110fe58ec27e82b70675019e00980390e621cbc4cd401380ce0dac0094067807a00fc30b86350c321ab43368241053200e41ae86a90fea1d3c49f89230d86096c96388630e1e1e0c3e2953525521d9a009c03d007e1864356829900720d74354801300ce527c3b1890f11160afc3fc930f2c75019e01e803f0c2e18d430c86ad0e2656ec3f48d790c8a43ac487896913e9004e01e803f0c2e18d414c803906ba01a2008c7f50072004c17f803d007e23dc4a3835906d6019c23188cf05320c044f880110c2e281431a80698d86096c96388630e2656f2033c01305fe23dc034806700d601b44b6866d220e0c0414c88ce8603004c17f88f70fea251c1b5803906b20d841808ccc86c300e43fa8013128e0bfc47b93fd123900ee17f902d06c2231a01cc03b007a129c01c89430a320d5c46545198a3600e44a18d79122a01ac17f8015041623cc0098a0904e227e4a3186450c521464500451b80720bfc81c88f28a3300e417f88f305421b9c17f806700d60acc01c8d79002628244f686e700d601b428c86610db200e400987791411146601c891500d60bfc00a820b11e6004c504946313f218dc0f98f5888cf19e43bf43d9927618dc49c438b834e06e475e403985fe019c03580392b1a0aca01cc2ff071656348168365007200f41c6cf811c4e09647a5438b86ca0e2c9f188c6871700f417f88990ebe146401f82a10d325894a1e8865106e43e44528ffb11590d8617f902d05422262138c2451c5900be3579176802f1b5427192b6802735e41c68337002e0e2c150837905fe019c035802f056609c4ae486cd00261dd401e803f07363d247c183d910c2119c46083611361119e34c860528790f661c680170d9a3fdc9a0851a871b005c1c582a106f20bfc033806b005e0acc13886cd00261dd401e803f199e35e44de88a1073623ec7a48f8321521814844438b805e09c41c58ccf127d0e2e01780170d9a35e4463890f06c30d5cabc427185fe019c035802f0566005c0098a0129f21dd46bc87f50735096e01e803f29aa185c34b941a80bb11bc7c4402f8026005c1bc805d04821b3414c83612a5622543e882710716528c87482ff12ba00ec01c802f007a00fc9f183551e963a6c7c68e271b4a21d4110825b018a01fc09b900108ce028c3cd87a70f721e3c08783d926710e2e0f886291af227e40f9891486c3004c39c8dd90e6a1ce417f86af256235e4486405d80ba004c9f188ca80bb004c1b288ca802f004c17f88f3002e4f8c00982ff06ca23ca00bc05d05fe004c47988ef0d7e22641c5836111ae55e400b438b85fe226447786bf00ba00ec01e8921202e234cabc88d680bb0bfc01d803d06aa405c46b83571131004e6bc805d1022004c1c687e3113a0a841c548118e621cbc336899a8fc7004c1c6829b0482017434d86bf007200fc1c58379231a0d749d4883f110e130c486927923690e2e02e80130d361afc01c803f21520e2c44a9197108615c4a1886f0871b004c35f82ff11c2234c44c87310e720e3228dc2ff113242a444e405d8a360de402e80131af20b04830963b06aa0c843f18731120222a445647e380261afc9e2929d1139146e02e80130d360bfc46d88e10e6255442c2887f1fee0dec852907911da1cdc2fe88e50b821724474956511b9017617f851b11b62384aa8887f1fee017228dc0130a36204449587e311f61cc4b0d481180261c5634d86a48a37004c34d851b0d4b0d64339451b8a361f8c1bc80131256554443f8ff7110e210c398869b214a41e455e8737125e0a849be90bf0c6a478c4934673870a1c5228dc0130d36) (ReplayFast.packedGroup 6 0x2a7c1ac836f0eca21fc7fb909f153249641048a1b0d9a09148714ea5909a2a747528a850af629aa75fd2591e6a2ffa752c571109a2a747528a510b0a29aa752c26f153e55642e38a789c9b16d45474e2f858607ba712d09f153128b65168e25153609bc54f8e2f29f6388a717c26f153e28fcac68a9d1c5a164a712ca2d109a2a741378a9f0e720dd483c88911c4a28fca7d91b9150a05544828a6a9c4b38b4aef484dab9a1f3e547866984de16d454f458fa92a24d2137d18f15321dd472690c1228e1df47fa8a8f1536286c1b38a5f1c4a0a842c78a3f072628b4058873d03e609bc3e7884d20de38bc53c458f85420914a4886690f9a2a1480387830b1e56ec69b8a9c867f09141c2833e9d3f0afc19691d72c6a47b222ec45d08bd38967128a3f06b2573454e4e259186333454288c31c4a140c49f4e4da182133c54d4e2f953e3fd452f8e2f0b7e2a12717d5cb153d38b63988a6a9c4b0b041af91611436389454e915327c62a3c54d82af0ee247f40e482a102d63c52712c8c31c4a05544f885bb14f13896461893f05820d7c49185bb14f2472c2868a6b07263da43988e251a7a2942712c5a9151e166c2a887790e8617ac257853e9c4717045424e218b8e521c53c4e178056009c28a46238d92188a707c1df06420b92706c69d099a1bd2704c3db228647e2701c6bf04860a8c1b78357268234fc91a886128b137ce1ba873906b20ae446e923310fe24d26f7c07723593766773846d1c1d374e11b823d05d112ee27382ab016e12ec3834dcd8d5641d26e3c6432ac137161e683ee9b6f03c46e94dab8062033c8644da582661074296854a9b471a74421945910a93686068936c9b3f142c801811f2c911e869b7846d0f412b3615182991599367602681d5139136362fd872c9af30afc1724d6f829a4dc26b0c1752019357e11982e49aaf19143a24d558c92371496894970e8a1d0c6a6c43b02a600f26a2c3630b4134fe12186bf0546550ca114d3d888a590c2be92c89a6f1c4cb1e48fb86b223ea69ac22b29153356100864d11cd116e11d822d11cd081e36d9497213a102c8f182070462047c4c9845b232a130421e80df221601ea08fd1e3213a08c4103840b0db6525c66a85392b32047c0a389691a0a130247dc69b0ece221c43f888b0fa213f43fc88fa9a670dcca6f425d8ea6578201ac031006a0a8c12e4d2f81ca13ea695d5c10bd921f61ac836f20ee224480387830eca1c4c43e492b898e24aa49fc35f127d34961b592a28c27184c8c84d1dab424f1a554c653222901b60a2806c938b033c10c89c51551342e90787bb0f52042a008c01123092d860088b609a0b0044881429f80220a7a681c0111a5d34060089670925300444944cff8022531a22fc01108bd33d6008938a859700441654ced80223fca66ac01124092e560088b94999f00448774ccd8022522260bc01129c12ed6008908a96b70044ac24b0980223df255ec01128112826008955e940b0044ab54a01802251ea4fcc01128a927d600894ea93e30044a6149ed80225032204c011081127ae008900e93cf0044a1d49df8022409a4e6c01128092726008940a938f004484749bd80224fd24dcc011182d260e0088982859f004416749b780224eda4d8c011277926b6008934c934f004497d49a3802240824cfc0112521266e008908c932f00448e34993802244c24c4c01122652616008912a9303004489a497d802244ba4bcc011217925d60089070920f0044483493d802224f242fc01110bd21e6008887892db00447f749698022429a4b3c0112105199e008866692cb004482148838022220a016c011005901ee008807a929f05944a7496192c201747c8846d1f150176238805c92c33894711846b1c4125762368e0c929f05a44a780e701d2036c8f6894321820e841ce8349202e0a3c79a94ef2061253e860801102d247b44a1894f073a405c8d5823520661d0c2f489070e02007435681ee929f00444a78929066a5a324a7d1ed1286194c00e9477202e1de41ce45178832145a4a3ce2b04aa3d3a4a1c6d3299524fe008829f233524ee3ac872c92731c9c3919576882b14442858414841b1b8436c820c926740a40dc81a71d8d24be368918292571a9c83e48cf808e233a408c8112535249e16091ca8cd30e0c33447b78e565092335c0350f6d16ae2e585aa84a319ac1284923804e58e2476c69911d924863ae91a0923b1a8496a49158d52432a487c7752421243621e913692171804b2849058e622ed2305c6a30c15042e096810a92071064992406788b6019a480c0dd265d23f6286957c91f70e0ca3842f78ea60bda284c7550a1119de3a986768d231ccc34848f78d624b32479c35f2a4123be3a9941491db1af486948eb8daa4eca474d3132089239635693de91c31a7c95646e98ea61ba246ec37528250266345809891b700dc8ba48d786ae4be2469c011087e08ec49e410b81e2042a0a0c0f90282048c8df817102de40349d08162861f0c3c8b548cf81aa4c7a465c46d06c1231e4638f29037e39a2463c1ab118b06a474048c1a7f244f218bc31f062e040ca0e48bb9dd606b474648b583363932459c363274522b645685770ae6268a456c9950b02274225dc6790cfe12ea452c9e50b66263a450c52301e204b487a489d80be006405648999c2e3cec2368f2e911b)))) (q (q (ReplayFast.packedGroup 6 0x2ef28a1c3f323220b646c64fe585be1d12731cb6d1c973f847cc86eb1fc933967318ce503360664725489d81c6227401f513d9f323a6c2918f8ca26f00348978e5b03423aea89ac43b0a0144ce39682d10e8944c6150827294a33f849e58a50a25f066c0cc8e4ea16f3b3477b81ad1ce13eb606e803e9c8b3b34a1b8ef6916b391477c4115a16e045445a8faca257194403d503ba0763c524c2c34113094456395831aa217116422785a0a20f1274939844f086e23a41e484b69d6f069475b50cb873243fc5ff82bf03d6432a881c08b015942ae21b94d920da4644aed90aaa1ff0d7c1cc8bff057e55a287ed3e921d5115624e802508aa469a877c2a325053b8654d828901d93ac60218ee087170e2c75850eb8cf61a2c24943ab87563c32717c67b0d16126a176c2e71c5e0bb24b3c7290e4e259a874c9b105cd434e07b9592a19721a498250bd85860ba285bc1151d7142aea038cdc824b051c09250a783aa0832851d01b24d1423eb338496a11b051c8464bf584762a725e2cbc518562f142638bf4a11b1d649b044318862104a7ced35926ae058a370c6e1051d3d7637091629da33b447ce82f91eb93bf6a7184cb204139f677e81b51cf9422e3cd938e9d7b04d49624e5580463952702c033006e00c47024eb58f0250a2758cf0f037a3af266ec025289d31966328d9906a5069e0d38cdc9cab009c0b14e518d02589a4b3c10912cd339672a81a11d69115e25e84b908ae104266eccdd19ca39440dc8eb08b171eb43f7858aa1130094208508381b6459283ed1f11df141d678a8e7303423b3a722cf1503323b3a1c5c38b034a3912499c9331d023ca40d08edaa0e303440628e889c7b00cc9904e3581aa38f24fece3513fa3a22721cdd5014201fc7424a9d80922a72720d3570159069e6728e43034e068c720506f86fe2aca833cf151f020ecc7bc5061846608e4176505986661d22822d2a12a8d410e2af858695871e84561503d9d1206847734e938092036403d4e3d818e3a2271cce931c7a38e27c4c23304720ba2765c4351f110e2e1c58eca8a131cfc28446f58392235a379c1cd039e01ea331c6f50cc61bca81ccf791e2a0eb47c3502d85460a8450b4f8981ca3e22669ccd30a0140a633e868f0931409e3bb872f2435408615182a1142140661508a0e9d230a5c7484e959e023cf40cc8ee69d2344b471dc3b507623c72561ce3b1d2a06847484a518dce2b0c5288acaa01f076c81882ea9f1701347c54ff984aa029a7f9c25506a5046e078811a84df0a8c1374fef84ae30727e1ceed03423a3a7c8c25713f93e2e4d8802d03aa0baa749c1a1034e3a4a44dc2a30542226a7c4d357272d3e0e023931a9c4b037c712412581fe04927bfc289253538f60d18e3c9efb039428046178f4a185a7b2c6b12bcd3d7e752879a9eb305449b84f3b88c61682796c5a92c3d3c165d2836916953bc6235924c9ddf10849c04edda5120482759cf5f04323de2246c48d01593a9611494ae9ca708b41054e49858e2622721ceb31dde06847294ce599ca06cc0ce81af1c85339666e819b033239223d0c19f001b00340da8ce4801b39440dd8eb0800b1dec2908005001a1e82741c46f08da3a0a665c4710a3a332c08c8b0e9c9b39347528e3708d638ca752c46d08de3f5a70ece1d2bb139667398ef9035a3b3a726cfd31c6a11c47f04e1d830644e43b74947894a1284743438d871a38744a3478984860d5c6c8878911c138b6aea877e9c4b10d42804e2386b6090c35494bb0675284e1518a129c4315442f94d058bfa4a7a40ac5ef0bd6204e0a780e90cd91ae612186b88fff1aa4b2347fb809234121fdc3c70ff61ffc1ef83fa800311ac21080d109a2205440987ff1b6a00049a84e158b4214541e98187079a125a62ec0210175307601992568867013c21990488dff03ac37f843d09f530563088f34841f05442ad41db83b6083a08ac1151f5a06640d08e58964f3cb42388e14950b1dd454f8a84954713145304a85950a2a0a54fca9f0b4e16b453a4a9f951a168c5404a3f899a28fa54ec0dd00f5297e4b68a5f18fe16ec64b431d8096013418e4a9b809a08c403d4a998a660c6a547c4bf2a760fca40cc73310323dd2542c5b914ed29e627284df00f529ae33f86790092013c2604a5f8b82549a528caf3098e2b4a51fc4c714b928b612c860506a5286e77c8f010dd63c124b6c5b50b5e16a463b4919837a3aea461c5d70baa3f7a43bd50b0e850df6340867906f9213e3c98ac0909b16cc2d78c1c906f16d460a482f95460a4a2d5cc5d123216ac64b46418c0a10943204287850e12b434a47cf86c6454a1a9c26f153e0d4c7114669906e213cac343538cd22a3c1a98a3f04de388454f435384de2a7c72687cf066e0d4c137839f073a1b5c1378a9f118656347038ef123b62a7454c89070e6a1b1453582ab10fa1614ae98a508f9f573454e8a9b23a609bc54f87cf14f21cdc35f8e2d233d1f3e54d87cf112220bc44a884304de2a7c4268a9d22f6135c52886350d3a56bc2638a5f22b62a140ab8f7514d521363e788910f06401c1a9836723a647ac49a8877150a15c4a3647cf84de2a7c1a983670b8e29e42e085c9150a297c5938e2486a7230c3e7884d147e28b41638353150a09bc2e08a9e86a716440b0896d06a521364268a9d14d61cc47528a2d04de) (ReplayFast.packedGroup 6 0x1554162811485af479497742c585ae4bba08ac11502d245449b388bb21de396208ac09921fa154c22a9029031e1eac0b18341068614cc05c91b51e29026677986e70aa60264936900d1efa11fc98488fd015205cc0728555252e1d14162804902290b1603d89b11ba5045602588ad022902667798555252e1b9c04c84f7201a399a04cc0991fea13748068ee70aaa4a5c0c785530e8a2a6c162815d06860d141a08533285e02ec49942c589ba1d1477392971f3a337411b8eb9287e19f43d582e9057e058c99e8347012224ca04cc6e71d621b9c7098555252e063c4cf80990589267e773818f06860d042998932858b267c16291790ef10b162aa9297031e154c162499f8aaa4a5c0c78e550e8a154c37384ff00be384c162899f28ee0ba45ff933d068e24ca162ccdd0e8a4de49258d57081e0ba45ff82c50f6d3bce2a986e722a2140427b80df0df50b2e2aa82ca83f30ddc0fc42cb80964bbc29982ca95bf1d642aa92ef0a664a82248c4911e1d2b0e5618adb15be15dc56c4eb1a01a556427b4d179a2e3e624a5c0471d610b8e342868f09810b6629982e305b21cb46fc894b250519f633e868f09353b9e9f48e2e9d73196c3a248ad915a26644f0857b13813ade21b939c8df71d5c3a291730eda454433c867b0cfe1a0425e84c10df6102cb3b4e6796da542271dc0b92071384e06f96669c2312e43a68d6f8d161a0c25e43438eba0d0a672c57319512ece546857314e52c9e7ec8fd31f192b0e56185730b022bb2561cae90af62bd254fd45124ba19f48834a85a2e610dc8cb94d894db2a1454f8a96934341e483d89a0913317fc2fe868b0d062eca43dc87b1131236e33c8681051921ee7098b268c330a841518a148a37094c12b8e1084274a6c10982c305c90d1e1a3839c801b3fd400642d585aa067c0d28eb885ab3bcc0d88ec284df09bc77a81b11d8d09be0cf91ca801b1b9c8ee800d04de061c3ac800d0ef21a0c137818502f248ec34386e702da48cc561856b211e0b54748426f8ef20034373826f10f63f3c00687790d061d640be814d031205c49ae86890cf2451c8c78e95087e1d042ad80fb0b2252c4aa39045057e475c28a831b0056425c79a426f801a1de4341875911b618640b7826f22f2146c748426f801a18649ae88db02de451c8af8fc30ef219e40b7876d228e1df48c786e70e8a59ac85582e1208240540b090751cce09bc50e902d071a45d431b857b14d92b0e006935d029a17c42ad843f2359186646d800d26ba1de434186870cf205343ac86e70ad6064c30c8499237210ec27782d51fca2a6c16c835f0636551a30cc8db0ef200343ac81930cf2463c3738ac3029a10fc8a1855b0be20b8c30c84fa9587236c0068fe50325236e00681650ef200349ae86830d0e1a240a687590dce15ac7ac934f22c6155c0e782d50e8a2a6ca589045222a551a43dc1870b3635bc8ff47a182de3a42006c00d028e1d643bc81230d0649f2152c7bd10f602b20fbc1a9034a393a006d1d303ee42348c786e71fea48ec2188e3b0876039477384ff0ab241d43738ff501ca13ec243846309fe48ec8a382a51136277c10a800d02e6510c911400d822a2b0c3d0800d19ca04d475b852311b538ee7fa908d247607dc89b91ad02e61d0471d4ee789163f3a0fbc6e7211a03849348ee703ed251e4a38fda9dcf451c78041f7a11a03840b391471fea481c934855703ee17a477392111cb1491606580d71ce548ce80d80e50be13f0e3a08e909ccf3f0c73352239d8e06ec734521b9ce606fc7c352058876582a87fc2870129432e06780d11f2542363ac86e71fea1de43448683211a47b4aa3919b05820d443d590cb23fe0f3490250cb8ef21a0c3ac908d23da432caa3868905820d443d5901723360ccc3a0867921fe4f3c015920582c2145287fc741086e4644a6c93550c29432e84691ed2356551a846c7790d0642347fa87590dce432c8ff90ff05af0cb416b8bfea1ff1df41af954485af0b5c1e69204a197451c1af877d21960cb41cc50cb8e8a10fc1af87790d0619e48a3877d231e411487f90cb23224b82908c9472041483634d93ab2c7948169258744a3ff1a1c33c9179092e178c84751f982ee44da847d01b2ccd3d66343867923d6406c7ac908ea3d717942f4925ca3bb451c15751d9888a004a8e9d14724813f3e2f184f6884b109420f8fce9d3b04d409d8e9ca3a3286c0cf903aa397069475d46198c3259da780c5590aae3c0280ed01d2425471e21d849ca37335bc80d96670939384e237846b1c25391e7238f22a36b3b3c0d18f86a35b40ec7e190750dd640f28d3cd8d287d46860a9855aa25b031c0668e009c7744b471d9074a33f4fbc28a503da07a3cf2879c3cd0a290b5607d82d50a2a0ccc00f89069ebb43cc4348f5c9fa71bac7e95197893a1adc8b9849908a20fba8c3c44f278d46168c28f9a9a2f0edc7a149818e521c9c4c043ed87da345a8c2cf5b0c3a3e3a8c1c6eb1f9545e633c95aaa2eb3d0c7cc83b51f71458e1078e1d087e398e2d08e62a2b70ecc7d1515980c600fa780c03f00c60aca773ce891e0206b477348bb91763c0a833c2811fd93a4674890669ddb038c01f4e95a076286c0cc8e95116a1bac7764eaf833a3bd476381af1e5106760ce8eff03463aea0cec19d22f13aa674d8eaf0dd63aa28a2cbcd0b7e)) (q (ReplayFast.packedGroup 6 0x2ff41fdc5c117d10f7e7f380e722b25812180c30107be024c6c0803d07f605cc0bb8a9f201a2db47a181ab1f910fee0498d8104de0c0480183df0dce024c01e8535055e1b8c25b844f0b422db422f43df807a0c040498d810dce0abc14084b90a6a07da18ec45d04d50c06180850b0eb6024c6c0955b21b207dc6aa88c6860300f40498d81060216848e983de86030c04aac8301063a024c01e8d81228e0f7e13495168603024c1ef804901ba0c021efc18302ee07dc0a383fa863b490404943018aaa154c01f42cb88a251aa135c50b2a6d09a67f185cf0ba23cf2133c50b08a654da0f1c27905061a52069c555133d00f637380931fce00f494c809303ee03ac21d8049007d00f6049843b028e012c01e4099ac521682049c0990126060c06981771a8e358c0cc8d2c81a7024c0f18abf0132060c373843b1bae00dc9f486830d16149c6d981892502118c6d38dfb1ac6344c6ef80d31ad2109409a83de83c702640bb86e70132024c97f843f2cf22a6c2fd868324ee1d040c4818b1b5e363c6bb8d471a2659ec0f140938132060c04941b984d2099c1358e6c836706f40df8e4e81db02e407681af0366393a076ce5b03723aea05cce811db606b477f40b387f644da049c09902ee0c0413780990a66024c3a08555016616843ab8d49017102d64b494688167012c3ad871714124bba049c093060210fc04c86e702ee02cc3308e5505ae14cc2aa8d0525dd02ce18080991caa08c40bb855505ae352492c92ee81270c0432d8555013205dc04987fb07f60c042aa865b01261fec0fb4093813205dc0c586b50602191432d87410aaa10fc37380b504de012c299853500f628040768adf05ae14cc2aa8d4925de0b2c48580b301261b9418e40b58132062c35a83010cb6155421f844f092e0f9c72a804b0a6a01ec25b84b9016a1a1416543fb85ae3582180c099030615542a980990dce3954299853508fe40ec3fe81890dce40ec937846309060c047958e191e8a3cdc7998e6909520fec8454301a0761fec10a86e71c26127c79583011c323a647a28f151e6e3ccc06783fb0a2e1e6c09b8f1d014e08d478347fda26a13dc06f82e322650f7e023878d00b61ff440683de8a2f011c28b447f8dce396472a85351a2a44d427b80df05c611fc3a24cd799ae168268ac6e70aa6026472c926f1caa14d40c4852708c612242418de11a2a37f47028da9035206ac7398e631f0d37f66fe81a903563a3c7318fca9c0b10947024d15826a3a7468a847e9c0b089c06980471c0a497c3c5878d0f3620143fe83df1c660a8c8ea4de19bc206a40d58e871f82398e70980df096643fa1efc3c707be0ff272cc09902ee474272ac09902ee09ba504d55b141109c615082709c0732fc4058df6817302e422a4d619a92231a6aac1471a9349f476e480b9a022db218bc72b062d1bee20d880a823f047cab842138b221bea108c2110425345e0678ff899ff1a84813484d8b6a213240cc579103133766b0900298c71abc6aa44bb8dae12ea5d9c69d1c052046026881095870de494a492386be248a528c359281d046e096811a94031144aae49f98aa24afa4fac14321e12736b318cfe8fc708ac853431d863a1f8a239c51f08e526de1af89f8933f10ec01e46778d9e19da310c0cd0c41202e068880a90b30dc442c48fd8eb628023c0c75b13e91bee3ad89cc859f1a4c167445f9e0606dc7e444559f0e06dc77c42d79aca067c6a4419b9d1a3d0c0cd8f02822b06a40d58e7e815339940d581a51db102662aa855301321d041b280a9157e392c08a900d1cc622b416b817f02e602ac4ba845525de3a5216bc0a906ca02643a08115201a2a7c731411581321d040548abf022a0b4438b420da3063f1208ac0990e8202a416b80a901321d041b28e6324ba1de404c87410152045472540a986ca02643a085550aa61b9c10680e51efa49b44b2900d23c6115422f8df7115a318c0c28173015235ec29a896688ab11546fc445f813208342aa929708fe05cc137420d8dce3ac41b2820d1dce0b665b68df6841b155494b80990dce0b647fa84f71c261e0416f80990eb211fcafa80991fea0d943a08553031e267c72a8cdd0ef2451c8c7820d1586103c63182a123090b6604c82df05b20d942aa92970132154c22f875d1bf22db40c784dd06663e7222fc3650aaa4a5c04c847f0cfa117c5b6467d9e860694775447f8aaa57b418492ee88bf15541b2855305b2137404c8455915a0d1e199807a85b3155494b86e71c260b646b291132a2d0b6604c8741226614cc0fbc1f724450b5e0bf817323a10456a8b85cf0b6a2ecc1518f92813302640b790530132061404c817b2606045404c817b02de09ba08ac09906ca0b6204cc11502e604540bf9053068e399c1a3811502fe02642aa86e70eae32fc3b687bd0cf21bec3bc91370a660b5c94592f103f239f477e8490868f414c08a817f01320d1c13785352686036425c4347a2a248eca84928305463c540d48e72822b04541a2c50b0ace598ca03845e822b045404c836516da0d147d1834702d2345a1a3c18f26ce12e429a88ba868b026408a836516da0d1c5b68df91cc615543738345031e14cc0e893672cf249f4945924f051629421a3c1692a110d160c7936711750d0e25c8e11097a013c4db42c5aa2e16d47964115aab2026424e902921fa) (q (ReplayFast.packedGroup 6 0x337a05fc0df017d12365d5836f197511fe072848c88a3106c2108fcc86731b54260431d886e471a059d1191979026605987272cae0262069c99913b20f6c4af4099813202cc06985971a01034e04c80b3197e026405985550aa6060c2cf833921820c74228830101a635bca8b44518d0619ec38183b98e824c0a19cc0b31bae17ec01e833918ae097665683db17f107166bb8dfb04460714320409981661c9cb2b80b30132340412e8553262615541dc82d8813302cc345826b01310ee6345867b07724b7c01f43b98d0619ec3818707245e0ee219cc25d21820c7605985b50539099e02483ec813309742a980b326261a0c345867b0aaa168404c84f101a6242a12ec0b304ba1a2c135425d807a198405986830ef102ce12e80b3228211fa059c25d2cc6097423f90c101660584285875b08a102ce059825d067202cc12e8c8104ce1cc418e89251212164c4f2426784ba02cc4f0826688ff02cc01e89dd063b099c12ec47f06c611fc059825d052e0c742f08c4713324f74534890f18b623fc5ca909b1fea0d9c6298adb181617dc12086768bc30c7486080b3063a0d542a185e10d46325454187310d52216c64890e70a2d1a8e2a180b3063a17042f0c355192e32f42df8a970a0e15ec3988c3322ae221440d852507ae134c65883db17fa1ac426d844f01323d9223fc25d1b0211fc02580490032006c0b191368a2f172460f447f863a097423f80b3063a4304a8b44a98092013c25c447f8daa0f0c2aa85530602034c1a1431d816600f4649831d0b8232ea228c99b0e5902ce1af80b3218202cc18ed1dd04b902ce18e84512a8205dc12e81830aaa154c18080b288a316d418e825d0aaa154c2548451052e0d546408717056e145c2c0873123be21fc44584fd0ff21784500847f05520aac03d825b11a117866998b0a8a2f2eec55386f516c512a63518a1f0952145c15482ab00f616a44ea45178b522a348598aee895316a4654445f85520aac03d431d84ba00f418e87170b6a0adc14b8bb903920db41aa8aa525ee096a18ec03d0ff9099e285831c84bb0974860845f04ce097401e95491fea12a222fc25d2182099c12e803d08be3fd461785bf2b8e324a22fc267007a315c5d583551972526c28b8c9284cf099c1b1825d2182099c12e803d2a921784133825d007a426c2d48ca515d6160422f46b98b5216cc612426784ba099cae3825d21820974133803d15be3874aec914702ee16a457588b505322a22133c25d007a145c13390c10bc316a4626451784ba5534135426784ba430412e803d06aa2b7c133922d10fe13f4a6985170bc20e3c6c89025151117861cb904e8a2f0d54916887f0b0200f48128aeb08bf42cc5444267807a145a12ec6e504ba450412e850b2336099c12e845f0673316c5c28c590bc20ce460545e186de4f7436586b914d1117e12e82670b6a11462d98c1106732dbc228426784ba1b948a0825d0a16466c12e826708a20ce4372835508be178439885c916f62f0c2c986a71646216c3398c2d1c0e2b4a2f0c5c91861117e12e8267067232f45d7873108be2a5c64091b316a50ce62da825d0dca0d542a181c904ce114419c858123be22243c285e1098609ac348c67f0d0e1c1a19cc5b31875099e133825d8dca154c12e8339150a09741b185530dca097419c86910b6a32541bd876910fe3fdc2e4909f183e439c648476986aa477c84292828d23154c372825d0b820ce640c835506c6150c19c8ca9192e07242c0922d11121e142f085b3098630a436a8f47273a16843488bf28673150c28385a9197a1cc42bd85bf18663d1c3b4425d86720974542c5b5121f1704623425d86721b941b2855506aa16d412e8b9d192a1cc42e48a9f183e2db48738a850d8a324212ec7510aaa154c1aa8543121e2a7c5b6825c86730ce440ccc5b0d4716a4628433986ca1b942a9835506721a8c65e8baf2936325a351c543143e16a46548c2903921b547a391df0b422fcc44487850bc2130c9ce869189a632741ed854d1e5e18d493480db27990ce624f85b32a2d09761aa850704ba1cc48ef888510fe206c7fb852507ae134c19c836f213e1a448738caa8d232f0c1ed8c2a867353945b5425d97f62eb44f08c310daa439c65a85f90d8a1cd412e8caf00761ab432981ed0e0a139c03d425d8a0e1ccc1ed86a310321a44292833904ba207254fc6b11e8e30c460f8b7b0e6215ec8ef836f0b2621fc5918ff7213e30b43b086d10c92335467a84f10e092a162c98b4106de21f43b287190e6a21fc64884fd1c0e56ec57442cb8d62194c49484f101560b2a50fc58119c928061b595ba8ed32ff43538769110a206c29283d707b6134c658490b92521c0a372c6e5007a0d9448549e995fa0e2a485c66108a24b5c65d85b318711ff62da87fc812716d404947fd997616a465346e584ce00f4330c661194e16d464946618b8216a465d45178b523292254cc2f0b7e324a23fca1f23662aca22fc5850b022ff2228ccd7201909a632993c11251024e2e08c92807b024c1349311007a1a2c33d8dd707ae58a46f48dd707ae17ec2fe86e70aa615541808b5f1ade33045e244259af627a21efc283073d0b2e165849884d31b9c04985531fce09a4180c0491f5909a637380930602154c1ef8fe721f22274157803d228e02cc0bb876d04d22a1433f8e4d04d6) (ReplayFast.packedGroup 6 0x4c34779419d936a06740b885ee936b17bc0ce8177119526066eb85fb12b226441ed89b491971d0c30085fb04cf51dc683419d8e8e0674465814b0bf617f43a189c3047a459c27a89b90072099a465c747033a172c341868d0bf617f419a832d066652c43bc87431386260488e9167224a26e2084c0e50159027e084809f07d9209e6ed8dd6833b1d1c678819d02e217b20cecefd1bc633c417085cb00a317f43008743047a0cb497391bf0266346c68f8d9b00a21d0c2108dd7006e17f42ff90c91196209c29393771a320ed41f6819d1732369a68ccd5d1a3236946ac4d1f9aa634e40cc8d1e9bc733c40b6832d0222027c8df83ec9b3735dc10b8d8e9a83354c09e8db899e3172c6788e3c9a4f08d49e7477b8ef6343a683c72905d533c62fa81750b960d2e6eb834b1be1232e2108dd7006e232a099cd2702650106023804119e1232ea5388cb1ab910866eb84210846378a4c0c29d07361e4c68347218e42013457c8d9b130133869958de69197375c01b878d294e36d46f18d4111963382002cdd71bda3794687800519c53bf62fa81890bea172c779c18b1c7b375c6f884231bae37c46f48d13000a339a684cdd707ae34226b3cc4f0b7e303a69dcdd707ae37c498b8de91b4e344c09c80d71ace38f2683cdd71b92341c98e8d3a9dcf08dc6d64edd846e0b9276cc743102a1d1a099cd5d0266346268dc0450086346a6b3c21f0432359a68ec6e31a393b4e032805f0a013b46660967b06a53ace94d90bd0415319e6338eb29d930bd47844ddb8832108c6ed4ebba5ea493a75cc03d00193ac60918127004e040495c4eab843a3e0a74fc76f01321d1a74ec4e30bd50bc61788ed11da60bd47b04ce98d0233a2179c6d526ca1c1a178ced105e60bc47644e958a761cac4cb4e659bae343c6a1931d1bd918b6733862c9803109c2688c011cc939fe2aa855300f539f632290149ccf193c895479386de1e4a732c4270a9513165f784c51849398e150944c98c71b446314e598d5a582219cc049009e0ce22e1c5c30b7a16e460c45c3984a170c6394e55959a294a719c29914f91f961bc951b20be1f92556c37906ea2ab21b8c3710d9246f270cc2990482097a709c2af1f0d381627686b1093137f642891f3149137be95286f1013a1104ae84deb848a0e1491a4651a4ba12746d8914a880b1b6c202864f0c550806328820083ff07fc328862c9bc309141b59130951f0bec5474d2d8c9634b26d9c3470e8d364e0a2927e8f270de43c94d81920e1d0a581c375160535a682384129ac3082492c4b878e621cbc5c3433f870a0cfa6aacfb70a563b52029c73300a535263bb87630d520d4a696c40529790ab612482ac8e7f1cfc15c91089a2b43b44458cea867f546c804833e859b093416681dc99cb00ac9af4b5d8d062d7426042018402023a66fc67f0d0e1c0266bc6850d1e12f2657d2f1218908361068f86995743048a39266916b173445a4c67843608947ad4c2ba25a03147344a859bde4a5a461d16f236d195e32b88c31509195e4618f408cab195c32a807a978b075c9f540878102021c7004b8d809605144ba81268df312b437e86f927612d7e4b29394964703a48194b0b8c92364a575c4b727a212e256fcfb92c063e62559c1e3073d2a7e9bf802527112a162e98f3c8deb0404188812887571bd478f83ab1e2d29c68268f8107523e1a4e3c9c705cd20de41b8c7f0b8a30ca51fca4f147e2a4a4f4c5231d55198e31a8662916b3e542ea8f12897f12fca778db08c1f183c0f5956689ef114c22c84f6810702140418854909f41bc4274819acfa570c635467781ca440a2efc47f181d176e0f382e488ff170c62141978d020a3a059c197053e11fc45a81970cf61dcc33b80b31b7511fe680819687e337dc6f885db1ac5065e52f8ced0bbe065c3b986b7274629c20cbc5df274622d49f187730d6e1a0433c875702be3a7c1ce90af07e2065c4f387bd08fe4bc44f492ed106d0fc6857816d280e0fc440c932d150a0d5c4b68a96950b3ea47698e291f56332c7d2496d8b8e29da45ac96d19da22d253fc36d161522d62ef88b50ee61adc54285b519162e6c5f38a8105460db41ab81c9099a3c3453f8f211fce268ca5b4a858ee61adc9d185ad1d3e072454f8a8506da0d5c53f4a85971e2a145b94a9f94e62954542c5450afe3cfa53fc39d03923c7a538d33303221ef49ae81a713bb0e74484c2bf065a55a48eb48b5a7c6177e52f8ced0bbd2226398963c8bbf177c90e8889116a2ebc54b836d13ba242250fc69b0d7e48c245ac889243a27742e388b5172527767918155033206449ae8ed48bbf297c67685df03923d0c4ee835d06b2160451b49dd83923d04351854514fd1a8e53883571719177e3518fb88b9f173c2ef49d98d8a257e35492309217091ca9f4909976e316a45ac36d0b8e29dc5db8c3e911331f42e38cbc90332e4c2e38bae8ffb401c3c18e22868f0cd41a3478592521d0a3b4c4f109d601ea388c0772b891bd637a83a7074a3c2a37acf1907623c3a2e7c5cd0ba2173c79c46e586ba299a134c65d04d11a8e7db85db1e4502ce0598deb0dca1a8c5c946e58dca31b43888c470e6219948ed8b408597197416546e58af616e461f4677aa0219da351c5b9173919de9798bae8c8319042c0858317a91906601857f18cd17866eb847108d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c1eb90eb0cf61dcc16c40518072001402881510e52155c0e7803f01de022417240ef8d0619ec00280510aae05440e7803f0e0e1de414e8551113203946808741157e170a072c03900a20266002817d0302026439482e681331d04678809880a31d1c3a180051a06197411e9605000a01446808039053e1d0c6819171047a375c1eb90eb0e4e17ec2fe860101ca07bc68391db25ce46fc29e80ef1fea37dc2f091450a3a37c2077cdd70d061a341ce828d03f237246e58cdb19963482072c0050e8608f42fd860103de1ca481a40518e8608f401c80050e5217ec300817d15c100e6002803902a2010402885e91aa10146072874501ca0014341867b05ba1c040bf805104725812072c039000a1ca43a088d301125a3a01cc743000a00e4409874680731d1c002817b00720014073814f0f0a212491585cb1c7900e63a1800502f600e4394966d05d1027e0c1800480fb1c746eb4039884200142fe86011a0645c498382df23b60b749738d3a800b00e403e85fb0c02001439493eb05c900466eb83d71bd2377c6738e4d0df633e2002c07d000a054c3a08239013e0b84072843b01d600444cf8cf51bae0f5c2fd85fd19821092072c0e5000a1d040778133000a1d0404f82e10072054c03e80f3000a19ec3a086830e0201f411c96728267358c341867b0e0237ec6f48df70bba276a079ceed013103be0028741013e0b8401c815300fa15442ab8301065a434c04c816d07d9039604f800500721d0417081870131027e01c83e300f902666eb85fb1b8237ec6738a2d1aed022634185fb0cf617f43838ee70e8901f601c80ef1ac500e66eb83d7007201f404c8089007219ec3b6807d01e637da044c07d000a05bc0a680890aae0c04346809f0d16026c5b083ec80fb022401c80050082375c1eb807d21fa38bc88e874508764684276884880fb00e4002804100fa5974701407d8072001404486830d161c9c33d85590aae027c0c7807d01ca1c043a280eb04720d7c9ab93590ace058a072c00501121d04988872905d101f600280890ab2155c180804100fa1a2c5ae9204813f155c2ac889c8133061471740898132001401c80890876027c020965d0ab6051c0728dd707ae38bc0b9847912cd03960028041013e00e4b2e867b0eda202c07240f382de3612072c0391bed022633d868301ca1c1401c8dd707ae43ac04f876d157e37dc320808918ad039604f800500821a0c33d843f0e0e4bfc2ad409f813e026604c8745030a0b8402840d397aa575c601409f800a00e42ff80410d1617ec33d807d0132034c277886d02e61d140028557171a027a069c0990e8a0b7402885fd000a010404c807d0aae19ec341870301ca0a9469740998772001203ec5f10073062401c40418aa2026201cc041007201f488e87448073010401c87448113375c2fd825c8073001404481770071022634185fb0cf617f498882370e0e36b201cc041000a01f42fe85ff011202645c480391bae358c6f48d771a26351c6d782210c2e4fb2044c07d000a10fc2ac83011ac606a467c407da60601060bb804080a3375c1eb85fb1da1010600280410bc610ec04c91a0808300143a082dd1bae0f5c345867b0bfa17fc020809917124c1c0c5962900a21c844e98dd7006e358c6f48d131a8e339c09a8eee80a34c1c00287410d0619ec3808dd7006e0f5c2fd89b5157e31940e28dd707ae35d42fd8a9317f232b46c18d6d07b618140f08ebd1a21010600287410d0619ec38082dd02a6375c1eb868b0e4e17ec2fe85ff0aa2155c3bc8b89113215bc14e85c303162afc39083011af6251c6608c348073010457c8d86800b1d1c002814b00720cb4028901f2632375c1eb868b0cf605b424d816f033a1c9c2fd83f101a624fcaa380b280a300140b8803980fa00e40c982df000900e603e867b000a06143b9805101ca435c0a5819d0e86270c1f8823d0cda10cc01c8d7f136622b46ee407d800a01440c382e10312052c3a189c3223a00446d3807d1b1e03cc088808881e701146eb80370096013c0998827076a34c4668851b1389022633680df12f901f66eb80371b7234e46a08cd91ad636546be842304aa01144e24051800a0b840ce8dd707ae17ec33d85fd0c0217fc028816f01f20cb4973808921d617643b9816d01a634040168b6d00fa37946b98ce31b76362c23683d8811300140b88051800a022402882df03250146044930d01e60014170805081e706240024089800a06746eb83d70cf6061c87590d70eda0b62002c0f3011200140ce83f111961d0c88e867b0eda375c1eb868b0bf605cc24d80d31a022db46f68d0f0a4259b4b448a6881e7358c3a18005223a02240bb80ef84ce369a044c34b07e219ec077876f000a33846eb818b05ba1d0c689911d0112369c3bd8d5d1a6234246cc8d4b084603cc457821f0f211dee0e4834a84cf0ed46e040898112353c0678cd081df00140ce86830e4e17ec2fe87431386447411e916701de46749178f4700724c643bc85aa81df1c9c39494c50b4100160ce8dd707ae108413390eb0bb232fc07780050bc22f3c38ec51d0a463432077cdd70bf6034c680867b02e61c743b980ef16da1dec6f64cbf84ce435c6eb83d721d606747328cbf16d9027e3948727013d33c66eb83d70cf6180469349b58112356c06b8d4e84cf17ec3a1860104ce) (ReplayFast.packedGroup 6 0x16ec653479786d21e5a22dc5c71669115e79481a51db5009601286492cd6009431487610c92209c2f185510aae1564968870908b6117cb10820b26ca339218ccd3524b1009601288270ab2155c2a885e30b22115c18c46458e42242222bd0c106020a4c36a84568a131c8482743b983123afa18cc3c30e121d0449487210632472416385090636385c585431987861c2439087410cbe43041dc839f06310ee68608293016e0bca072c0e506350bfe163832d05fe1c8418d4025904e15642ab85510bc61644322845f07721b5422b80dd17ea02ec66f80251712584a322c8270bc61c242ac85510b2224a43a090c107720bcc05b83a11c750ee68608293852619141dc46558d5a195438040b58a1e081405a493f86ba28ea49dc6a70d422faa43bc36f1605209e19885f309e613d46d946458b820a4a309c6131b1911ce56c915518790cc62c8859b0b3a0cc42398827194a2fc432291c31fea21a45d18c2715da02c443b8de10f0e21ac85f46458b3a16442cd864518ea3fd42e28c26904f476c413492b91f62b62413c4730662209c2c8859b0c8a31cc7fa88cb8b8a3092413c33108e6166c3228591228e209c3988ff50ae224ac4658ac892571cc449d892b098e1b0439893a9142d24ee3988ad111971b0c150907f0c6a1d0a413cff5187a17146044473866211cc49d8ff50b3a209c465493b8b3619142ce8ff5119716ec2df8c1a905f0d7c8d5447388e60cc237ac5bb172d11ce2cd86f5238611cc413d18f0efa56e4186874688e73fd423988271fea418c0ab85bb0b7e2dda37ac6451fea11cc37a88278b7e16ec5df46f5a31e1d6483181550efa1bd413746eda02210bc9d38ab121c919167fa918f0be656e4ae08121202200a49d344738b7616fc60343318b3a16442398331194a32a432288951086166c5f886bf0be6130c6e68a8a8c8b0dec84f85c70fba17246508c751692309c1008e21105e209a1fecbdb2c3a31ba1a5c34b11221e0cabf873112750d2e3ee85c70b920ff45958b13166a2c848f186350c8a58745a14331919611cc2c8859b0ae20cc45f78c4d0d4e1cc41bd90a5193e171c2e48c7312ce3092198c8cb08e616442b886bf127e25f41bd89692afe221c421869b0d7e2f842e485f309861bb431a874b06620cbc53c8c23244e0d2a4bec70d0e6221f45c14969aafe33f443f8ff70b8e25a249fc69b0d7e16442b8893f0e6255fc67e888710fe210c7fb85c712d247242f984c3115e1bc24b4c3fd166a172459089679c42139441391e32176399a49fc57123b624ee59587dd11221e0c4288a66919716442398c510b362fccaa888871086329c4658c292bee2a3249cc54d1939248636d9195257a102c901850f12d124360cf8f2891d70abc78a44738b82476c2cd84730b7e2f24465c8cb0be511ce2ce85f308e616fc4658c3a88e723ac353844520c655440aa819f110e09bc7a0880f237e11cc74c490b932617f2475c5bf0be63044465c4e509be36ca45ac67f190922be8169492913b2b3480c8e5491330a84509479786b21e5a43bcaed05423292424cc3705422b5a37ac9392586049c37a874b1b1a4bf2417c11d14f10ee62e483b8904f14fc25881f685a31d1c168867a8def037c8a64005800a1bda405c0051d751f9600294d08e9b00143a647ab800a364a3c8c005250d1dee0028ab28df3001437c4773800a51ba396c00512151ca6002953e8e4f001494f41e3800a078a390c00526c11c7600290fe8e2f00149444703800a4112143c005050d01b6002806c8903001424046fb800a248234ac005173d02fe00280be8d1b001449d468b800a3202341c005276112ae00284aa8cf7001438b466d800a4bba320c0052095025e00280968c2f0014a7e4605800a40fa300c005277517fe00288ea8bfb00148cd408d800a0232142c005050917ee00287aa8bc300149cd45d9800a4d52182c0050609170e00292da8b1f0014975453d800a480228dc0052541142600291e488f3001493e4433800a4a2a04ac005012903ee00280fa884b001434a4421800a1cb21fecb4506f6427a1f8c3c707f90fb6a398b8e87c70d642c743c18d021a2438042d985b232342dd8ca88773171c609437f857e0c6a1a5cb7911f62b4216fc2a107810b662e095a4853f44dc8338eae853b07a40ee428d8e621c7a133c6cd1bd5097636687e483ff150c45a41e19fd235a20e2c72b141102d625480b4835b2c6c74f419d813a30aa044c6c3011104ce2a9887681e70d5c69f40ef8dba07fa072c27d1dc1027e07e8e1481330dfc284408986d6419203ec7331c1101460a1929680732f448618bd2802303c488f40058d1600e46eb83d700fa19ec028805f00ca004400285e90112334c19c933681130044002807d0bd2014433d876d00720124025816721ae022203ec07d01c902264568d431a5206b467b407d80a200e402480111ade1a0c34587270aa2159c3bc882e80a3027c04c801181ca00143a180391afe013c0258011121a0142008c0050b96022401c804f009201f40bc801080fb02246eb83d721d600e4025804f1afe26046ee807d12a611ac6f440898112039601c88650009022601c8d7f009e012c2cd80519a46260201cc051000a5a1c01c40518e8e01440028b230071014676c80050072179c94c8747000a00e42f38b22807301440728d010072)) (q (ReplayFast.packedGroup 6 0x155418080410aa2149c24f84b70cfe1a4c227876f11d22db42d08fe11f323f747eb8eeb1296114406b8903006e201c4068db5121e085402d813106663e8a487c5550082154c7498adf1baa38da486c51f0a8d22d681881d520ba18aa459c727057e2a6211dc04120461d1411d918f1b59216673682f51c9d1f2623c90688e9f154400646d9904e17ba2f6d0bb0e41121641385ec84bf1aa424287c904bd19ce025910c825311e409445618982389425b451b86d64074500411f8a362e142ae8363220a146c5c2855d1cde311c5e7844523fa1f2c62d851b170a1d3c1c98b2d0aba19cc56d93dd1cde311c3a98a6910b231544cc815d02b2047c4598c530bee23bc60583931cde17f43b688b5233d047e28d8b8502b205743e58c5b0e9e0e4c596855d0ce62b6c9ee8e6f188e1d4c534885918aa1b641b1857102e2243460b802b023e20c43e891ef1f164274605411f82aa16fc2b08c0b0a06047a486c51b170a15747378c470b7630fa3a7c7cb18b6146c5c2855d1cde311c3398adb14d20a641bb93dd11fe0abc6cb88ef268a302a2aeca6918b2243c33982af06ba2b6c3a787cb18b6146c5c293dd133224d41c98b2d05820d7c486920b0eee15c46298ced2b9e311c62a855d10b124d63398adb06ee19cc56d835d0532146c5c2835f1ef5243e3e58934921b19cc56d82990482146c5c293dd06be0ddc39d47cb8a362e142e385c10b9230fc6239533181519ce28d8b850ce6316ca66890e8ce7146c84d8b848a37146c59687cb18b619cc62b87dd1122401c6c88a688f97146c19b95468a37146c3e58c5a8de32ecc37847cb8b8e1704486451b8ce6315c28d8c59065a476c3bc800d0cf206b228dc86915b619cc62b82a10d86146c15f93dd06b21f2c3778635065a52dc0068eb90a6214cc8eb831b29b634d2339c673126b430462d46738ce624d246ec1ed007519ce1ac93dd0ce62b6c46e890e926b563462c490d987e1a2c62348dda7ba237443f89350ae217242e38c0b201a30fa46ec359070e3fdc46e909f0b92171c596890d18a925560c482e8921b3fac61f840b181522261ac888891d70a8c1508a0f114e451c52a48a7854621cc41c88a70b822934285845d214216d452748738a4e20ea427ca490de31afc34f8357048603cc15191a311c20eec37883bf044210a409d86209077171c41cc0c717ca573413840c790062f9c3f1875f228e031a3f1c80317ce1f8c7fa8bbe8fc709c44ac8ccd0fc5200e2e08bdb04e216444018b67070e17245df947d1796581c525480384e217245df85c12c9e2f6a3ecc4d31b1a44841e6906c8eff0cc42f6469786ae1e4a138cbdd04e216d45f3427184e22d9c5ee81c90d2e2f941b28e1d121a3c8a34bc27116ce2f743af80c714961f644348b1084e3426c1388ac68baf1afc151869f06de090c9a0923910c2517c2ee86f084e3175c34b827117c91a5e5ee85d7039223fc1b38959172a20ec5ef45d797ba175c34b8be48baf38742eb427184ca23fc13892cf073109c6439827116cd175e13285d704e22d9c1bb81c907263ca234bc75f0d2e09943af80c717ba25641af8ced0b522f6a34bcbdd0ae22f948598a4a8baf2f8c0068ac70542256470e85d7104e2f740e488ea8baf1db43b8867922921dfa138c337018e2b1c138958d17c509c6138880317cd09c615085d717ba09c434b91768baf24342eb869f1495175e1b582a10d86091491c83bf21c621842eb86f084e32434361836b048a48e487183bb10c20c84303943c818f2d9c5638be506b2031c1388bdf0d4219cc4278be684e32f940638b67158e20e4196827090730d6431a865317522f8a191d0070f0634dc50042718e9209c45f387ff149509c64ac8b95001a2f8a063cb6706b22b1c122895712b2255458882b921be1fa487684fd0fa2210c44b87f112d22f7c8548be7172a2f8c15086c30d3634941388e631bc24df437883230276031c41c496996222b1c9fe8b66921b0d5c525483b8e5e20ec525484fa1822f8c401c00d23b51f8e2df8bda8fb30d6c3ec921f24151f662c08bca8f270724a2f473b91161fe444387c704be383c1dd460f848a1cec0f987d88a4b0dbc5f944c5898a13342658bc08697200c1a541b983723e1a242c6a90ec511ee2e385c914b1116e544800d15190ee61ae918d054642c21a5c793109d0bfe242847b0849039621f8cdf2ca500961a58025066215642a880e523920b1c3ae832d2cd60d7c17f87210636475c0b882311a6a355c9ff42d7921a3bfa072c0250662178c2a885570ab203941a5418b9daa061e0d28f2281cb03940c5818926ba475c82781870eb20e7a0c5d66b065a0afc5ff91ed1ba6061c3ac839f209e0ee46ab8eb0830f0cb415f85090e420e7c18d87e30ef10396b3580e523da05dc0c582d708b5039619682bf030e4d74072904e88b70cb415f85090e42039217fc75d065a0b1cb3582ff17fe1c846ab860e8697164401283310aa225a400685e30a8615c48d7845b0b360d2c2928c4518ee2f9c8d2826e8a4b485408c85bb0ae22fcc62887312afe09bc44281750a490d2e2e0834a88b7116c59f85bb1695116e2e0845a8a4b206c6ec852492d3009419885910aa20e3c2cd89671fea463c8a3874f12d231cc5f18ae7190e2f1c353885914f9259e4b38c730b82322a4b3c5c712cd25a62dd88ca92cf) (q (ReplayFast.packedGroup 6 0xf7207ac42d009a012c7368e4f02620d0407a83b31cb605bc73c44558096393c0b2843d8362396a0c2c179030a10f473443b18762002a21ec3b31cf110b60278e87009614bc72743dd809a39b40e9804b1c9e017c03193390f6a1ee43df879b10ce345c13283a58566002a1c8c7b1023506a629681a88683086c17a8cf283f714840d4c7411d150206020901a80bb337cb09400b81223c54040800b03523b3a005c0911e2a12540488f1501023b3c0dd8e7301b60d0474d800b00ba147c9348f9680bb024478a80811d9e06ec73983411d3603c400581bd1f0e1fd47bc92dd05123d6c17a813118ce09940b38e2726a604343d187ad0f5e1efc3f7811b03f6149c29785af0b76186c7c785871b6212c402e426d81c249a211bd33d0e2e4d220fad35d237e06962998726828b5104748413f808249aa095d247100d02060408e9b0286002c6d49083062639cc0959165252e03840368f931c4e3de409b813f1df205ac80f8f99062a319c0a284331f2d04fe005908308d904ae0059083243502060408f791b5203dc09592cb237e05e438b817d062a389c7cb8f991eb6319c09f80450349051606280310289069601881430016459494b80c301b63e4c73981459ed64e4a095cf8701023de40bd83a51f0102060b28ef901ee4e7c0db8f8680232ab4a5a400b80223b3c005812b1f2e04e474d80f7027e3de4040939f08a904ae040845500160044767855126ba485c74d81371ef10206005812b00223b3c04081451e2a059474d901f027204dc7cb8f790a6a17a4186823726a6486a0a2c8f7001502060088ecf01fe002c0958122801706940058f970bd23e4c0088ecf028a14d47c784a10836011c0408f990b9607d477c8165267a3a6c019823726a6491490d9441062a319c1ee8816846f01a425c41f582aa0044767800b1f2e05142998da908aa4a14210414580163e5c0088ecf028e36a46e892cb024e040c3c8845480170044767800b1d364d74040800b1d3606942a187a10a4e172c0a2854708460e420a2c08102ca1e847cc8ef90abe172c41188350b0e05e471384710721002e0d2823701023e6428f854300223b3c02585cb0bd620547cd842b028a149c99f890d1df220a441180ff28821f043d2916b061e3e1c1778f5b043a043400581f504da0994aa58e72828b3e6c21580e901023e640088ecf0b96374477c933f0a523e3c2178145259600a45af423781023e6428f8237021d0f762378934846f06947bc842d1c4e02047cc851f0b961eb441583dd1f361ea43dd80111d9e050c07084b509a210f44c18a9b042a08dc7ad8f4b008a4ce499a86031f1a121c9ec44d18102150c2f544b59ef210b471380111d9e02047cc851f0b961eb441587ef00aa24342938dd11df202047cc85cb2086118c3de846d836a39ca216c0811f32147c2e587ad10560f743f787a90f761e74216846d00aa03144868e730a4e2a7c2948f8e88db3e6c21e80811f3202740088ecf0b96024478a814301d2260c2368a9b046e3be47ad855f1e96410c9938589267211c412c8cfe88db10f40a180e913062a6c11b8f5b1e96483c0b4838c885b1eb441587a90f3a150c0408f9900223b3c2e58f930bea109c2378143121a3684293907c8103166c0488f150bce17940b5818102fa3e4c7cb8ef91c4e3a6c040813904c61ea43d6879d10564dbc7c69373275a3e3a008c1a5035223a448780111f26172c0b393531c4e127c0b290cb1d3604b4078842d1f1e106c236849582d63e62236c46f09a25324086442d82ce4d4c25a846d1f1a10b4008816b092a4dca487c46d1f1a00440b28e9b02d63e6428f8f97086e23a40b392dd26a61b8c9ce844f092a215a474c1bb1ce511b61eb816508da57ac2f2913c88db059474d812d00223e4c23685cb121e059c71390cb00023e642f288e91f2d243e24f9353094a39ca236c46d126900462e585e90bce3e5c7cc80111f1a108c487493582ce389a008c5e91f2e179c7cc85cb1b5224d41e483411d3606c40088ef908563e6c30684af012e06ec9bf8e72926b172c2f48f970bce3e647c7841d121f00441a08e9a802314ac28f80108f433e647cb851d07233e346d480911e2a05941c88ecf01ee46fc393817b0a1a578c22a843513064e7c0f6c3ef03da35e21c8c0911e2a0d060b281a983623be20d2c0911e29058e1858f7e812302440d28ece81230704048819f03563be47c380ff273e1e8407f939f1f2e17540e08e9b1d2205dc7cc85ef0a3e047a048c1ab1f0e243c0a381a9033e39cc77c80ff203e47c492a8533012248ec9948175201a0e44aff40919f1e149c0d48e73033e3be404881c11c4e3a440e4834102c605dca9b8f99095a00247c9490f83563e1ca20819f1df123de6d4813d027604bc09a8f971ef23b3c74d91bf26ba0c24299842091d314ac86d476fa0e227f48388e428ed716143b540c78b76031a1f6c3ed18a1135e3b784d68fab0e844a1828e8edf197c2aa865d0de61dba3caca730b92295a3b7c5550aa21b622aac5510ce509a62cd826909da17aa134c76f0aaa13b435885590f2a58ac05582688f2b1dbc2aa865f0f2a02ac4834795a182154486882928edf1554329859b11ed15563ca84ed19be166c70286b10e021b5c07194450e8914c607187d488a3166c2f8430186ee57ca01bc5330a62143428587230aa6) (ReplayFast.packedGroup 6 0xf2c02f806509123fd486084fe8913279425489d50a86282c2bb853b0ac2150c50589e50796130c02f80650a02281c241869b13564a3444384dd1086471424486352b7e27fa2b0c54309ba12a41e585610b42120c8e245618ca61372244c04f009a1224321862e89130f2c02f80650a02120c2448e7c89bb279425489d50a86282c2bb83cb098627cc35090ad110e210c79d896f0b4a263c8688a072bf213722a1c3cb1ffa167cac68ed28a7701241e5806100964a5cafa44a9914a11644f283cb00be019419c850116de16bc4df449580be018c2e843cb879612542b0804900be013c0268063056a002c44d82a31a3a14ec45543cb892a150c2b0805f009e0134024806307960ad42ed800b11360a8c4538d1d115616f445b8591003e01941f58e4d18be17c40b39052879712542b0805f003e018c032859b09520ad4005889b05460f2ca7a88cc895312542a185610952176e02f8063056a23442a3c2a300150f2e02f80631ca20f2c44644a9892a158425483a50092013c2a388e3230e25cc2de899489534fcc2548c5e8a8f12542b08049010e170439884a912f6151c1bd81a1077222da2b0c5610bb5150e24a85428c07018402f8049009607440fb45db8952261a29dc8650a75150e3be84a90a86006c00c801d003e1584b2a954510d20e9446f4561809e01244a345438efa1584b2c83950bb627dc47881f30036006400e801f0a8612a4b2a45db80be018c1ca85d185660df22b0c52112221df41ca83a511a914861c9852086fb226c0054295852a0df430b454991b20e944a045478092021c027804b2bfa3b8a251cfc509463f0224ac04f009212e44a390c1131e151c24a897e8a8f43044c784d718bd150e0248087009e01347b684a31edd14ee024804f22ba021c025903d0342128c771452f8162021a296c585023d14861638ec089bb013c026898f13fe1b6c31944d1a68221844ad44b78af6264225ac76113f512562d685a712ee598c4bd448b865a0dfa1d2c6e700be018c13282a10749121e365895e88db11642b3816b2b59119e39e862284771b9c70e87470e9e003475c823b1d211156285875b1b191106299880a85c71724b1140378aa21b6c8f1909d046200dcacc8147040e11043fd82e30f91110625b868f0cd900de8f1843f213a08c436d9497088201ec3248533006e13743fd862503ed11062999090806f00dc25c443da3c642741188673023a29e44904431855e2bf4005442d9c662b9a0ffc1ff1f2a1744788441f9b621582139c4d90ca102be15083590d361d54361824506d609cc3b1870f0e26146c50080af0fd2210c42a94d708824202139c2450d861d54443887f0fa2210c27e827329ae220405784c328b510664d8842087e3008c4d883470bb50f86205918887bb090c1ad8d1506750f669f3883d11d90f1e4aa82e4872f55342b543918862498c3a143418d7e1a7c151824326820d5c07988611bdd0c7e1bd836d16e50c26a588e4906be0cac3ae8645065a0d7c8f6875d0e4e03f48eb832b058e52c45ad8681049e1c84a1c831b079a39f469a42d1844a08a4377408da00e096a033c08d00cd087607081d0842f119c3b641fb861214ea0f2c04105a1074e35f836f0de2421a0d4c3971ac1061635391d8826303fc8d440a78b1e0c7a043c0871cf2012c72780a502d210f2052c04b03ed021e0528359014a0d740538e69010e060474681791c7e059c0278e870096393c030805f00c6019472088a308c652c445082ad04923a14005889b1d9633a446440a5814e39a404381791c7e012c72781811ffa3a340b3804f1d0e018402f806300ca390423188a11d0a3b2c052894529620ab4674824901eb287400540a586ae029c734808703023ff446640879c02029c734813102fa3a340528e8508e2059472d808701ea39d40268e6d05c20f6473540a5814e39a409881651cb6021c70080f51cea0134736801f00ca0b8473583eb04b2118c05241319c0238fc0c2801f00ca0fbc71f804b1c9e042c3d48809009a39b40988e6b025a029c734804f1d0e018c18986030c223a3c10e861d083e36ac31e800b033b1b9cb0241858096393c0268e6d1c0204c473580a71cd2017c00e8063030a095c0f7800b09a60ad20c2c04f1d0e3a1420c804b1c9e04b4700810b0f461ea43d688050f3a20ac3b781851d1614b42908548830b013c74383c70832012c727812d01e203d473a804d1cda17a40c290f508c64d3c24f83f9269606a47474185809e3a1c20c80f51cea013473681fb2cba3a3c293861d07e104c612c8d0a814f013c743804b1c9e018402f806300ca029c71f8131225a38d47658e4108c6122c74288a11d1904c60258e4f014e38fc08587a9100200cc09780f51cea013c743804d1cda007c7558e8f026239ac9258e85030a180c0fd83e0830b007455041318096393c0538e3f02161ea43dd8033025e013c743804d1cda01840318313042e074c47c81e5119e432470086031d1210649df8e84814f012c727812f01ea39d40278e87009a39b400f806505c239ac0c281311c02096447c866b0f7210643cd8e852706029a098c04b038204c20c2c1c1009644b4098c16d226d03d6026804b1c9e216421680f5072238fa07ac1851c0200c40278e87003e019422a8e69033a03d420f84191d1e3a141f5924b26f2118c73586030076)))) (q (q (ReplayFast.packedGroup 6 0x1b1e2398b2b0d52006c5c1824306b21d544348ff515b2302414c86cf016247bc28d87cd04d21c4c38d87830f8a3ffc5e692a9122911ce00d8b8304861d546c887e90fce1f6c26b8269187a2f343728c490bee24746288ff518124354a2381f10d8e11ca372c01b170614bc5548c51090e302234bcc4d00362e0c53382a3143e31448a386e08b33166462690c10ab9166600d8b830d2e16643f990070f061bc234bc01b06da2e0a2ccc5990546299a2ccc01b1706047c1ac94de86d71a6c1ac836b11f60a8419187f310c60efc2ee94d686470d6419144738c52312a1dec01b17060ef462884730d2e313c2cc8bcd14ce2ecc37246978ae2006c5c180251be617948ed8b2a88e715741dec571077a047c34b8473189d1a5e00d8b8327c644146268bcd14ce0a8c266835704763e046b88fb4877b0ef42b8847380362e0c860914712563132234c36d0d2d0ef62ce8c4e8037006c1af83bd27c60a6e15788af0015006e5338c4f0536006c1348bcd09ae299c1608c3d0d520ef456c824106be0a641ae8dbf0e0a31441bc873708e61cec800889510a211a4a33470586be0ef456c8ff51812505ca78401b989e43041de8ad9023e006c628429b989e0ef456c8a67189a0a6c1af95f08dcb4f8c62646bb85421b821dec35f077a454c84d855d823e16d462843bd877a1b9462743bda13631441af93a116560dcc2da811f0f9e313c1de8c490e5e5604b0b84d7189910f62058037087a14fa1dec75f077a2e0c38b8a66877b2cac3ae824914ce0d7435d95ef1122225c3c187f92416585c1ae837b0ebe0ef4190855d077e0a5c1518c4d0dae1ab426b865309a62db417f87048abb1d7c0e4855d09ae154462687490c6a25c21dec8a9077a313426b855c8d771aec35f86c50d9631346258c091b8e54a432185e10c551c5e62786f312be121c35f8c0915523132379c5b5023d1bc67118a668ddf1fbc02d46e1855e002a01bc40b006d1b660ef88e0883350b49a485132b59006600c841887e300641f8430980320c22242c01909091a3e00c877e8ce7006436c46678032242a32ac0190ca90cc600c83308ca30064413402580320092322c019138d18f600c8d4c8c6700646d9462f8032204a316c0190c59189600c8e7e8c47006474a461780323602308c0190f090d1e00c834681670064059460380321da222fc01908bd0b2e00c82ca838b00640e245db803243a22ebc0190de5174600c8cce8b7b006453c4519803214622b2c01911a500fe00c803e8ac300644cf44a78032129a2aac0192091152600c892888bb006422e4547803258622a1c0192c6d14ee00c8ccc8a5f00645ca452b80322ed2294c0192b1d148600c8b088a03006455e44ff8032281227cc01911f9137600c89b6896f00643c044b5803227c2254c01913d9125600c89ea891300644ef42138032084a1e5c01913910e9600c89bc86fb00644dc42cf80320b3a19cc019268d0ace00c89ac852b00644d3428b8032268a11fc019124d07fe00c899a83e700644cb40a58032264a043c019131101ee00c897880cb00644ba40638032241a030c0191279017e00c885e809f006443c404d8032199a025c019110500b600c802c8093006403d401f8d6218141e98424803b1a64afc4019803e180c00c83cb0092012c02f804f132226ec02685e7117600742c293e1010d013e02483cb0c060064027804b0a7e17a489b405f8c060f2c2ce84a8809b0124025913680370724561401980c202940268019126e249400d85710796017c03180652a8214044a091052852228c0b482a303fd0296030804d003615c41e5805f00ca53dcaa086b70a01018600d804d00c2058445640618032013400d965b1289006600d85711ffa00641b7804d0036055403080a5117e2edc3e540a58b6a0062030c36f009e278446683572346175c8768a03112e427c25a404d803615c402684a90795013600d801f00c20f2c024804b009a19cc2f481f680c315c41e584d900c213740438585132240344ca40878032155440140618ae226ec4b5900d2b522742026cc5f0031007e2e38018803b26bc25b89ba80370124025801d2bea006c0258019009e007c29f8820803f012c02495f500320f2c2f185c10b6a270200ec0190796018402f804f003e012c032816502d65a1c0e8853f0b8e317c26c83eb2a46264200dc3cb00be01942c885950aca13e419c8ed28033017c02680630912021cb2c80a521820064290801b05660d7c24a8a0313ee244447888c903e60d7414c8f5480370e5414a4019814a43041d2835500be006c00c801d003e012403182b5047e21a47fa837d11e214bcb2a423f80be018c15a823f1406151c466423f80be018c15a9659009a012411f89f7122225044648d910fd21f441b888f12a8a0a2a11fc04d00921a6c005889b05461b8445188b1113e08fc9fd43a5874a02947fa8555131617144dd43a5814a430427f91472cb201341d289f7122223c44a081f306b23d8a1d2c3a511aa23641b4835907323eba27fc86909fe14a41ac85488a53280c1d288f489ff012402594f2872f16441cb44dd8afa15ec4a940a5805e0f2c02f80651fea43e427d4087810e0124052408789120f2c2f48673137e013c02580870a5214ac77144a980be0194aa0876d22f629ac27d40878092021c24483cb009617a40dd8ee88913) (ReplayFast.packedGroup 6 0x3ed429385351f6600240658faf02ce06dc77d40cb9f3e14d47d981950a9e149c2f28fb90bd23ed42e581431b8607d475081370012059c19c80cb1df500267dc80091c55032e10a80711b8607d4750803309423bc40048fb11c5609fc06b80cb1f02246c73c427f8836011c3c58817100a118c9ba906c832b06546e187c884db06dc7d7419584da065477d81b526ce39e20cac19502d63ee20cac21b0ae2065409185331b8601a473c81bf0f223eba10dcdc303e9048e0a181231ba23bec01081032a0a036c62e9553228e11b452f40f79f3e086c11282211ec63e0407b8f4e84671c9c8df41d59f3e08840ea8f4e835309f48178d35035108a619885ee83ab3e7c10d82291ec630547dd41af83623bea07ec16b1df503e620e84231f660f247d840f783aa370c07b86cf1f3e41547d785fb08f23bec0d78ed481ef08cc6e180f701f203f497a827f04fa03b2367c321004200a42ed46c784660182313c43b0bd2083a0ecc3c9095e18349bd862703b244a4212405988760162352c5230d43157c048422d845a018234cce391d2d0ad67c482b48d2f09fc9e14663825a00cc021841d1b1118e635f86c118750a362fe87270739015e1ae828c800f010c1108c1d0216015c3d48007239918c6289802c8c170dbc12183572a5d177609d879e8b6316a454b459f8b52047a2ccc0372579165e89c870a8af3113c37d45758b8216d4647455d96fe2e82297c50b2ab6006228dc35d146d13462ba8579023d0fde273834687bb18cc03b861087031b9c15186e0835b0e0456081ad0b922ad20d6c381158206b42e38ab6835b0e0456081ad0eb60f720d6c3f70a16400c393867b0bf60b0c0d687b687ef0e0456083dd8b822ae21c0c3dd070216fc55c438187022adc7fa85c515690e061c083dd9fea2ad21c0c5b32b962aea1a0c39f03f23ca2185c20714bd06a61858d788133047c658860b17f902262cf8340807300e40448ac505421b9c370408983520da45eb803901322f6435f886101123fdc5b295ef070106a61b48bd701322f641ee8e6f03510f7604c8bd907ba225c3fc8891200e22543e3803912a22d940e98a4887bb00e404c8bd90d7e57bc58783f707ba2d921fbc039013202245ec43dd86d253745eb436981322f641b48b6500721b9c1ee8b0f06be4e8435d8ac487bb02645ec836916ca0bbc47981a8813302645e58ff50b8a2ef2046c36d039211a41dc87f30e2602321c8c35f0233058429040998132127c08c811f00721b9c2a89147158a0a84005960d1956039c3474381a9ba2c3a1b5ce1d1e7904667fa8118835b101c14a412981be1c7201cc3dd007104662d98bbc81333fd45de403997b204645eb836916ca0b04524836b01322b145ec811906f22f5c1b48b650eba2f541ae87d9007104665ea8099158a2f641b58bd30e6a4f8c1aa86af10e620e40d6832110ea292204cc4d116ca146c5eb836917b221a42688b650a362f5c1b48bd901321d6c1c08bcb06d62f4c58781291fea2ef41c8811907ed146e04c914117a91346a6680998132134484d8bd889a30e045e585b9012102661c08b65013220ec5ec409997aa0264ac68bd6813302441b58bd307022f2c2fc8bd506b221a458780990e5e14bc5e8438187022f641eed0c117a90e065ea84d70de50dae5ea836b21822f621b5ca4906d60e047038ac50c5207c426883dd1071134639b825c86d70e047038ac506d62d9431481f118c62f5c26b87e30e6e0974524438186d62d946318bd70702047c26b85c70fc50e066318bd70c921d841b58b65161e4dcc2698bd10e5e292439c953d177a478c2d687e286d7318c5eb836986de0dac448909f17a6146c5ea836907022f421b5c36f200e1e0c1b540898112099c52443dd823e081c2d88bbc84cf1afc268408986de25440448bd30e6a099c5ea855d20f1099e524808906d2099c5eb93e306aa2f4c3628635048659ac95d8b0e84cf0dbc1ac8038811302245e8826717aa318c5eb8381923a1a8435283dd161d099e0448bd10c721a6431d863506de25441338ac5244e2c3c1c0855d912a224444b87c71086401c3fc884e84cf0a8412286bf06de25344a88a4906ae03cc91c83bf0776099c0668085027648f2044c63506de25441b48bd50aba2f5c35991692af64dcc9138631158a07c404487cd0fa21e1c80387c50fee21ac427455d86d22f5428dca1f14910f767038ac486d30da4448836f213e23945e9436986de401c3c1836917ae0dae7118a4886d31acc3b6859703510d6e1ad824304bd06a62e0809181221574048811f0a36313c00d8b832182313453382a303521c4c3978c4906d62cac1b48d910f12235c1ee87e903be17745b688430cc6494a1b5d0c10d8d06a6860851b189e0ef4048811f00362e0c626836b15b2299c75c949f16560cb43a481a90c6a59d4625409180362e0c3678b2b05720da42cc8c4d0a36313c34b8c5114ce0a8c1ee88d70ae21d3c0e080910e8e35c42fa46cf8d2e31442cc86c7989a299c363886915b11b1e15182650dc11a5e28d8c4f0b32313400d8b830d7e257c53345998b32314426b96148b33299c28d86c7189d146e1b283bc88e7110c05886cf048a1d5414c86ab23de146c3e6871b1ffd0ef62398c4f077a1dc2239c01b1706166434b8a6708e62cac3638c510ffe257c2438ad90d8a302462590b52c29)) (q (ReplayFast.packedGroup 6 0x644638818b00ae1c24326864b0bad06460c382d90526297c0a284e30daa058c0e781cd0caa31bc3978c7706f61b1439a950f0279062e6968cd50bad058e01285f0828b061c16c8a5f0526259c0c580570322061c16c8a5f18ee0dec1498c710e6a058c41c859b028a215a0c8c4050402175c01285ef056617c20c5c96700160a8c09e4057966a297c02b95cd18e9015e63b873906f60a4c52f805712ce1b541e185ff155220e40488c6f12762a3c398858507fa0f6c46090a50c6a3efc5718c7104fa023a02bcc7706f6024402b813c830f1d5c1498a5f030e259c271959d0daa1abc3348701107210e42ce95a71c99061e52f917b107231dc09e8bb30f9e2e420b1d07911221e0caa88090828b0fd46388db10c3e433431b86b518dd04f609e85c10b8e29d209eca8d0b762a0209bc42f0cba1c2207ac2af01e904d69ae91f1031904ae0f182ae82530c148f041238a220f52090c7550e7d046e1ab8472821b1ce4a9e41018eb614ba07ec30b058903e601583f081ef186421640978712183a033c09700cd03c611588b481c3478c84e8231081600dc29f83150db61304144820b202201bc99d40d580e601e42c8807a819704e413140c5a3be37f2034c5fd0e0501563588492808f1d1c2b28744808b159414585ea80533b6c0d88efe80430484093850f02021a32003c6ad0d0653ba001c0410e8d00060018ed5030e00040018d55000e01540008fb700063b540658ea101e203140b58fb90a3e173488f400781ee001c2e580011f6e370c2e98fb50042105c20e8029017d00860008fb7000e174c7da80df0b9a3ee42ea8f23000635542e58ed501963a8409680330086370c0229511086a120c9248021017e4dcc1e2878b093e5a147d9404580023edc00385d31f6a12b42e68fb90baa3c8c0018d550b963b54022849f096212cc7d9853f008e0ffc1fc89030c360f147d88483083e4c2c0d886ad01c23bea023c0031daa032c75080f1025a04aa022c0031daa4d4c0d74021886a08540ea814f0091001e0008fb700423ecc0658ea100063b540228f2303323bec72381a31f5e252400580070cc501160008fb701963a8403480f90a3e3ee406a80fc804301a40018ed501963a840008fb7004203e4a88851f1f724dcc2418fb5084e123c7158463025a152c0b5882327323bea010c0cb000203e4a888fb71d42147c7dc937309063ed42318f23008a008402340f980023edc0018ed501963a84078812d1b86447c0868427084610ac20e80f90f463ed47d88fbb1f6618343d784af02360bbc0ec8f6305f20bd47d78f9f025218bc72340698002000c6aa4001800201a2003c219044a087c7b18f9f02c63d3a000c1030b96000c76a80cb1d4204b4019804302a217a42f28fb51f7253cc0d881bd01b63bec7d792dd02ce4d4c4a482891c56127c0058f6301a211bc0008219102e3ec420d84291f663eec3d9935b1f3e3d3c1c680068207000c76a818726ce03de00194f281c3000c76a8dc326a64b742598287037a3eba06ac00303623b52065c06902ca031600181af1da901a6001818a80b718942a0850d07e20292023d1811b62490c972808e808b04f406a8c008007000c79195130356067c7d78efb12920512004c527008a000c79185cb00123ed42f980d50a6a3ecc023841b00d23a8401981350196205c02d8463101a0312065c0031e4600242f9854f028e0854a8981ab033e2a747d78efb001651041128f9e818b4e349b58fb1078a41b2034c0090006086c2f94009800601a42f7833109c60024a8940698006370c2f181f500d203fc99e9513095a552c80293a12bfd01a60018190808b127c0018f232a2606ac0cf8faf1df6419c0a240219d42127c7db95110a3e3ee40108cfb2326415a010cfb30a72128428692491f6900260018f230dee067c77d400380123edc01080031f6a174c022816500d2127c25084a51f6639e429b80db240e449c2b791bf10d2578ca8b4069808a059477d80091f6e000c7da84270ba605f40bc8fb91c5611bc0688dbd26d901160048fb71d4204e40018fb5084e174c01085270a96208c6da80451df6059c034816b1c5639e49c98fb8808b3edc75081390a4e3ed421385d30a96208c3d28262805312c47d9400380a2008429380091f6e050c2f38fb900523bec0b28ea102ce00cc09c851f1c56000c01c84711f6210d495340038bce3ee42e5846309121364274821526a60c4c73c938f018a1e6c001905b1f6210ac20e80f907de3eec7d98647081d00a62f3802102aa414c7dc855f00123edc0148ea1008a02442f38fb900123edc6e1851d1f6210d48c88232808b00247db80210bce3ee40148ea102aa414c2af81431b86122427483bd0a3a08cc8df8fb1079a0ca40f6402982aa414c014402180123edc6e88efb25964d740818ea1024600842f38fb90ad200a628f86a08043374477d95051ba23bec1368dd12596048c0109553093e48240048fb71f6a109c2f585cb26ba3a8409c80331df6485c18a890101ee3d8c005804501ae06043cc878d1c560a8c5994009832a17947dc80091ba23bec2af92cb26ba00a408081031d4215a46e183bd0a46469c7d84009832a17a47da85e50b96050c293854f0a6a3ecc20d84a10196017c00580d70012038419c8965047a3d8c7dd86eb0c3a13548c583fe819706542e585e50bd2) (q (ReplayFast.packedGroup 6 0x1c24674835102b241448ed8f6902c217cc32f8155259e168428a85cf016600ac08f9161161607bc175816d071a0d4c5158a4f05ee2a0a03dc005009a33a4828807b23b6250a03dc00519d2414436b82c106a21b548af86d30e12197c23b875d0e820b9411b80fa809b035407582c1034e4b3c002875d00f60d4493a86810d121a4c12782ad078239640718bc505ca1d0421085f3009a064a03dc0d501d60014160811302e205b409a90c100f6152432982ab12120e8482892e3178a0b943a09507026d01ee86080d501d605840b882c1034e00141e0966b20a20e84155807b14bd03ae860823f05821d7408980eb0aa61d3422f8761074206a419688b2809b013404f40dd8582069c06e8b99055a414206ac2c105d603541a882490a62063206ac2c105d6001406a90510d1239645e240eba3b60e8415583dc81ab0b041739441129207da064c0c91f2102ee1c58e4728860e9c91f8e6080bb059481b823505cd0016002805b866a044c8d54005800a0ccc02d865f0e95001602d82c10eba017404381f30cf6108428686030eba05743a180050a92139c230405d8c064f8c02d82c12182017407582ad20a20d444a780d480bb43041be860327c6016c160805d065a4a5c05d919880bb43041be805b058246ac172805d01d2037c059805b26ba03ec32994b702e2473a07dc9091e6a07bc0eb87d525c5017616091ab21820df402d8549296e4a5c0a2919880b70b0402d82e705d6054c31e82350ff647b43a09661102241444a1828f0ef20e8202dd3e3029a10ec160875d084203ec0fa856102120924a669687296205740b8805d0e9a135c02d80df09e22db4afa41098eba0b040fa80fb084207540a6843b021252c40ae816100ba1d3428690c100b60e8427885291211017621d83d30ab6001402e874482130b040a6843b049e0d2404381af0c4e01642768109032507560a6843b20a24b8c12786670ab613d401f85492cc106be0a684b50ab5069e11c8d5e8067010c019891e820f1524384408ba7e611643ad858d0d6a4b6459d90cd10ae136424c94070116041c1f4853d0a563cc41239328808f011c3a541a1892e179c24d41978e5607ea0c8c679032d062e1709110830f16142be8090828b05c4059413782e2057433380b2818f20ec0638bf281cb2dfc4b340d58ce602ee05981610b4102e67758f432bea068c4a48fc8815715442f280250b221d3c16c4061907217145e4404f835e548a023c673029e073c3084017802e19243a28571002e01141348039008e15f404887610c520f0c26b804f00c25884aee80ab00e6039c15590f70bea02e41838420815718a4117806307b901863b086290786135c27a84f309c601942068277079e170a027c0170ae201141348039008e15f404886490ec2135c384813709c6501c2064047802e192402285712a82430463580470e12138c0274047802e19240238742809f02ac6074047802e18a4023822f0ae2155c02780610be1011e00b86490e89005e02280170ae2550402380bb18d63fd46b340bb808a011c2b89541002e024426b85b91885005e02380450ae255048608c6b002e135c2ef40ab808a15c4aa084d708fd011e05580bb09e6011a055c0bb0ae2011413480390afa024400b80d50dfe02ac3a540d58e8a02ec27980d50cbe013c33940d58bae197c9f840bb8ae203943a280d50176011413480390afa024486081450a760e6c1a58fca81ab59ac06a857101cb197432f85d70be103562b884f509e601943a284f30cbe013c2eb85ee817718d4b3586070ae218d405d8cdf008a09a401c857d0122005c26b814501ca104c6d8841501aa15b40b38e4c828b1c2411c82ab0c2d039631a80bb0e12181c11c8321052e15c466f804504d200e42be8091002e4304072856d0a221d0c30b906d01c63932072c57d012205848af818b0746061c6068b1f16ea0bf456740bb8c6a011413480390afa0244072874509ea018c31e80ba81cb13cc27a8635068e1d2a00bc4d709c61b5400b8e9d280e039420840b9a056394c6728760808b06842ab8045017217a42eb865f0e1102e60d08571015617c202ec5570e821c24023c4f5068d01160d085590aae135c02380450bd21594860805c808b01140d085590aae117c0a28571078609a44f381f50172430448483a1126502e63de93c30325011e02281a10ab2155c22f8571078609a486080b923d2011c1cf89e703ea24ca023c55700be011a05ccfed278651f2022c1a1015615642ab845f0ae202e40228fec80bb017414940458aae156426b85f1008a017205cc1a10ab2155c22f814504d253641e184d721820d7c2ac839f03f214248d7819102d202e20c8c1a7032205bc2918698835f147c75341a18ae217ac2f784f509e614620cac5850af60d7452641919dae39ec0d08f24831705841a5418789463a020a2c26909a600ec3298571028a0f940c3818b0be22374027418b807617a43638476830f17bc3a582350bad051683683eb086a17aa055c55909ae13d4271837d0a9243040558293017715642a496612b2e00bc2ab85670e561d1411a896503ba12a2055c63d0e8900be01780aa80bb1c2466f805d08be500406e9621017618a484440ab8bca009486084d70b220b62037c06f00e215c45b680ab0596180c358925d0e01015e1498a5f030e0b640a284e302c6) (ReplayFast.packedGroup 6 0x9c45f78b1311d61a7c1ba87390fba268444a84b509fe08f44918635108605741d08beb040a4acc5f6403580fa000c03d92cf032646c4ae686ab03c631b46498b4105460dd439c87dd1342225425a84ff047a248c31a884302ba0e8401a8205256632420f1c07d000616d40c9d2cf2362573463b8c9717e6329c2bf84cd0546026400e823d1939007600e8ca323c618d4423866f00a502668d895cd058901ee96780032362573404c836329ba22bc157807b192e2fcc2bf81e280f74b3ca6e95cd236216d4649807b15d102668d895cd0325000e8d895cd0476000c04c8193872638b46a282168133000c2e095cd032601f42d4809918fd078e19691ed061205c40b28f76800716a40c980032b9a207c2e08bae800708ec03e875703c61c9c196909300061fb4359890883c7430443482af03c508ee2d4819300fa08ec2e095cd06ca4f8c35584450ea632ec63f8b5301322ebc1ab82431b2236fc3f488550dd21b0435e8cb118660f8465b4099ab9a0d949f18cbb09a212d40aa8f751062203c11e8cb101321ba41ed8250847b1acc26e423b86ca38b42cb95448327573411e85a916d60d94ac68bf904762c546c890ed112e1f740c9423b848657341ab91d7065a077c11d88e117fa1f0c1b786bf21c508f62d483632b9a17045fe823d204654b211ed5cd259e2fe4ab18ff521362f0c4778aca83272ff47fa85bf178501f60c9823d0b4601f213bc35721b901f687c807c8483328c26682a32bee3834a6b8c290c6a52fc047407d80fa090429391b1218202442a2827704fa326213bd1b100fa430404885450a4e09dc13e91b10b2e2e8213ece1d001a49c213bd1b100fa43040488277149a0d941ab800084ef17dc29391b10a8a14142bf8733131a18d43a1800d08b651e4b358b4680fb46c45f982412362327454683651ffa563404892150ae2329c2a28ff107b601f4266881d0002203c12c847484db0d5c12182a321be1e243f481df108641cc31a8e0c84831acc849423d8b5a064e0c991b12b9a16ec2e28ff5183d064eae685272362297a0c6c3ab031a064c1d683b71ef508de2d98a628463172452e40d9947e036452384cb14a508be4268836801f090c1ab87550d82132c151951d0d3e218c43590070f8a54e43fc91a30676508c221844708960efc15e82bb001e0d82115c37306f629fa112c37b06e62d4a111cfc70baa3ca2090c5050e6604820e9c4590dc613e20e5c5af173504ee2e38b9281a321dc78240a386b2401c3c18a010e261d92044c2a30d3e1afc12180f304ce2ecc91c92a52576021431d83bb03960efa041c1470e4101ee1328380806b00d4151869f0d7e01ec1b7824301e6099c9a08bb306ae48e495283bf0776218404280cd0276547401891050146258c7af407b80f639bcae6857480f757342da8ba6806b0d94041807b0fba225c3fc8891200e225442187c7006a0d941af89ef03a62ec2041c2bf006a0d942e08c9b0cf6171c641403581120d54151869f0d7e00d4041920d258e097c214822306f64a7441f83b90c7e04ec42987e1064d020e1aa808906f61c3c386803505461a7c35f875120ee268444a88970f8e210c42a87f928462384a8e808508ca0eec1df80d10446177201ac2a30d3e1afc3a8897111521f7439c8375064a225444987d30f8e210c3ed870f0e2600d4a11951d060603446d1808304373a94932408986ca090412183550d3e1afc1bd835f035a2ec45c3885b2b024b1c5be94990111085612d882508d1007631b8ffb10820072104c37705bd013e027952313d23f5202bc5c70b82015a102d5952b12081420440a7857e34147f58209014e0c5a0c7d35d031d082e03685ed0fda1e42100c2bf078d07ee1718c270b8230ea04ac75d03f60e8416383510d021a243498095097907ee1a788c30d121a4c25e41f38bca07340c1816b0042188a0f6c68b0261041639582c9020a1402098d22109ae04c20dec1bd03563b1a098c59127e640348298131267a34ac80f41e381ee002a0ecd09f0b92327c21e8c2483af15f41f141d58d8254720d7d147035906a635183590a35064e190835507660eaa0c6c3ab1e320ea41d78f7283172b7414c8a6e828b12440df81ab1cb904de1578961115e16ec07b413582125082089d29309290426994827b247618043de40fb8c9e01dc03986dd2b1218b42008205005903ae345872081b3133455140b38d0a0a42033c6e300cd02260598b4d01122d5486085b516b102ce0448b55016643045ac40d5a2020daa044c0d5169a02245ac874f228e19cc55781cf054232ac00540d58112133c5ac408980f60d4c06a8b0717662c5c35b808881ab03542da8b4c81ab1f3c03dc07b16ad02ce26b85c7167101ee03d85c1168501ee35f807b06a6257c583407b8b6a2d34b279487164a2ce41a9807b0d9624b203dc731165d00de21e909d081600dc89d84b90a7e49ec242407980f201c46e9806f8092155476e4033825a00ca026c005009a1c247e18005009a01ec38386b10e1219741608ce906a2414496785f323b605840ac8f690c6601bc2d080b322c23fd48af95f4816702cc3a382c1000a0134674835102ba199c384865d0c66056482891db1ed205842f9807b0e0e1ac432f8477259e03540c580d901f5035617581dd24324f6a059c005009a01ec38386b108ee1d741608421221e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc2da8b6a806f02d401b41238e6200e2069c0d321822dc2069c6e7099e2dac3a79147045206b4150800b01ce499a068c65b03d21852053c095174a029c5a582b901a208cc54695730121029e0538233012a2e941ac8001151a04dc14c8aef0dae0afc196966b0ba218d464e8cff111e0f5c0c481230122034c5f94137857e029c1198095174a0d64000800b065a59ac31a8653193a1cbc3bb888f110e06240488845012a2e94121823306b218d42538ffb04c22fca053c233012a2e941ac8ca701221cc45468431293e090c1518b4b04be002c15f81df0292328c91384a7014e0cb41e340a7846602545d28359194e02442188731151a527c5a5814919463fac1518889110e1f1c1219423013a0afc005887f09fa04dc939902924ba12740538367050217842c79475225e0ee20a4c233012a2e9465380910e622a34a4f8b4b2d0659d209bc09d012208cc1948bf328ae39346fa93731b463fac35e8ca281ab0d7c000409586be025411940d3846618d43298938812b528400040699dca257476f403f807e073c80d403f82f249a40318557029205ec01f872b068e01e43a2403fa4d205ec0b285570bca05242b480950e4a00fc16d80690e4e0a342fe822b01aa04f204ad2690bca05942b4935d02f6155c2f483a9002e02543ac800d228e1de46c691eb07e604dc06940958bca15a42f483ab03f20e7c04a829283f30d340fc8028875715a403180ef04e70a4c13986e3018e3adc72643a9a4d217946fc8420864f0c9c164434986922ff429682c8874730bc2e28c7a818f031c16c439b8b7630621c6c5c50b7e31ca1c5c7470c5e1d0a1c4c359127d0e061ce869507410dd627083f685bb0b74ac840198eb618c400c436f893a12546e2436b8b8e03da0d4c51f035107ee3988d4880df01bc51e835d057501be1ac806e8007000c0fd40ab800602aa1b2c00321f50d8e001863886c3000c88543518006448a16cc00305b1034e00180d2869f000ca1943498006206204fc003013d0cee00196928673000c5b643358006446a198c00314390ca60019116864f000c80943258006275a18bc003139d0c4600189ca861b000c661430b8006245a183c00312250c160018b488607000c59e42fd80062e0217cc00319710bde0018c9485eb000c5d142eb80063282171c00318d50b7e0018b5085af000c65a42c9800632f2163c00316510af60018b628577000c5d642ad800631f214ec00317f50a460018c308517000c57a428780062bfa13fc003191909f60018bba84e3000c663426d8006322212cc003186d09560018c3a84a7000c60242518006332211ec003154d08ee0018c268467000c6544217800632920f9c0030b41078e0018bf0836b000c545411380062a52052c0031485026e16b81ab036e3bd2037c00329fd013e164948c801300242a8918f1fea59940e681f303c500268a383990aa23fd4903918f2182572c0da85eb2b6e0c54188804f061a0024037809b02ca478204dc00324b6002c2f584e9042e06a40ca8a1c80df451c1cc8ff5231e15442f595b7061a0c4407492070ef21a1c344867921821d644c184fb00ba4784037850d046501be0e691e102f2026c436806f0225013e7fa918f0bd656dc07487790d0e1a2433c9147218205ec0b4817f0136013c4c184fb0936415c29c80a5053a3712027c0030bd610d4274925b009e002c01c8091042e15f42df8848836b000c8a3839902fa3fd4903877921821d640c180010b3608ec005829b0352287444e906323c206d40d8806d1c9d08ee34386790eb204aa10bcf03036a3a320f1c6ed0bd507860f08a3303c628ac10b8a270262170451440b58b32427420580b4842f07842e38a3283c3451c0f0420582c20e5a0f0d0c103c1078e001823d03c628c411d825104a628bc34d8217201a28a4102909b07c62882128c00303c628c42c1857714465564514423b84a2165411d4253a18208f2128c0030b96168410b823d03c6142c120c101080e190211ec5b5146508ee2d48a28842f16cc51242058dce07820f1c5af144d078651786bb141906a600181a88247078c358886904d23d9470381e1024616aa0f1c86904d23d9434582c482471b5c35884b708a61cb4091829483271644acd411b800603d465e85af191903d600185b50b8e31f206cc0032505035606a80d91c3e094c70d40d984b2095c7a440d59e9a3dec12a8e28813305f40b2856c806b16a4457401d81ea000e01a80032362563454495cd152600747fa85a514c102262e7811e806b43e400e80032362573401a8a831fea01ee2df8a5c806b1b9c00e80032b9a3fd406c807a803b007400191b12b9a00d403ec5b5150500d62e0801d800646c454695cd0b61000e00191b1012257342cf4003a1f2563401a80032362046c00e8ba100fa3fd42da8ca680fb46c45f784c523623094ae6860b194e01ee0e480d4803b0a8c0018035023601ec8d8801d1fea16d45d2401d800600d408d807d00f602247fa8bb3099a15fc34f91b118ee007464e826d16960264ad886bd0481026643587f908d102268d88b691fea090c1ab8bf30a4a1afc1339341011218d43e18beb0db241ca03dc00300f6451c04c411ba36257345f48b9d19262ecc64b8ff5183e046c8a38ae8806b000c9678035213601ee8d8829a806b000c967807b00fa46c4ae68193006a) (ReplayFast.packedGroup 6 0x77c2c8964f095215ac7de839d2822489457d40af94ee29746cf8a9080f70014057807b0182029c1bd80910e62033c43f8ff70b92427c2e38a5b150e29d421e803703c2138cac08a88819f0304048873100f600143b5963d149a09a454440c589da073c0e6817f24ba1952060c0af000a170453987310af6008404f87eb148902ee2a891da80f702bc03d8a970b822a0a03dc0af0b5216d40534049809202ec062807a817702dc02480c103c202ec1b9849f0092001434d8ceb110e21fc4458843105a1fe4062811f117222f406781c70386523c84d8a192a4a50f4a6b87df0775033e002830121362862062c5a9009102de02480b7017716a454940b780921a6c1f185a9147902be02490c11fea451c05786bb0b7e2842057c5bf14c1027e1bd836d148901f622c826a8093012402ec07d0d16017204ac50b2006402c0aa857122f9017602e85af0b663fd452c407d872201740f0807d00ba07841c880050a164b4c1a28101139a19042b88155080e031443f85b309fa0cf451a407d8b5e0dcc0028a390572430453e869b001a1d0c53286350e621604aef958322fe1fcc33881551a6609849f088ea80bb0e448a3805d0b2243047fa954f00fa28442e28a1480fb1aec03cca610b8a29f202ed147143228f402e90c10dbe02bc549405da28e28f452e90c114320914a928a9329220c8c3e6404f87321df2025c731023d0126024886921820a6a024c0212a8d00b6002800080430354002c1af06aa00b400d80050041006e02d875d065a47b48eb91db2cd607d421f804f0ab612d40ae8666800b06bc1aa8005283206bc00d8005239e05741ae8119005a0b0406c8a6d0cce0924024817102ca05b41ac8f4305ba0ed4a2e81dd205e002a024c1af00360d5400291cf02ba0d7408c802d0eba0b0406c8a6d0cce46ac80b833303be07ac1a986090c6a1d0c312874d058a1b8c22780b70981001600d802d000a0464218829b055e002c2d39524800b00b408c81af06aa012402586b1000a016c3ae8727065a47b4949805d24ea12d4167809f21e6124a02ec75d0e4e05740b8816d05960dbc18e94b680970d740d7801b00921ac40168119009615e4162404ba9520934127866714d901260d7802106aa4e848f6830902ca0132010c1af0036473c0aa811906ba008404a8a5520c629ca010c02d02320d742e0807c80374304016801b004215c40d780c102320d741aa909b0bfa2a0c0f08a1915265494361811f03e61cc42df907f14ba18d41b08049096a08fc28780e102ba125454883d906a501262dd8a76806b01e482c401b8b5206bc08c835d0bfa006c0108355213607245448a170b5e42e453a888b096a14343fc815d02e2176c190820880430d740d780c121360abc025804906aa016c010802d0232036401a8ecd035e426c15781c903763c4c96e8e70806b04640d78049213600d2025c049035e03041aa805b0042426c016811906ba12d415780d9009603dc2d188ae80973bdc0d88ecc809306bc060835500b6008484d802d02321d741ae804929620abca9286810d12036472287e5216d01260d7909b018200b408c835d06aa05540248a83055e078450c8a932a4a1b0c06c811f2b9e1cc44828211152241fc4258f570c3a119a024c1af023200b40ac815d02aa17f4281909b01820d7454182af06a6078450c8a932a4a1cbc1b983d91a7a2a4406c8a4f233e3e142df854314b900b60d7802d218207e2021cf1b1d923b0a016c355035e0464025802d004a06541ac8f43065a45ac1da91cf0172002a016c3550176016c160875d039e00b412493a1296219b40ae815902d605940b3805d1dd63ab415a8e370092010c096800b082e03ec0678fef201e08647b840bb809a00b4a0c8249129e52c2025c1af06aa02ec9d08355035e0d7408c8571031a473c0ae805b0582012c41782e502ca17c424481e70cce04f2025c333091217c40e78063009502ee1aa81af023200b405d419582b2500a0c6c119035e065400d857d06d100b616081cf039a06348e794a902ba056481b805d0d020934016804903de19641f29014831b1d74393832d23da4a4c0b2817929620c2425a86810d2643cc0d040bb802e0abc0d7857106aa0cac8e783a1031a45b42f8954b01750cae0d782c102320d741aa832b065a04f4710874500f216f424481950f2904660d7835502310e262de85510d1e100c2eb4359a2b63d0a075c75b065603aa0d7c35d06b20ea451e839b06b20d740d78a450b820e221d4c1af06b20d742da8a448737164449841afa18206bc1ae8359148106be1ac86e7228e1aec0d7439386ee06b21c6c16103e504862fb8120870b0d64366825f10fa21fc3868764869b15ec8ef40098efa1544004822885b709a41e184d30076194c89084370e8a46442ec426199de44fa12fc245070a1b34871418b8b7e0962060c8690181051644c818a81830e4c15781f925564d14a7d91e702d205740608145040b00d4a9241f983f2426c7fa8205055e0a6c2df9021001507e612f81f90ef9097e1028ff504be232c639425f9fea08141c6839a83f315440fc41e983d209b20fcc0090ce507a62e2825883130d7c026414986ee0dcc555413790861f1c15186750cde112422694232a3a52cc84340d384560e7478f40b581a62dcc09b80b503da20ea09bcb6901a617045b940b581a6)) (q (ReplayFast.packedGroup 6 0x40941af8bb8806b022c00280930b8200d406288910f06028a062c1ed06f60762056c0050147421400340358116170404981ed000a1cc41c7955717420d7c160855100b600d41c48c25021a001a050c009012702ac5d5808b01262bcc0508383000a028c8ef87f310fe13f49f2819f219e2a4a049c08b012600140558bab0142477c43f84fd015a21a45a78797067a31ec0aa89cc815b022c00280ab17560284a398c92812702ac5d580a1011632ec24680051be60e148ef8b4f15e621fc7fb909f19664e949138cad0c6a29442a6815517f24f8404940ab8042022a050c571011615ec649858517f2556463d83a31fea171c65d408b8116085c0c5808b042e3fd42e082508117022c28580a104a202ac09882f90b66090412c40ab8d16022a050c08b0b6a07b417c408b8142022c12840a18b8e09b2045cff503d101fe03f8f1f037e397a03fc1ab1ced01ce055865080d7053467a405d85820b92026d04f23b606942f6402b80d2373c1aa802b1e520ecc7d0805d02ea05b402680732aaa03fc03593d7021224ca039c2391b9e056c03f8135126501760158f2907663e841aa807302b6017403fc0eb22d501ce03f802b00e60134b00805c80ff00ac463407380563ca471880cd07663e84034811105c23d44a0f808b00e6105c050815f00fe453434b93c31ece0504335812f1db50286088806901424f0c8fd95fe814300ac79483b31f4238c4170941f1ea20444066807f9d0201fc050879b0f7223e47b3830f1265022e0a582391e522a74462402b80560d54034816520c23a8c0b38e3102d63f24002808b0b961df42eb80ad018a11bc2388fc5086a3efa062c253016717040f140ad9f92118c18e8fc70272147c2c5810e811700ac0b2804d1d46059c718816b1f9201a40738355206627d419c8fa125263b6c2318db72bfe1ea48e08e80805700ac0b583ca805705940268ea302d63f241aa802b0046176c00881a91f8d01360348355052e46aca0c8e132cbe0132034c00b016638c412b806906aa29c4794814f000a03143be81cf015a0324001808b03da0954065c5c504fd03263be84df09c6259411e801d11b6170410981b4815b01a41aa8a711e5202cc718800b018a00447e395e30bd63a8c0b580ad1dfd0316034835514e23ca45918fc5001602cc718825700d20d545388f2900223f1c2e980c481670d545388f2900d200140088fc702f23a8c0c0816702723f2477f82630a3e1eb43f785cd0abe1622056c78f23ee032a034c3b11f41019e52f822f08b22baa019c0d900d100460598011046a00ca030c5c700c1017e1a88254802302cc2a880c90022033c06480b302a2155c0e789650bae17a43a0805f0e12004401f85e50eba07e416683a1079603bc06b816701b61ef4056819100ce0a4a06dc70903f20e8412482cd07961d7419b82930dc612040728ea9164e392c3528a1a81af17a42f28272819f551c1ce401180220326059832f0067155c2eb401181660044073823900c5004600880b3007e17a40648f511d46002c10f8fc501ae373c3a087ab1f963b6c214803281931df48fd822a8023597c059877d0bca00440058fc9002e0dac2184011acbe02cc3be85e9069653ec0a480110efa1d0438485b90861030e0a2800a81674a64851874102a243c438480cf043a07449c893670186002c18980c904ca47ec0598f5d0102040c196822b0f923f147e58e311db610a4113803104ae08341c781170fad03260a890f10e82033c06d804102a243c400593672722087408183a7001605446e78fcb1c623a0412b807f01920a9c3cd81b90f4e11040768edb02ca042c75140db801600f410683a702050366437847108d6382a067c0cf0206010485140af81d202ba067c15103a2039c074832d0e82033caa3839121361c24102800a819f039c1aa87f5073a0e843ae85fd11e6473c160824902ca17ec0ae9037019e0a3c07883d11f15033e37182c4818b001408940c18356002c79483b5000102be07380db05e5027e00b8fa300160edc7a181cd039e15249f8408b86a207b40014019848e092c00c407b8986388202ec1bd08ad01162df82f6800f017402280070de5017603d804503da001c2e38a64808b001c03d805d14e5001e03d805d0eb600143988007245a1dac8ef81fb2c7a15c404f8045152e2954552808b299e000491d8173018a41ac0419136808b0014003876b23be1cc4b1e80af0182011452940c1800a001c03d805d245a1dac0fd91df0ae2027c057808b08f502be002807b00ba001c916876b23be15c44b6809fa01a027c0f68230813f2a5c9f98a54800f1cc403d805d000e02bc2c085af1502033c04f8a45018205548be82b70cf5033e0b080c1a00608da057c00700f6017454b81ed000e01ec02e8a9700f6017400394ab00f601740038a810a0a0014000873108b2164484c964f0952064c2b5872b148a10c40b4866502c608a40f084df09ca106410180650635001e43f8ff70e6201ec3ad837b0b92427c2e385b5015e07b452c8a7b08b21b6c0678a7d0182138caee800706a65844547883907b616142c88fd0819f171c1bd807b03da172452c80050d361c7c38c84590b22593c2b5956d1471030643f8ff70b8e0dec2e4807b213e16d405781ed14b229ec36d84c325da116402e875b14fa001c1a99611151e20e41ed85851842) (q (ReplayFast.packedGroup 6 0x3617d910f0ad9002604585910046052c004800d071617aa011c08b0952009c2c881cf0eb6008c96593f303fa40142a889f90cfe1a4c0c585ea804712a403183a501160b0c04480232aa61644a0380a1008a176c172816503d6277407640a180c60e9404580890952008caa985e923b60e7405e40638116022425480232aa6009c2c8816902fe4b64a1a85690ad64b2c33f80a1008a018c8878061006606ec0d88dff1d06395a031c1cf01a2175c03186590e9102f60d98e8103763b6a045c08b0b2215442f7408b8952008c2c88089011602f406f85f080c3018441c408b83ee16442548027285a17ba044c13101ca0224104813109ca137c84c872b095258c415981e701160d1c0b782e88263567c044d6310b2242640b481650e56028402282e680db0dec1b982bc808b00442f5402d8b82171c18281310605003e007814b008a0034020802c808b01140a5874723b601b491581ae80db052c8ed800f005a1d1c3ac877d00da3fd40448177053e06be00582a303c102260a591db001e1d1c190877d06ce01147fa81e105464a740058731035e0222022c14b01920112007c14b0192003c022c74f23b6551a007c14b01923fd411d804502963fd4007824b05221a2c2e282ac8497133c0a5400f86da0c2c18382c705be003c0f0423b857616cc17e404582963fd4022824b0e9e476a022c14b1fea08ec0228290847709342d4823a849b03242d482f5062e0c441b6800f0369092e18285bf058d06fe1b6839282eb05d4176419383221d2a0bac175032605b40df83e7003109262c1852c805300a40db8248819707340c8804680bf017c1a880ca8493246477f4241a26e3abc1cf839d0512122a11bc1a7033908d63129348834b06943e44035873e0e7418a803484630b24114c5a90465089e35f869b0fa6560439b8b0080930a0c1408048843f55e416f421d8a1655bc95f40c582c24abc0624035ab4600d2064c6e7019108663739260815f02bc01a409f813e00d210bc3750069084e373838880ab015401a4211870200d20c4c1890069083616d803480131b9c004401d8dce0072104c6e70451005e00b8034840b1b9c3474107820e00d2023c047006900be017803484071b9c15a412b8dce04aa00fc01f006907f626b803483f733a401a41f99cb200d20faccdf006907be4ce803483d332bc01a41e38dce2a120eec6f90069076637384f6838b12fc01a41bf8e5200d20dec691006906e622f8034835f1b9c75a41ab9eca00d20d4c4770069068625d8034832b2aa401a41939b8e00d201dc03b006906462a48034831b1d8401a418b8dce12aa0c0c2b1006905e6863803482eb24bc01a417384d200d20b6c8e50069058e334803482bb53a401a415b8c0a00d20a7c37d0069052e86080348293180401a4145a6c600d20a0ce07006904f687380348273134c01a413591fe00d2097c8e7006904b6314803482333d1c01a4117878600d2088c6430069043e32980348217192401a4109855600d2082c6fd0069040e36b803482031b5401a40ff8da200d207dc6b1006903e6356803481ef197401a40f18dce3f9a077c4f1006903ae273803481d3138401a40e789b600d2072c4e30069038627a803481b70aa401a40d989d600d206bc7070069033638480348193426c157800b006a0cc4151800680370d7c00d40c5a3ea0c22061c005241902de002885a8157001441f40a18bd20e2a049d45706c9022e03880f880f30014861405b86be016a02bc1050389013e3ba80568093335c1a1401f8e46007a01ac079009e00d4634804903f2167a024c03500f231a4aa38035009201e62e0804f815601e404582ef012609940274093811600d48a38adc8117022c01a8c41006a171c634408b806a024403c80350116001428589cd08ba17f40aa900517160cf42b890ed1116482c537407980f2024c345838e812700d40484079806a2cc403c8035009331a401a8869009101e601a85c71881012615780c2806b024c01a85a90116160439880050eca222c3fc81c900921ae49a28367077e01e40508ba080f3022c01a85810e6200143b2888b0ff2072404985a90d724d141b383bf0b960cdc03c80b7071d01e643488ae8093022c01a85810e6200143b2888b0ff207245bf836d077e024c43f84fd00f2172c02491b323460e3c0aa8869139a03da05bd1b3016d02861ca88ae812700d42d985b50116001403c85cb0cc2322c61c807d000101e62d78035806a01e42e380a0806b01e401a809301421704639409380f200d407280790142171c049808b0b22001c03c80a1070e00d40458487176e51fc60c40b18d9a028e4af800680f3024c05181f90aba02c403c91471fea171456a40798126028c132807902aa0e5c14d40799fea00d43be836701162edc03c40b1812607e4051877d06ce00d46398b97072e451c0aa918f1fea2b9c6438c190d9202c406287e90fa203dc90940c58116217453e40a38116024c01a949d03f21bd2050c03512ce024c29d8bb906da028466280931772028c1c782bf0eb60134b358727065a476c1cf84330a220c6c21f81fd04060a242eb8295226d028e04585f9006a322c282873128f2001a050c08b000e024c2c88bb9006a322c282808b0e6219945db8431071e0554a3e93f6806b024c0f680350142329c04580050002022c002834d10fe) (ReplayFast.packedGroup 6 0x6c34f82a3004e004c007837b0eea17042e485b5000654cc17b802b13421ce439a802d040e0baa015c6350055000e001853b052100ae00785b50b820d5401380132a660bdc25a805b20b2084c2de91ed02ca3882013c00500370354009c00f0d7e004c051801b001e009c007837b0eea00ac1ce803d00de01a40e4808f1e5100f6007801b0002079407a4031843e044a015c00f00361a2c07a402783da02241a840138026006c00785b500120aea009c00500260a8c00d802700120004005813f010248da013c00f000a16d41bd80090002047c8ed81e50e62089a00dc00f0036004c2e082a306f61afc17a80910e6216d41dc80c3173a013c0e0807a8037006c00380218b8206d200dc37b0d7e0a8c34f895f04ce4d040798bb306ae090c3f888610062170495283bf0776547418b80850386071c10d4013800e0292007c061001e001400d800106be001c151800b011e0084398908510fe13f401580390692004c0f2803d06da2edc1ad825b253a05540ef82b706420f1c013403d83962eba015c00f000a006c000800706be0084842888b0ff20a8c005808f00562ebc0e487931aca0d9c026822a8057003c002801b0002001c1af802106da2edca4e815527c2029a010c11f011a2e3a00dc00f0042006c231800f000e0a8c002869b00561d9c443887f11161f1c42184fd0ff200f45c789a907da0db412191a301120eec1df88e1284630440e1822103aa1324310403d801e001434d802b0ece21fc41688870036118c00385cb0e6200240538137285606dc0cf83b88057003c015857b0012029a015c01b0b36118c00780070546172c0028b8f134a26a41b682430056304404480a702ae09dc87087e918c21f1c35a9423013a514a015c2a3000a0db43fe87f3077e071c0e183bb10c61a6c36085bf03aa132416886ef0b0d006e0078007054600e401080090027003c002869b014e061c22281d70ece2e3c44580130ff2017a007c2e30056130c00d803d040a08f400e82a30016012401c800f098e1d741af82c10a760374a8a8255012638448e791af00e602e2024c01b0056130c228803d816a006c0e78049007a0afc11b817b040501261af82c1046d00f615e81c104fa278c11e401b816a023c16481c90056133401c84cb04aa130c00d806d017a3ca414382812959006e16481c91aca00ac26680390996095422784c3003609f41a0836d1e5204ac1409364805700ac16481c9007a012400d827d06da01e405a808f1e7a3ca46b284a704f20f7c7a2922705fe47141a740b580160a8c11e4079805600f400d82c903920a1c1a082a10432002a024c03d0056006c007403d80560b2401e800f11e616a4053403d805600f49578230807b00ac16482bd04fa0ae410a823c805702cc01e806d009200ac1ce8fc50aa213a427786328057012401e806d06be0b048e78001047a056401582a31ed2002c07880dd034e08dc244903c809300f4036800f06be0b048e7800102b200ac7b4823d0546002c06e823703ed00f601e8079001d00f60598009047a007415195150006002c13e84d9007a0db40248fc480f30d7c19691db274247b42a8803f24823a4202fc1b72909014e192825504fe16dc053403d8b3609d201bc5cb0235003e0078037007a014c01c84cd0b96017c0e48fdf03c63d0202fc27f0a8a0b8a029c03d007200dc26685cb001e09f4029875b0a160db402f938503c60764801900d044605c4a9b802280bf3f14345839c80a7003c1148036807b003c02980370b9600f419d800080a7003c01b85cb047a0a8c935901b246e002a01bc00f0592014c35e836304e20224119805f006e16ec13f405f801e0b2402986c3050e1af41388363216a02ca029c00f0592017c05d800f0592017c004827d0006002411980390d3a00dc13885f905c601e47624037807200241198445006e478c1f082e3098618d4186809300a5017e007805e8167002416c4079848608f202fc27f00be02242dd8232807300e403c8253012b052c030c0c9001f003c1779546807300e401080b4807300e441c80b300f201840638bf301120342030c0390166018201cc33701660c7c03c80c717e600245fe80390b662f2201cc0390e6202cc03c900d012a400c0b882b902ee47b458e40d18b5e2ff2059c0b30295031ea4e80388167048c06480b5001e527c00340798b6a01e406385c91786171c2e088392a662fa203cc07903fa20ea03cc0790166048c059869b016e16d42e385c900122fdc41c8d9f178501e606880b30eea00141bd85c117d61cbc03c958117da172441d8b1301fa10f45e040d186f600e405980c70e6217042e385c9107203445e080b30d36001405b958117da081c58940d182c207fc22a40c78b8220ec06380d1016a02cc00481fd0e2a2b22063c0d10012031c05a80b3107617042e48bc1216a2fb44ec800681a316d42e38839018e1a2c1fd40c781a2078406380d1816a02cc0918592818f02cc05a8a1f13b2121c58c8b0d018e16b42dc8b1500122c4a063c13d107102f613282a10742002c10c8f28816702cc2da829c8167002405940a1834a4d22047d3910339022e2318339023e16141a4811b0b9240341484063866a08c2022c5e90012052c0fe81910aae041c14980c7045a0404047939d054a3932013cf4303363c0c0cc87bd031e3baa011c1290739)))) (q (q (ReplayFast.packedGroup 6 0x1c0e487470082069402a82f1272202640ba81da8063009c0198031024200f2015c045004217dc0138033005600c401e87330a0a51e40168057009d00ae00181fd0042009c015802d00ae016a015c00303fa001c01396330065008e00181fd000e009c01985a50a0e008c8dd802a804f009c0258089000e00dc34580268097008c01380090b66001a015c13d0055009e0018027006207f402d40278a4e009a002c0050095014e04a8052806f025401b405b812a018a02cc095048100d604a803480af02544794055812a034a028c095014d013e04a82d8809b02543bd404b812a0cea024c0950651011604a830c807f02541cf403d812a0b8a019c095057900c604a827e805b025413e402b812a09c2011c09504a9008604a823c803f02541194019812a008400c816b030605f400f8029058a025429091ed0739006600f802b0042000c0038657003224cc014914f02ee05c48a680cd035201c43a082ec80330254010802d0b2a007c2b88003022e00c400c913702e20e342b18022806300840168595000e00ac32b801f0006419c066874100620e341374031812a0e741cf828906fd00b604a82c4803f0254010803300560084001802d02d627d40a181bd03e6007c2b7402d800e00ac0018117005a026c0508656805b001c32b8003022e10ca015c003022e00c401581a5012a000c08b802b087602fc01080312d0e24cc01680338b2a0b12016c09503e6142c146402b8062000c0168133005500b601687110062008400181170e8e19b40cb867b03e500b601880210006045c07780d908fa02fc0158051005a04740328192805b02540018211118d00ae0f790e4804302541628345045d007e3ad850b0e41006600c91f92be900660b481831175001e04a8007000600ac016868b0235001e001802b005a1a2c04a8007000a00ac001802d0eb6008408187270a06144c288811f00321cc400f803906921dac442881b006632c4a60854c80671d6c07c85470849001e002803d11221e0c0198006807b0dec0018021005605042e3951880570254015811b012a047c001802d004253340158731007a00fc5d794ed18fd00fe001802d004253342c9813a807b02540158b530b8e2cda018c095045d00ae018802b000600b4003867b056e096c876888b000a00ca015c0950062000c01680070d5200aca99813d175e2df402580b680570254018800700562ebc5828b7b00960432015c095000600ac0164031812a000c01682c900620aeca9985c9052100c604a8337073a0b241128003005a01bc2e4829116de400c8068cdd00fa00e410e804526e612c47d34021812a00fc0188021007a012465b804d16fa172461695330b8e31e2026c095016232da024c03d000603fc0248111025e18ac0b694270b2a3672024c095007a008401f8049072232c41cf8377000a000c0c6812d02161d0c67d8f3510e20104040813f297200440358eb2809302c42e485c707222dec6cf8b92807f02540188af115ee00f42e385c915ca367c5694031812a0084002803d00622bdc1bd909f11221e0c01f81ad255e001c01c8249241500fe04a803100422bdc4ec8a18806300f41c8803d004200140188377007e01249478039023e025435385f9000a1cc43b580ab10fe2ebc4198c32809302541cf803d004200141bb803f22be011428592d30072012412481151e4d012604a803901163eaa022c17702d601fa01fc0952a664ba403e9003073e3c7c03f93c3018100c61bb8095007a00ac04a86c90c360084002839f006231fc5d7809716a60c64a5c40318e6a41dc4488783015a047a010c09505920a2c1bc803d00420aec01f82d7213e22543e8811306e200c201fc0950592000c09681f10226097439c8031818a0b7a010c0950516091419b82c906f21b3401e806f022600c412f923905321f0c1dd8321007e165401c802103be080201fc09505920a2c19b806f0d9a00c401e803f0e320cfc0aa868b012a51f4193403f812a00f4164828b066e01bc366803100ae044c14c824506f228041cf9464807b000c016c095005a297a019d085023d00b608f802d012a018c39885c115061aa405b8c91027a145a016c095023e0b2464b949d000a2ebc3ae85bf18660b0425a808702aa05240c28038803b127400e4027804e025408d402b818a23ca013c095016500460088003004e062404a8117065a1eac12040278006054c0088027087601642ad814f002e0cbc092867c804f00ac00181530e82033411c8095004e00bc80d8cf500cd00ae0018153086e156c0b9820d29b1009e0018741019a07d402a80391c9a038c881401d9c9a00e200dc1cf0195005600a8011007e20ba00ac01d0036000c0139349005605cc00b802f01ca065401c80a929b21ef4019887b03460052015c13514bd009e00e875d01063aba010c6ab1c31007600d80030042039c07580e901ca0074013855b067205340a3898505a9009e00d80030042039407381f280430074001814b14be00bc2f8401d8006006c0a8875d02c602bc934802f0089006e001814b0525004e07b8557008d003e30981388007006c0078003004e004ca6680208037009c00e4003804e003c3ba80030166000c15180270026007400580d501e2023c1aa93a1024e03740fb40038546004c3ae801b06aa000c2a8800b011e03740d281f68007) (ReplayFast.packedGroup 4 0xfc7e4400b804200340af81610016008c003800f004e007c001801d28921ef40b381fb03d200d4afa401f800603a4010875b201a001c0078027042e1d1c041820f0cf90036a3e80208017000c01080230016074c07c800c8017000c01080230016042400f802b01f2001c1f994d900ee07442e7402b80061164080875b0ee60a14b258294803f000c005810901b600840b084590eb6008c003800f004e03a408281dd009a0fcc01d801f046a1b1c054400b8016000c0748021004604040a283f28017000c0108023201a057c01583d7000e003c0138101019a035c31a922901f2002c71b90951fe63d4a015c0030cee440ca2481c50341008e001810101f616540114027800604042b88583007203ec011c15b023206ac0ae818104f6091cb26829503a5008600385b50041003e00385b5001d008600385a900a1007e0018101021e07e410b874a801f007c0108003022e043c01d80f9001e0b4c3a240218006007c087817902e6006200fc031009e000c018801f00560c84013803303fa001c010802d0582248c25a835f00ba46ac11f8f69007a3cd40b881650ae6072402140218062011401080270066364415c87e7007a007c0248733004500c6001802b06420084022802700661d6c1c880cf005a00146c887e7006207f4285867b08ba)) (q (ReplayFast.packedGroup 2 0x3940028052800f17bc00040058006000400985d70049000600c80030042002c000800502fa02bc0c190330c8900160108001001e1d6c00280cf04160162002c0210002400cad680290136144c9654001801e002c0038177000216d4002400f87220082005c007001e0084013800b001a5794010400d837e) (q (ReplayFast.packedGroup 1 0x5c0098007002a0044017809f03720032003c0030002011c00380e10321001e0008003003617ca002c0010ab2000c00081cd00ea07f42f980070012) (ReplayFast.packedGroup 0 0x40048003000207f40008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32563 : (runProg 6 (evenMask 217) (s32563,get4 s32563 0) p32563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h90 h96 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,Z4714,Z952,Z952⟩,⟨Z1794,Z5697,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,(R Z5164 u86 86),Z1163,Z1163⟩,⟨Z1957,Z5802,Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4330 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1366,Z5422,Z1366,Z1366⟩,⟨Z2082,Z6114,Z2082,Z2082⟩,⟨(R Z2906 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4530,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1566,Z5540,Z1566,Z1566⟩,⟨Z2360,Z6414,Z2360,Z2360⟩,⟨Z3317,(R (R Z7651 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5088 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5726,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6821,Z2635,Z2635⟩⟩,⟨⟨(R Z249 u14 14),(R Z4134 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5186 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u47 Z1982 47),Z5830,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2758 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4368,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1394,Z5456,Z1394,Z1394⟩,⟨Z2151,Z6198,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z7447,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4582 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5562,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2395 u106 106),Z6474,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3380,(R (R Z7704 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5111 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R Z5757 u106 106),Z1871,Z1871⟩,⟨(R Z2692 u60 60),Z6901,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4166 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5234,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2029 u111 111),Z5859,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),Z7194,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4408,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,⟨(R (R Z2241 u111 111) u123 123),Z6274,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u124 Z3098 124),(R (R Z7482 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R (R u32 Z1631 32) u64 64),Z5655,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z6566 u64 64) u128 128),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3505,(R (R Z7781 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R Z5144 u86 86),Z1100,Z1100⟩,⟨Z1919,(R Z5778 u106 106),Z1919,Z1919⟩,⟨Z2715,Z6937,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),(R Z4214 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1328 90),(R Z5276 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2062,Z6010,Z2062,Z2062⟩,⟨(R u117 Z2847 117),Z7274,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4490,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u90 Z1533 90),Z5505,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2320,Z6342,Z2320,Z2320⟩,⟨(R Z3179 u64 64),Z7588,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z877,Z4668,Z877,Z877⟩,⟨Z1736,Z5675,Z1736,Z1736⟩,⟨(R Z2480 u64 64),(R (R Z6652 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3587,(R (R Z7839 u64 64) u128 128),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,Z4730,Z961,Z961⟩,⟨Z1805,(R Z5709 u106 106),Z1805,Z1805⟩,⟨Z2582,Z6756,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z5168 u86 86),Z1172,Z1172⟩,⟨Z1964,Z5812,Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,Z4344,Z436,Z436⟩,⟨Z1370,Z5429,Z1370,Z1370⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),Z7419,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z697 78),Z4546,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u15 Z1570 15),(R Z5546 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2371 u14 14),Z6430,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3341,Z7661,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5094 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5731,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6839,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z263 78),(R Z4146 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1215,Z5208,Z1215,Z1215⟩,⟨(R u47 Z1995 47),Z5837,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2762 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4380,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u90 Z1422 90),Z5462,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u47 Z2194 47),Z6218,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2943 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4587 u106 106),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1609 32),Z5567,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z6492 u64 64) u128 128),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3417,Z7736,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5128 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z5762 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2697 124),Z6908,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4176 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1276 121),Z5250,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z5871,Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z7217,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4420,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,Z5486,Z1487,Z1487⟩,⟨(R Z2266 u60 60),(R (R Z6292 u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7503,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4634,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1689 65),Z5662,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6582,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3534,(R (R Z7793 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R (R Z5150 u86 86) u106 106),Z1135,Z1135⟩,⟨Z1933,(R Z5785 u106 106),Z1933,Z1933⟩,⟨(R u53 Z2724 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4222,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5285,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2067,(R (R Z6028 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2865,(R (R Z7286 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z681 78),Z4506,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1554 32),Z5524,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2344 u111 111),Z6354,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3183,Z7608,Z3183,Z3183⟩⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨Z1750,Z5680,Z1750,Z1750⟩,⟨Z2498,(R (R Z6670 u64 64) u128 128),Z2498,Z2498⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,(R Z5062 u86 86),Z968,Z968⟩,⟨Z1815,(R Z5716 u106 106),Z1815,Z1815⟩,⟨Z2602,Z6779,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R Z5173 u86 86),Z1179,Z1179⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z7037,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z4356,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1379,Z5445,Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z6162,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z7429,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4556 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1590,Z5551,Z1590,Z1590⟩,⟨(R u78 Z2378 78),(R (R Z6448 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3355,Z7674,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5100 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5736,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2663 u123 123),(R (R Z6855 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4152 u86 86) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5218,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2010,Z5842,Z2010,Z2010⟩,⟨(R u117 Z2782 117),Z7173,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R Z5469 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2217,Z6234,Z2217,Z2217⟩,⟨(R u57 Z2952 57),Z7466,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4594,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1617 32),Z5575,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u47 Z2409 47),(R (R Z6532 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3424,(R (R Z7747 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3797,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,(R Z5132 u86 86),Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R Z5767 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2701 124),Z6917,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4188 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1315 90),Z5260,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨(R u117 Z2833 117),Z7238,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4475 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5492,Z1498,Z1498⟩,⟨(R u124 Z2274 124),Z6306,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7538 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4644,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5666 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u47 Z2458 47),Z6602,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3540,Z7804,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z5155 u86 86) u106 106),Z1151,Z1151⟩,⟨Z1942,Z5791,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z6978,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨Z2072,Z6074,Z2072,Z2072⟩,⟨(R Z2883 u64 64),Z7299,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4514 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1558 32),Z5528,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7629 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨(R Z1763 u106 106),Z5685,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6686 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5066 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5721,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2611 u122 122),(R (R Z6792 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4122 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R Z5178 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1974,Z5824,Z1974,Z1974⟩,⟨(R u53 Z2754 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4364,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1390 u123 123),Z5449,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2143,Z6174,Z2143,Z2143⟩,⟨(R u57 Z2922 57),Z7435,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4564 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5557,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2388,Z6458,Z2388,Z2388⟩,⟨Z3373,(R (R Z7684 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5106 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z5749,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,Z6884,Z2678,Z2678⟩⟩,⟨⟨Z323,(R Z4161 u86 86),Z323,Z323⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2025 u111 111),Z5848,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2805 u86 86),Z7184,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,Z5475,Z1464,Z1464⟩,⟨(R (R Z2236 u111 111) u123 123),Z6254,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),Z7474,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4614,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1627 32),Z5583,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u47 Z2413 47),Z6550,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3491,(R (R Z7765 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5139 u86 86),Z1093,Z1093⟩,⟨(R u117 Z1911 117),(R Z5772 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2706 124),Z6928,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4200,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1320 90),(R Z5269 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2058,Z5990,Z2058,Z2058⟩,⟨(R u117 Z2843 117),Z7261,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4480,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),Z5498,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2287 124),Z6322,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7576,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4652,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5671 u106 106),Z1726,Z1726⟩,⟨Z2465,(R (R Z6628 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3574,(R (R Z7817 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,(R Z5159 u86 86),Z1157,Z1157⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨(R u117 Z2737 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨Z2078,(R (R Z6098 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2895,(R (R Z7342 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z689 78),Z4522,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1562 32),Z5534,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2353,(R (R Z6400 u64 64) u128 128),Z2353,Z2353⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z7642 u64 64) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨Z1787,Z5689,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6700 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,Z4716,Z954,Z954⟩,⟨Z1796,Z5703,Z1796,Z1796⟩,⟨Z2560,Z6733,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z181 1),Z3875,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1164,(R Z5165 u86 86),Z1164,Z1164⟩,⟨Z1961,Z5805,Z1961,Z1961⟩,⟨(R u117 Z2742 117),Z7012,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z5423,Z1367,Z1367⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R Z2907 u128 128),(R (R Z7394 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4532,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u15 Z1567 15),(R Z5543 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2362,Z6416,Z2362,Z2362⟩,⟨Z3331,Z7652,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5090 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6823,Z2639,Z2639⟩⟩,⟨⟨(R Z250 u14 14),(R Z4136 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5188 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1984,Z5831,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4374,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1399 32),Z5457,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2154,Z6206,Z2154,Z2154⟩,⟨(R u121 Z2940 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4584 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1605 u79 79),Z5564,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u47 Z2402 47),Z6478,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3412,(R (R Z7729 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5113 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5759 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,Z6902,Z2693,Z2693⟩⟩,⟨⟨Z334,(R Z4168 u86 86),Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5247,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z7198,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4414,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z5482,Z1479,Z1479⟩,⟨Z2242,Z6278,Z2242,Z2242⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z7485 u64 64) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4626,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5656,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u47 Z2418 47),(R (R Z6568 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3527,Z7783,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,(R Z5147 u86 86),Z1102,Z1102⟩,⟨Z1924,(R Z5781 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z6938,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4216 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1331 90),Z5277,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2064,Z6014,Z2064,Z2064⟩,⟨(R u117 Z2848 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4491,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1536 78),Z5508,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2328,(R (R Z6346 u64 64) u128 128),Z2328,Z2328⟩,⟨(R Z3180 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4670,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1738,Z5676,Z1738,Z1738⟩,⟨Z2491,Z6654,Z2491,Z2491⟩,⟨Z3589,(R (R Z7845 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,Z4732,Z964,Z964⟩,⟨Z1808,(R Z5710 u106 106),Z1808,Z1808⟩,⟨Z2585,Z6758,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R Z5170 u86 86),Z1176,Z1176⟩,⟨Z1965,Z5813,Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4346,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1372,Z5430,Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),Z7423,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4548,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1571,(R Z5547 u106 106),Z1571,Z1571⟩,⟨(R Z2374 u14 14),Z6434,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3351,Z7663,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5095 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5732,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2660 u123 123),(R (R Z6847 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4148 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1218,Z5213,Z1218,Z1218⟩,⟨Z2004,Z5838,Z2004,Z2004⟩,⟨(R u53 Z2763 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R Z4382 u106 106),Z546,Z546⟩,⟨(R u90 Z1423 90),(R Z5465 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u47 Z2196 47),Z6226,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2944 121),Z7461,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4588 u106 106),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1611 32),Z5568,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u47 Z2406 47),Z6494,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3418,Z7737,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5129 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),(R Z5763 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2698,Z6909,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z341 4),(R Z4182 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),Z5251,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z7229,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4470,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,Z5487,Z1495,Z1495⟩,⟨(R Z2267 u60 60),Z6294,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z7511 u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 Z777 32),Z4641,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1692 65),(R Z5663 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6586,Z2454,Z2454⟩,⟨Z3536,(R (R Z7796 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R (R Z5151 u86 86) u106 106),Z1137,Z1137⟩,⟨Z1935,(R Z5788 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2725 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5288,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2068,Z6034,Z2068,Z2068⟩,⟨Z2878,(R (R Z7289 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z682 78),Z4508,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1555 32),Z5525,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2345 u111 111),Z6362,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3184 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u90 Z899 90),Z4678,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1760 u106 106),Z5681,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6672 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R Z5063 u86 86) u106 106),Z969,Z969⟩,⟨Z1816,Z5717,Z1816,Z1816⟩,⟨(R Z2607 u122 122),Z6785,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R Z5174 u86 86),Z1180,Z1180⟩,⟨Z1971,Z5819,Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z7044,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4361,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1381,Z5446,Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z7430,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4558 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,Z5552,Z1592,Z1592⟩,⟨Z2382,Z6450,Z2382,Z2382⟩,⟨Z3357,(R (R Z7677 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5101 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5737,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2665 u123 123),(R (R Z6862 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z310,(R Z4154 u86 86),Z310,Z310⟩,⟨(R Z1233 u96 96),Z5221,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2013,Z5843,Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z7179,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4390,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5472 u106 106),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨(R u57 Z2954 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4596,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1618 32),Z5577,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6534,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3430,(R (R Z7753 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R Z5134 u86 86),Z1087,Z1087⟩,⟨(R u117 Z1905 117),(R Z5768 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2703 124),Z6923,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4194,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1316 90),Z5261,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨(R u117 Z2834 117),Z7248,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4476 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5493,Z1499,Z1499⟩,⟨(R u124 Z2276 124),Z6310,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7563 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5667 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u47 Z2459 47),Z6606,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3543,(R (R Z7807 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z5156 u86 86) u106 106),Z1153,Z1153⟩,⟨Z1945,Z5792,Z1945,Z1945⟩,⟨(R u53 Z2732 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4246,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z5294,Z1347,Z1347⟩,⟨Z2073,Z6078,Z2073,Z2073⟩,⟨(R Z2884 u64 64),Z7303,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4516 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5531,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2349,Z6386,Z2349,Z2349⟩,⟨(R Z3208 u128 128),Z7633,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R Z1764 u106 106),Z5686,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6688 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5067 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5723,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6797,Z2613,Z2613⟩⟩,⟨⟨Z225,(R Z4124 u86 86),Z225,Z225⟩,⟨Z1186,(R Z5179 u86 86),Z1186,Z1186⟩,⟨Z1975,Z5826,Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z4365,Z517,Z517⟩,⟨(R Z1391 u123 123),Z5450,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2145,Z6182,Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z7440,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4566 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1601 u96 96),Z5558,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u78 Z2389 78),Z6462,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3375,(R (R Z7687 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5107 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z5752,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2679,Z6885,Z2679,Z2679⟩⟩,⟨⟨(R Z328 u79 79),(R Z4162 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1253 57),Z5228,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2026,Z5849,Z2026,Z2026⟩,⟨Z2806,(R (R Z7187 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4402,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z5477,Z1469,Z1469⟩,⟨(R (R Z2238 u111 111) u123 123),Z6258,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),Z7475,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4616,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5586,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6554,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3493,(R (R Z7768 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R Z5140 u86 86),Z1095,Z1095⟩,⟨(R u117 Z1913 117),(R Z5773 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2707 124),(R (R Z6931 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4206,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1322 90),(R Z5270 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2059,Z5994,Z2059,Z2059⟩,⟨(R u117 Z2844 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4482,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1509,Z5499,Z1509,Z1509⟩,⟨(R Z2290 u106 106),Z6326,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5672,Z1729,Z1729⟩,⟨Z2467,Z6634,Z2467,Z2467⟩,⟨Z3575,(R (R Z7822 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R Z5160 u86 86),Z1158,Z1158⟩,⟨Z1951,Z5798,Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z7001,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4314,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,Z5308,Z1361,Z1361⟩,⟨Z2079,(R (R Z6100 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2897,(R (R Z7361 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z690 78),Z4524,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5535,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2354,Z6402,Z2354,Z2354⟩,⟨(R (R Z3259 u123 123) u128 128),Z7643,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z942,Z4704,Z942,Z942⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,Z4718,Z956,Z956⟩,⟨Z1797,Z5707,Z1797,Z1797⟩,⟨Z2576,Z6740,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z182 1),Z3876,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,(R Z5166 u86 86),Z1165,Z1165⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨(R u57 Z2086 57),Z6122,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R (R Z7397 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z695 78),Z4538,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1568,(R Z5544 u106 106),Z1568,Z1568⟩,⟨Z2365,Z6418,Z2365,Z2365⟩,⟨Z3337,Z7656,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z5091 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5728,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z6825,Z2645,Z2645⟩⟩,⟨⟨(R Z253 u14 14),(R Z4142 u86 86),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5189 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u47 Z1986 47),Z5833,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2760 53),Z7146,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z4376,Z543,Z543⟩,⟨(R u32 Z1400 32),Z5458,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2157,Z6210,Z2157,Z2157⟩,⟨(R u121 Z2941 121),Z7453,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4585 u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u32 Z1607 32),Z5565,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u47 Z2403 47),(R (R Z6489 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3413,Z7733,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5114 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5760 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2694 124),Z6905,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4170 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5248 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2032,Z5865,Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z7200,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4416,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,Z5483,Z1481,Z1481⟩,⟨Z2243,Z6286,Z2243,Z2243⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z7488 u64 64) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4628,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6571,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3528,(R (R Z7786 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z5148 u86 86) u106 106),Z1129,Z1129⟩,⟨Z1928,(R Z5782 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z6942,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4218,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5278,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2065,Z6022,Z2065,Z2065⟩,⟨Z2857,Z7279,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z679 78),Z4494,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z5522 u106 106),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2330,(R (R Z6348 u64 64) u128 128),Z2330,Z2330⟩,⟨(R Z3181 u64 64),Z7597,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4672,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1741,Z5678,Z1741,Z1741⟩,⟨Z2493,Z6658,Z2493,Z2493⟩,⟨Z3591,(R (R Z7851 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R Z5058 u86 86),Z966,Z966⟩,⟨Z1813,(R Z5712 u106 106),Z1813,Z1813⟩,⟨Z2598,Z6760,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R Z5171 u86 86),Z1177,Z1177⟩,⟨Z1966,Z5816,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4350,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,Z5443,Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7424,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4550,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u15 Z1572 15),(R Z5549 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2376,Z6442,Z2376,Z2376⟩,⟨Z3352,(R (R Z7666 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5096 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5733,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2661 u123 123),Z6848,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4150 u86 86) u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5214,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2007,Z5839,Z2007,Z2007⟩,⟨(R u117 Z2780 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4384 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5466 u106 106),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2198,(R (R Z6230 u64 64) u128 128),Z2198,Z2198⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7462,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u15 Z716 15),Z4590,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1612 32),Z5570,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u47 Z2407 47),Z6498,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3420,Z7739,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5130 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5764 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,Z6913,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),(R Z4184 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z5254,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z7234,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4473 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,Z5488,Z1496,Z1496⟩,⟨(R Z2268 u60 60),Z6298,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3105,Z7522,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z797 78),Z4642,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),(R Z5664 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 Z2455 47),(R (R Z6598 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3538,Z7799,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R (R Z5152 u86 86) u106 106),Z1146,Z1146⟩,⟨Z1937,Z5789,Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z384,Z4234,Z384,Z384⟩,⟨(R (R u90 Z1340 90) u122 122),Z5290,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2070,Z6038,Z2070,Z2070⟩,⟨(R Z2880 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4510,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5526,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2346,Z6370,Z2346,Z2346⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7617 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z905 90),Z4686,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1761,Z5682,Z1761,Z1761⟩,⟨(R Z2502 u111 111),Z6674,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5064 u86 86),Z970,Z970⟩,⟨Z1817,Z5718,Z1817,Z1817⟩,⟨(R Z2608 u122 122),Z6787,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R Z5176 u86 86),Z1181,Z1181⟩,⟨Z1972,Z5821,Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z7053,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨(R Z2131 u106 106),(R (R Z6168 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4560 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1594,Z5554,Z1594,Z1594⟩,⟨(R u78 Z2383 78),Z6454,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3743,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5104 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5738,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R (R Z6873 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z311,(R Z4158 u86 86),Z311,Z311⟩,⟨(R (R Z1234 u86 86) u96 96),Z5224,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2016,Z5845,Z2016,Z2016⟩,⟨(R u117 Z2785 117),Z7180,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5473,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7472,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4600,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 Z1620 32),Z5579,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6544,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3488,(R (R Z7758 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3800,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R Z5137 u86 86),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z5769 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6924,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z352 4),Z4196,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1317 90),Z5264,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2055,Z5978,Z2055,Z2055⟩,⟨(R u117 Z2835 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z599,Z4477,Z599,Z599⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u124 Z2278 124),Z6314,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7568,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4648,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5668 u106 106),Z1706,Z1706⟩,⟨(R u47 Z2461 47),Z6622,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3546,(R (R Z7811 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5157 u86 86),Z1154,Z1154⟩,⟨Z1946,Z5794,Z1946,Z1946⟩,⟨(R u53 Z2735 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z5296,Z1349,Z1349⟩,⟨Z2076,Z6082,Z2076,Z2076⟩,⟨(R Z2885 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4518,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1560 32),(R Z5532 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2350,Z6394,Z2350,Z2350⟩,⟨Z3211,Z7634,Z3211,Z3211⟩⟩,⟨⟨Z938,Z4694,Z938,Z938⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨(R Z2506 u128 128),(R (R Z6697 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5071 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5724,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R (R Z6805 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z228,(R Z4130 u86 86),Z228,Z228⟩,⟨(R u32 Z1187 32),(R Z5181 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1976,Z5827,Z1976,Z1976⟩,⟨(R u53 Z2756 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z529,Z4366,Z529,Z529⟩,⟨(R Z1392 u123 123),Z5453,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2147,Z6186,Z2147,Z2147⟩,⟨(R u57 Z2928 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4570 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5559,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u78 Z2390 78),Z6466,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3376,Z7688,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5108 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R Z5753 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2689,Z6892,Z2689,Z2689⟩⟩,⟨⟨(R Z329 u79 79),(R Z4163 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1254 57),Z5230,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2027 u111 111),Z5852,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2807 53),Z7190,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4404,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z5479,Z1470,Z1470⟩,⟨(R Z2239 u123 123),Z6266,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4618,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5653 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u47 Z2415 47),Z6564,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3495,Z7772,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3809,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1097,(R Z5141 u86 86),Z1097,Z1097⟩,⟨(R u117 Z1914 117),(R Z5774 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2709 124),Z6934,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4210,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1325 90),(R Z5273 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2060,Z6002,Z2060,Z2060⟩,⟨(R u117 Z2845 117),Z7266,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4486,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1515 32),Z5502,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2297 47),Z6330,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7578,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z859,Z4660,Z859,Z859⟩,⟨Z1734,Z5673,Z1734,Z1734⟩,⟨Z2469,Z6638,Z2469,Z2469⟩,⟨Z3577,(R (R Z7829 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1160,(R Z5161 u86 86),Z1160,Z1160⟩,⟨Z1952,Z5800,Z1952,Z1952⟩,⟨(R u117 Z2739 117),Z7003,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4326,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,Z5309,Z1363,Z1363⟩,⟨Z2080,Z6102,Z2080,Z2080⟩,⟨Z2901,Z7364,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z691 78),Z4526,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1564,Z5537,Z1564,Z1564⟩,⟨Z2356,Z6410,Z2356,Z2356⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7648,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z948,Z4706,Z948,Z948⟩,⟨Z1789,Z5692,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6712 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z4720,Z958,Z958⟩,⟨Z1802,(R Z5708 u106 106),Z1802,Z1802⟩,⟨Z2581,Z6749,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,(R Z5167 u86 86),Z1169,Z1169⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5425,Z1369,Z1369⟩,⟨(R u57 Z2089 57),Z6134,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4540,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1569 15),(R Z5545 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2370 u14 14),Z6422,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3339,(R (R Z7659 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5093 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5730,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,(R (R Z6828 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z254 u14 14),(R Z4144 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1205,(R Z5192 u86 86),Z1205,Z1205⟩,⟨(R u47 Z1988 47),Z5834,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2761 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4378,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5460,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7457,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4586 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1608 32),Z5566,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u47 Z2404 47),(R (R Z6490 u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3415,Z7735,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5127 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1883 53),(R Z5761 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2696,Z6907,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),Z5249,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z5868,Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4418,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,Z5484,Z1485,Z1485⟩,⟨Z2264,(R (R Z6290 u64 64) u128 128),Z2264,Z2264⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7492,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4630,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u1 Z1663 1),Z5659,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6578,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3531,(R (R Z7790 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R (R Z5149 u86 86) u106 106),Z1134,Z1134⟩,⟨Z1931,(R Z5784 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z6944,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4220,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5281,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2066,(R (R Z6026 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2859,(R (R Z7282 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z680 78),Z4498,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R Z2342 u111 111),Z6350,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3182 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z892 90),Z4674,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1744,Z5679,Z1744,Z1744⟩,⟨Z2495,Z6666,Z2495,Z2495⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5061 u86 86),Z967,Z967⟩,⟨Z1814,(R Z5715 u106 106),Z1814,Z1814⟩,⟨Z2599,(R (R Z6763 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R Z5172 u86 86),Z1178,Z1178⟩,⟨Z1968,Z5817,Z1968,Z1968⟩,⟨(R u117 Z2749 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4354,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1375,(R Z5444 u106 106),Z1375,Z1375⟩,⟨(R u121 Z2125 121),Z6154,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z7425,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4552,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1573 15),(R Z5550 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2377,(R (R Z6446 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3353,(R (R Z7672 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u68 Z1004 68),(R Z5098 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5734,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,Z6852,Z2662,Z2662⟩⟩,⟨⟨Z281,(R (R Z4151 u86 86) u106 106),Z281,Z281⟩,⟨(R (R Z1230 u86 86) u96 96),Z5216,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2009,Z5841,Z2009,Z2009⟩,⟨(R u117 Z2781 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R Z5467 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u47 Z2207 47),(R (R Z6232 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2951 57),Z7464,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4592,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1614 32),Z5571,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R Z6530 u64 64) u128 128),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3422,(R (R Z7740 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5131 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R Z5766 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2700 124),(R (R Z6916 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4186 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5258 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨(R u53 Z2822 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4474 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,Z5490,Z1497,Z1497⟩,⟨Z2273,Z6302,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7530 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4643,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),(R Z5665 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u47 Z2456 47),(R (R Z6600 u64 64) u128 128),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3539,(R (R Z7802 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1150,(R (R Z5153 u86 86) u106 106),Z1150,Z1150⟩,⟨Z1939,Z5790,Z1939,Z1939⟩,⟨(R u53 Z2728 53),Z6973,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z4238,Z387,Z387⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨Z2071,Z6042,Z2071,Z2071⟩,⟨(R Z2881 u64 64),Z7298,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4512,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1557 32),Z5527,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2347 u111 111),Z6374,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4687,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1762 u106 106),Z5683,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6682,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5065 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R Z2610 u122 122),Z6789,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5177 u86 86),Z1182,Z1182⟩,⟨Z1973,Z5822,Z1973,Z1973⟩,⟨Z2753,Z7073,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z499 15),Z4363,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1389 u123 123),Z5448,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2138,Z6170,Z2138,Z2138⟩,⟨(R u57 Z2921 57),Z7434,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4562 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1597,Z5555,Z1597,Z1597⟩,⟨(R u78 Z2384 78),Z6457,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,(R (R Z7681 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3749,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5105 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z5748,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R (R Z6880 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z317,(R Z4160 u86 86),Z317,Z317⟩,⟨Z1235,Z5226,Z1235,Z1235⟩,⟨(R Z2024 u111 111),Z5846,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2787 117),Z7181,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4396,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨(R u57 Z3011 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4606,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 Z1623 32),Z5580,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u47 Z2412 47),Z6546,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3489,(R (R Z7762 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R (R Z5138 u86 86) u106 106),Z1090,Z1090⟩,⟨(R u117 Z1909 117),(R Z5770 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,Z6926,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z353 4),Z4198,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1319 90),Z5266,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2056,Z5982,Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z7257,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4479,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1502 32),Z5497,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2285 124),Z6318,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7574,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4649,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5670 u106 106),Z1712,Z1712⟩,⟨(R u47 Z2463 47),(R (R Z6626 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3550,(R (R Z7814 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R Z5158 u86 86),Z1156,Z1156⟩,⟨Z1949,Z5795,Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z6992,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5297,Z1355,Z1355⟩,⟨Z2077,Z6086,Z2077,Z2077⟩,⟨Z2891,Z7339,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z688 78),Z4520,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5533,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2351,(R (R Z6398 u64 64) u128 128),Z2351,Z2351⟩,⟨(R Z3233 u64 64),Z7639,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z940,Z4696,Z940,Z940⟩,⟨Z1782,Z5688,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6698 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5072 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5725,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6820,Z2634,Z2634⟩⟩,⟨⟨Z244,(R Z4132 u86 86),Z244,Z244⟩,⟨(R u32 Z1190 32),(R Z5182 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z7132,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z535,Z4367,Z535,Z535⟩,⟨(R Z1393 u123 123),(R Z5454 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2149,Z6194,Z2149,Z2149⟩,⟨(R u57 Z2929 57),Z7444,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4574 u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5561,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u78 Z2394 78),Z6470,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3378,(R (R Z7696 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5109 u86 86),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5754 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2690 u60 60),(R (R Z6900 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4164 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5233,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2028 u111 111),Z5856,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2808 53),Z7193,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z5480,Z1471,Z1471⟩,⟨(R (R Z2240 u111 111) u123 123),Z6270,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),Z7479,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4620,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5654,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R (R Z6565 u64 64) u128 128),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3498,(R (R Z7775 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z5142 u86 86),Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z5777 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2710 124),Z6936,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4212,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1326 90),(R Z5275 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨(R u117 Z2846 117),Z7268,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4488,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5504,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R u47 Z2299 47),Z6334,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3158,(R (R Z7587 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z864,Z4666,Z864,Z864⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨Z2472,(R (R Z6650 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3586,(R (R Z7836 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z5163 u86 86),Z1161,Z1161⟩,⟨Z1954,Z5801,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z7005,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,Z5312,Z1364,Z1364⟩,⟨Z2081,Z6110,Z2081,Z2081⟩,⟨Z2904,(R (R Z7369 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z692 78),Z4528,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u15 Z1565 15),Z5538,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2359,Z6412,Z2359,Z2359⟩,⟨(R (R Z3263 u111 111) u123 123),Z7650,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z950,Z4708,Z950,Z950⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6715,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32563 ok32563)
