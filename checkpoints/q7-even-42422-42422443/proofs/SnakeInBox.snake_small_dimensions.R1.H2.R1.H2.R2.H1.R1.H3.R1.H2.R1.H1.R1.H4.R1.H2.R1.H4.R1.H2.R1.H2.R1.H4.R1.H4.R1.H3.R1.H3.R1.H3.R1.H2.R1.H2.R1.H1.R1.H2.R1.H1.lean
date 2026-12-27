import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34320 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3326217) (lf 6493947550754970746902) (lf 548869)) (node (lf 15637749927) (lf 126452763656294) (lf 15637749927) (lf 15637749927)) (node (lf 4094107697) (lf 9298239977124063477814) (lf 4094107697) (lf 4094107697)) (node (lf 6510321745) (lf 1022424878559035428) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624270987) (lf 3260741) (lf 7231916395095520575514) (lf 13624270987)) (node (lf 105015240155303) (lf 1035941170838618140) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504387) (lf 8265105228598277226574) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 5838675991) (lf 3375485) (lf 1044939577892864062) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 963864886311043116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 9298194964217533874272) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 8117540246923703418892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858191) (lf 837769595174993974) (lf 7231979461982978293816) (lf 6375858191)) (node (lf 9224227824150620029082) (lf 7896044232040197341236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 124804502519828) (lf 1794139) (lf 1794139)) (node (lf 8121131065) (lf 7969849201842958352398) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1597603) (lf 3473693) (lf 6789140491931134230550) (lf 1597603)) (node (lf 11745452195) (lf 1144052852273938439) (lf 11745452195) (lf 11745452195)) (node (lf 13758931139) (lf 9298122885732774887482) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 1022425978875985968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3211601) (lf 7969840201240773361690) (lf 1171471)) (node (lf 62125695688749) (lf 1035951066443415580) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 9371954909019137376334) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056363) (lf 6936651388628737638412) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 102263507337244) (lf 6936804524210208047140) (lf 5972893717)) (node (lf 105015777091751) (lf 9371972904725949218860) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564237461) (lf 9298240003512342544486) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 7010438366023221690382) (lf 679987) (lf 679987))) (node (node (lf 12013854883) (lf 1080976069681348684) (lf 855787288662622268) (lf 12013854883)) (node (lf 8389107765) (lf 981883682867068980) (lf 8389107765) (lf 8389107765)) (node (lf 53332555817037) (lf 1022435872735952918) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 6789077440436839301140) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1368199) (lf 3375405) (lf 7010609507207108591638) (lf 1368199)) (node (lf 103915728511147) (lf 1135002771930857500) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 9372026955618059157562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 1044959920737026108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3473755) (lf 747687708834709540) (lf 5435957263)) (node (lf 1080961228892078224) (lf 139646433427484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929465414) (lf 1008923972329013334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 972865489838211084) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738724379) (lf 139647037456412) (lf 891803991993270310) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 8855274920576303972398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1022418279878557708) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 972865489972428814) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113556504708) (lf 113258758340686) (lf 891820483728162884) (lf 8412526040113556504708)) (node (lf 1135011022429913260) (lf 8043618185729653817398) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305037) (lf 1022424877887946778) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 846764700808478740) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1646725) (lf 3424567) (lf 792721505682587674) (lf 1646725)) (node (lf 8707655931444491223180) (lf 963872580610506780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 8855419052257054507084) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1044943973456347206) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3506539) (lf 846777895753318456) (lf 14161191059)) (node (lf 33538930286613) (lf 9371765739143089799212) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412305) (lf 9298167939321234718810) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 7231952416195958210572) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537050976269) (lf 1080959577006932014) (lf 7969876242132420296752) (lf 33537050976269)) (node (lf 1531963) (lf 9298194936729743179822) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1022421578547707918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147447) (lf 792711606051405838) (lf 8121147447) (lf 8121147447))) (node (node (lf 8486322021408760414342) (lf 1144034160575987719) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341879) (lf 8855419040162426601526) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 138001461280830) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024097) (lf 828743700665794580) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8117261029244364079126) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 131950321795184) (lf 12416589993) (lf 12416589993)) (node (lf 1441185969646010416) (lf 9372080996614564446262) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123709823844512) (lf 1022418281623388198) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1155085) (lf 3227975) (lf 8560081968405024210970) (lf 1155085)) (node (lf 131403519221903) (lf 1144027563506122780) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 963883578008715342) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 639588119208902668) (lf 1958125) (lf 1958125))) (node (node (lf 118209782161559) (lf 3506557) (lf 118757993939024) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 981879284820557868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 9372026976508780085344) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 5534689832924518449166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288081174635397134) (lf 100064484589622) (lf 882806687403638840) (lf 1288081174635397134)) (node (lf 1548349) (lf 9297996781644673400884) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1130488178931875862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643491687329514818043960) (lf 882783597659455502) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3440927) (lf 747680007824130070) (lf 303109)) (node (lf 12550758539) (lf 918828887084204060) (lf 12550758539) (lf 12550758539)) (node (lf 8412634141899923931268) (lf 9298140900131284402234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 1022420481854636088) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5301985295) (lf 3342673) (lf 855768596964950042) (lf 5301985295)) (node (lf 97318524526761) (lf 1144037459110920220) (lf 97318524526761) (lf 97318524526761)) (node (lf 1062970472097464516) (lf 1080977168320561230) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194661) (lf 720660612170072076) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393367) (lf 119855693643804) (lf 6936768496512700645414) (lf 12416393367)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443482261) (lf 9372081023002843512934) (lf 16443482261) (lf 16443482261)) (node (lf 2007267) (lf 6493947546356924235790) (lf 2007267) (lf 2007267))) (node (node (lf 55528894308389) (lf 112159246712908) (lf 7969885255928744820796) (lf 55528894308389)) (node (lf 33538661785629) (lf 9298167918430513791028) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 1044959918186889238) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703804) (lf 675621314274443284) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598033) (lf 3359023) (lf 8117414151631694954518) (lf 598033)) (node (lf 103915460059277) (lf 1008905279020367900) (lf 103915460059277) (lf 103915460059277)) (node (lf 4899528773) (lf 8043708269816829296716) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 1044959920871243838) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731956877) (lf 3514795) (lf 792724804620124198) (lf 9731956877)) (node (lf 3959873587) (lf 783720901215895596) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 9298185951520720978006) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 6789140486433576091660) (lf 16980484301) (lf 16980484301))) (node (node (lf 102264984453258) (lf 1008900883457245228) (lf 828759094768107568) (lf 102264984453258)) (node (lf 66524279136309) (lf 8855355985369596788782) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 1022424876948422668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 6936714440123032567822) (lf 8389566565) (lf 8389566565))) (node (node (lf 56628540153895) (lf 1144027564110495822) (lf 990899676470018116) (lf 56628540153895)) (node (lf 4228341807) (lf 9297996782744185028662) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 1022438072027676698) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1040509) (lf 990879888884596756) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1384601) (lf 3359035) (lf 882793498230161434) (lf 1384601)) (node (lf 1433647) (lf 1135009369000722460) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1008918474770874444) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 16845094992) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013756563) (lf 3482023) (lf 101165807943736) (lf 12013756563)) (node (lf 103916265447603) (lf 8855274919476792344620) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901283135817486237712) (lf 1080983765390327898) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 8117396131735627300876) (lf 16175194319) (lf 16175194319))) (node (node (lf 10478020865789331144716) (lf 1144009971924451374) (lf 990888681219424304) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 1135002771931463726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348761) (lf 1022435872199081998) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 7305739393590442262542) (lf 7986798679) (lf 7986798679))) (node (node (lf 2751782949) (lf 123154362990688) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866543) (lf 8412724203990356328502) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376054863) (lf 16845635664) (lf 6376054863) (lf 6376054863)) (node (lf 925793) (lf 8560117993903508357140) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 846764700942696470) (lf 1138823)) (node (lf 3154485291) (lf 1144046255673950320) (lf 3154485291) (lf 3154485291)) (node (lf 13624729795) (lf 927843785873408058) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844512) (lf 1022425978204897318) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 828746999200677914) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 117655797940252) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132727140365) (lf 8855419053356566134862) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 6493920523659648335884) (lf 1941675) (lf 1941675))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 990910676015480920) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 8486511174787770613804) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 9298194966416557129828) (lf 14564352149) (lf 14564352149)) (node (lf 132507124990128) (lf 6936642382528994508814) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 15033704600) (lf 963872580610506759) (lf 8117459206319666413624) (lf 15033704600)) (node (lf 8389107771) (lf 9371864822732938641460) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 1022413882503069718) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007675) (lf 891790797853736974) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3178789) (lf 8560081966206000955414) (lf 1351813)) (node (lf 26941055082509) (lf 1080958476085461020) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 1008908579166224442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134706081079461) (lf 124806918438968) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 783705509597364358) (lf 3539287) (lf 8560181047596826542106) (lf 783705509597364358)) (node (lf 132503030849681) (lf 1080990361923141660) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854107422429315212) (lf 1144027563506466894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 7010456379322219577356) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877013) (lf 131948911755271) (lf 828753596270444582) (lf 14563877013)) (node (lf 135802505322663) (lf 6715425586424339398702) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854691476) (lf 1144052852273938552) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023651) (lf 8117261024846317568014) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414891845003001860) (lf 1144026464598868044) (lf 1044938474622943292) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 9298194940028278063156) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057693) (lf 1022407285701640218) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 6936669407425293664276) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3506479) (lf 882787996645490710) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 1144013269854748700) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286981) (lf 9298086866831360507980) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1022438074846249028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3408231) (lf 828759099197292592) (lf 11879456909)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 1071970524325265550) (lf 9298239994716249522262) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211047) (lf 7010555458514021908492) (lf 7584211047) (lf 7584211047))) (node (node (lf 981886983751221386) (lf 94566926450732) (lf 846773492338098224) (lf 981886983751221386)) (node (lf 101717107974313) (lf 963865985822670894) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 124803965763596) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 747675608838094862) (lf 2072821) (lf 2072821))) (node (node (lf 88859811120682653817520134) (lf 117656804851798) (lf 120952588042320) (lf 88859811120682653817520134)) (node (lf 516151) (lf 9298077847537477845046) (lf 516151) (lf 516151)) (node (lf 53332690001999) (lf 1044959918455324698) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523751521) (lf 6789194534027151147028) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 87971265757210) (lf 1006739467)) (node (lf 34637770711055) (lf 1008918473160097820) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302214667) (lf 9298194953222417596492) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 138003205570648) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 103364831084604) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 8265060173910305767468) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 1144034160576233562) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 8117414146134136815628) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228079639) (lf 981883680853491719) (lf 1044931877553291312) (lf 4228079639)) (node (lf 105016045559979) (lf 7600878312461798129716) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900407449987383320) (lf 1022401787740766228) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783959) (lf 7010609502809062080526) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288670245) (lf 1080989263820882020) (lf 3288670245) (lf 3288670245)) (node (lf 139650796044470) (lf 9371954895824997842998) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690051161) (lf 15235022942) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 855765299369590804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3211543) (lf 972865490509299734) (lf 1335435)) (node (lf 11745468587) (lf 139646903238776) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1022420481317765168) (lf 1892579) (lf 1892579))) (node (node (lf 918813498284261508) (lf 3457359) (lf 8560117997202043240474) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 1080983764853276700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 8486511193479468286030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958059) (lf 666609716973174796) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 95666571690012) (lf 127554087092318) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 9371954890327439704108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832836805) (lf 1135032458745413732) (lf 14832836805) (lf 14832836805)) (node (lf 958515) (lf 720658413281001486) (lf 958515) (lf 958515))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 972878680890736696) (lf 2617548835)) (node (lf 68723570860077) (lf 8043744285419708792884) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867820175514) (lf 1130507970141470742) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056379) (lf 990869989656068110) (lf 2056379) (lf 2056379)))) (node (node (node (lf 319495) (lf 3309861) (lf 828744800177422358) (lf 319495)) (node (lf 90673421238059478307651620) (lf 927837185984806940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118211393151171) (lf 1035930176930496570) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837190347636870) (lf 3342681) (lf 8117540254620284813338) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 131949449314332) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 44535523106831) (lf 981902374564741206) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 828750301762093068) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822190145161576596) (lf 8053293063) (lf 846767995719483430) (lf 7969822190145161576596)) (node (lf 9076653869361651925158) (lf 819750797746552878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 828750301896310798) (lf 2056403) (lf 2056403))) (node (node (lf 125906229502117) (lf 1008919575154917454) (lf 891817185193279550) (lf 125906229502117)) (node (lf 103916332548268) (lf 1135006070466347060) (lf 103916332548268) (lf 103916332548268)) (node (lf 139103322218715) (lf 1022420479841370138) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204511772910) (lf 693635712783958036) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1646727) (lf 3424565) (lf 1044917583902015510) (lf 1646727)) (node (lf 130303739076749) (lf 100063611633692) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159881) (lf 963882478497087564) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 1022435875957178438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 3539303) (lf 96767761317936) (lf 1812111379)) (node (lf 12550824099) (lf 8264961094718503436332) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412365) (lf 9372081014206750490710) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 792710506539778060) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129237069845) (lf 918829990421299246) (lf 8560136023695180660784) (lf 51129237069845)) (node (lf 101717040857240) (lf 1008901982096457774) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108004270019068102) (lf 1130488178395004942) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007221) (lf 6936768483318561112078) (lf 2007221) (lf 2007221))) (node (node (lf 127005875298467) (lf 1144031962157006934) (lf 1044956066809102428) (lf 127005875298467)) (node (lf 4228341815) (lf 9298086854736732602422) (lf 4228341815) (lf 4228341815)) (node (lf 8523620447) (lf 124806919094328) (lf 8523620447) (lf 8523620447)) (node (lf 8389599329) (lf 8117360107336654782484) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 11476770955) (lf 3522881) (lf 747682206847385626) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 963883575726948380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 1135019264605880396) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1044959922884509788) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 3424633) (lf 1044938478381236284) (lf 12147925139)) (node (lf 134702591025317) (lf 8265069181109560524844) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 1026943868396666976) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 882782499087351820) (lf 1974385) (lf 1974385))) (node (node (lf 6375858203) (lf 98965107179572) (lf 7969840217733447778360) (lf 6375858203)) (node (lf 105015911276715) (lf 819754096281436212) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509721) (lf 1022420479438716948) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 8117414147233648443406) (lf 16577650871) (lf 16577650871))) (node (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 516157) (lf 9371972910223507357750) (lf 516157) (lf 516157)) (node (lf 6510338137) (lf 1022413883442593828) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 8117540251321749930004) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 6789095455934860443670) (lf 90119)) (node (lf 11879653541) (lf 1135033558861054054) (lf 11879653541) (lf 11879653541)) (node (lf 499769) (lf 9372026953419035902006) (lf 499769) (lf 499769)) (node (lf 6510288977) (lf 124805576376356) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476885643) (lf 3293509) (lf 792718202181648410) (lf 11476885643)) (node (lf 97318524477583) (lf 1080977167783411740) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504331) (lf 8412679181188222074958) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 6789041407241773760524) (lf 811051) (lf 811051))) (node (node (lf 5838659603) (lf 3416479) (lf 107762877595716) (lf 5838659603)) (node (lf 9002857885867424759956) (lf 9298122878036193493036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 9371981940512506298464) (lf 14698602707) (lf 14698602707)) (node (lf 7583965233) (lf 8560262104693537964044) (lf 7583965233) (lf 7583965233))) (node (node (lf 1288063580033433614) (lf 1008906381015384118) (lf 855785089639366712) (lf 1288063580033433614)) (node (lf 9224227824150619963546) (lf 8264979113515059462196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189211) (lf 1022435872601735188) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121032793) (lf 8117423154432903200782) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 738672808569372694) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1144052852877934716) (lf 12550791339) (lf 12550791339)) (node (lf 125907840311491) (lf 8265123232001670463546) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 124806381568048) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3154255887) (lf 3244369) (lf 8117414153830718210074) (lf 3154255887)) (node (lf 7583703087) (lf 1080987063388209180) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 9371972923417646891086) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 7010438364923710062604) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 102263641554972) (lf 846766896207855652) (lf 5973155865)) (node (lf 105015777091735) (lf 8855473077860397006892) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443449493) (lf 9372026979807314968678) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 8117243010447808053262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8338730055520019054755) (lf 1080976068271767559) (lf 855787289602146364) (lf 8338730055520019054755)) (node (lf 4094009373) (lf 8412724202890844700724) (lf 4094009373) (lf 4094009373)) (node (lf 68725987057755) (lf 1022438071759241238) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 6936651393026784149524) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1630343) (lf 3391789) (lf 7305757412386998288406) (lf 1630343)) (node (lf 97318390292621) (lf 1144009971319816220) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489772093574) (lf 1135009369001230394) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3490139) (lf 792723705108496420) (lf 3288473613)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 9298167937122211463254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 990879888347725836) (lf 16980484325) (lf 16980484325))) (node (node (lf 6107389979) (lf 783720902088310828) (lf 6936804530807277813808) (lf 6107389979)) (node (lf 1515577) (lf 837765196256067630) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022420478901846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 990879888481943566) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526040113757855876) (lf 1135020364721520718) (lf 891820484667686980) (lf 8412526040113757855876)) (node (lf 138551150149804) (lf 8264979114614571089974) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980386013) (lf 1022425977399590938) (lf 16980386013) (lf 16980386013)) (node (lf 8523849849) (lf 855771900063236116) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1253521) (lf 3473719) (lf 828750302701617178) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1008908577555300380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 981896877006602316) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 124809065988176) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3539307) (lf 855785095008075832) (lf 10403111059)) (node (lf 31339638464533) (lf 7896044227642150830124) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 9371954915616207143002) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 7305739392490930634764) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237020685) (lf 95666438078510) (lf 8117450194722365145136) (lf 51129237020685)) (node (lf 34638710399003) (lf 1080959576134516782) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108003719927611542) (lf 1130507969604599822) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 8560081961807954444302) (lf 8523800679) (lf 8523800679))) (node (node (lf 8486322024707362447494) (lf 1144034161180262490) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8523341871) (lf 981884782378696758) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 124807724400708) (lf 6376087631) (lf 6376087631)) (node (lf 8121098337) (lf 7969822183543728963604) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 693636812295585814) (lf 1138821)) (node (lf 15637815465) (lf 131949449314311) (lf 15637815465) (lf 15637815465)) (node (lf 4765294659) (lf 8855355991966666555450) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 1022420480646676518) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 24740957921293) (lf 3260743) (lf 6936804518712649908250) (lf 24740957921293)) (node (lf 96218744414351) (lf 981902372551442460) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 9298122896727891165262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 5682263784414951669772) (lf 1941731) (lf 1941731))) (node (node (lf 118209782145171) (lf 3539325) (lf 120957017227344) (lf 118209782145171)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1135030259722158176) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990184) (lf 720657313769357326) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613441822734) (lf 1135007170581987382) (lf 8117450199120411656248) (lf 10551960982613441822734)) (node (lf 4094124085) (lf 9371783757939645825076) (lf 4094124085) (lf 4094124085)) (node (lf 104576584816600607743361050) (lf 124805308399638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 8117450176030667472910) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3473695) (lf 6936768487716607623190) (lf 565253)) (node (lf 1417261) (lf 927836086473162780) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1022421581366280248) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81605370723237347941498886) (lf 3424599) (lf 8117423161029972967450) (lf 81605370723237347941498886)) (node (lf 97318524526737) (lf 1035953265466703900) (lf 97318524526737) (lf 97318524526737)) (node (lf 990904631520952460) (lf 9298239990318203011150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 6493947545257412608012) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877015) (lf 125353386082332) (lf 8117360117232259432486) (lf 14563877015)) (node (lf 135802102669463) (lf 1135001672419835948) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443285653) (lf 1135039055815180400) (lf 16443285653) (lf 16443285653)) (node (lf 2007251) (lf 6789095451536813932558) (lf 2007251) (lf 2007251))) (node (node (lf 55528894341157) (lf 1135019265209892940) (lf 891816086621175868) (lf 55528894341157)) (node (lf 68723570810925) (lf 9371954894725486215220) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 87971265798170) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 720660612706942996) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335897) (lf 3408175) (lf 846759199626461206) (lf 335897)) (node (lf 103915728511141) (lf 1080962874132037660) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 8265069198701746569292) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 1022425980218163268) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10805715087) (lf 3375461) (lf 846768000148668454) (lf 10805715087)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 131405532684431) (lf 1035945570093285462) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 8117306059743079727116) (lf 16980484269) (lf 16980484269))) (node (node (lf 119857170497674) (lf 1026915281966759980) (lf 7010609521500759752752) (lf 119857170497674)) (node (lf 8120639543) (lf 918829989548884014) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1022425976460066828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 6789149494732342476814) (lf 8389566517) (lf 8389566517))) (node (node (lf 56628003266595) (lf 1008923973335646294) (lf 990900775847329862) (lf 56628003266595)) (node (lf 516155) (lf 9371783759039157452854) (lf 516155) (lf 516155)) (node (lf 53332690034775) (lf 1130524463084568602) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523817073) (lf 87970863104020) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646745) (lf 3391803) (lf 87971265642522) (lf 1646745)) (node (lf 34637904994343) (lf 1144016568389681180) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 9298167931624653324364) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 127558583386192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3359091) (lf 1044936279357980728) (lf 14161240211)) (node (lf 101716973740197) (lf 837764096744439852) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298487312) (lf 9298239996915272777818) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194287) (lf 828739303558807564) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038606868) (lf 819754097153851444) (lf 96763332132912) (lf 10478164998020038606868)) (node (lf 94905178115550791936065562) (lf 1144009971320422446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438467608) (lf 124804099981326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 828740402130911246) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288670247) (lf 1135030260326170720) (lf 3288670247) (lf 3288670247)) (node (lf 140200551833775) (lf 8855446061760190873654) (lf 140200551833775) (lf 140200551833775)) (node (lf 8523604055) (lf 124809066578008) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 8117414150532183326740) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 855771900197453846) (lf 1204359)) (node (lf 3959791659) (lf 1144046255808168048) (lf 3959791659) (lf 3959791659)) (node (lf 14161600707) (lf 9298086856935755857978) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 124805710479398) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 7969822186842263846938) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 1135024762163740700) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 981897976518230094) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 6789068428839538032652) (lf 1958115) (lf 1958115))) (node (node (lf 963870386017198214) (lf 3506559) (lf 118757993988184) (lf 963870386017198214)) (node (lf 34638307581975) (lf 8855446056262632734764) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787653) (lf 9371981942711529554020) (lf 14832787653) (lf 14832787653)) (node (lf 132507124957360) (lf 8117234003248553295886) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 15033704592) (lf 981886979388424199) (lf 891813887597920312) (lf 15033704592)) (node (lf 33539064504365) (lf 8855364995867386429492) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733373595) (lf 1022418280549646358) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072827) (lf 990869989521752078) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3195173) (lf 6936804516513626652694) (lf 1613957)) (node (lf 33538393350157) (lf 94566053412892) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 9298167921729048674362) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1022435875017654328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927820697673220230) (lf 3211609) (lf 990876586591518746) (lf 927820697673220230)) (node (lf 132503030833321) (lf 126451891093532) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062970472097415308) (lf 9372081009808703979598) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693613) (lf 8117261023746805940236) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 131950455947292) (lf 7969822193439333613606) (lf 12416458905)) (node (lf 135802505322647) (lf 810743598491795502) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098997070428668052) (lf 1022395190134030348) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023635) (lf 693632414249074702) (lf 2023635) (lf 2023635))) (node (node (lf 88255274414894044227608580) (lf 963883578881130574) (lf 972880879913992252) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 1080962874669400116) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718491165) (lf 1022408385213284378) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523604031) (lf 693635711844433940) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1187975) (lf 3522863) (lf 891795195900248086) (lf 1187975)) (node (lf 130304007577741) (lf 837769590141796380) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 9371873843126332932172) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 124807723860036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 3424615) (lf 846773497706807344) (lf 11879587985)) (node (lf 12550856883) (lf 810742498980167724) (lf 12550856883) (lf 12550856883)) (node (lf 130855776895118) (lf 9372026971011221946454) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523751535) (lf 7231916387398939181068) (lf 8523751535) (lf 8523751535))) (node (node (lf 981886983751221386) (lf 1135001673023848492) (lf 7969840213335401267248) (lf 981886983751221386)) (node (lf 101717107974297) (lf 9298122879135705120814) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 137998105296908) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 8117315068041846112270) (lf 16980549813) (lf 16980549813))) (node (node (lf 100617059377319) (lf 1135024762768031830) (lf 1044956066809086032) (lf 100617059377319)) (node (lf 516143) (lf 9371864823832450269238) (lf 516143) (lf 516143)) (node (lf 69825498701911) (lf 124805576917028) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040497) (lf 6936768486617095995412) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1812045835) (lf 3522875) (lf 8117306067439661121562) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 1080976068271767580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893214411) (lf 1080976068808933452) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1044959922616074328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182728842672787832836) (lf 3539315) (lf 972880884343177276) (lf 10182728842672787832836)) (node (lf 103916265447589) (lf 8855355984270085161004) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 9372081016405773746266) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 846753702068322316) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375563287) (lf 1008905281503756340) (lf 7010609525898806263864) (lf 6375563287)) (node (lf 105016045559963) (lf 7896026217641687826484) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272279) (lf 124805308383252) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 7305757407988951777294) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825541157) (lf 1080989262411497479) (lf 3825541157) (lf 3825541157)) (node (lf 139650796044462) (lf 8855464076158700388406) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690051153) (lf 16845635678) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 990873288056635412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3277079) (lf 990879889018814486) (lf 1597579)) (node (lf 11611234467) (lf 139647037456504) (lf 11611234467) (lf 11611234467)) (node (lf 11953832472922519257092) (lf 8412679170193105797178) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859779) (lf 1130506872374657072) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 7010609509406131847194) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 119854821228572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849541) (lf 8855446074954330406990) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 720658413146783756) (lf 1859787) (lf 1859787))) (node (node (lf 3825410071) (lf 98964972404764) (lf 6789149506826970382372) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 8855464070661142249516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482329) (lf 1144039658134372452) (lf 16443482329) (lf 16443482329)) (node (lf 974931) (lf 6493929531958414721038) (lf 974931) (lf 974931))) (node (node (lf 11208532131) (lf 1144016568860000314) (lf 990893079400251448) (lf 11208532131)) (node (lf 68723570860061) (lf 963869284357554228) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224362949183415074970) (lf 1022424877619511318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1044913185855619086) (lf 2072701) (lf 2072701)))) (node (node (node (lf 581639) (lf 3162407) (lf 7969822184643240591382) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1008901980485435420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023109831) (lf 9298194943326812946490) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 124807186874428) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3359067) (lf 972862188216320026) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1135039055815114780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232238784527) (lf 9298140915524447191126) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 846764700271607820) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269787) (lf 9060679708) (lf 855775194034716710) (lf 1269787)) (node (lf 9076653869361651925142) (lf 9297978763947629002798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 124805308317708) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 846764700405825550) (lf 2056371) (lf 2056371))) (node (node (lf 6641602578041397330052) (lf 1008919575289135182) (lf 891817186132803646) (lf 6641602578041397330052)) (node (lf 1135011022429913260) (lf 1144013269855305780) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832853197) (lf 1130506870898262042) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 738678309751390228) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187973) (lf 3473717) (lf 990874387702579222) (lf 1187973)) (node (lf 130304812884109) (lf 1135007169977434140) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512069) (lf 9298122895628379537484) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1022438074980466758) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3359083) (lf 990888685782925360) (lf 10134659219)) (node (lf 12550824083) (lf 8855256905078282829868) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 8486511200076538052698) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537051025421) (lf 981880385204600878) (lf 8117423173124600873008) (lf 33537051025421)) (node (lf 833265998702641304) (lf 9298167915131978907694) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 972895731106496662) (lf 124805308334094) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 7010555459613533536270) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 119855693889626) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228341807) (lf 8855401025763917086774) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 124807187529788) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024121) (lf 792714904586289172) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 6789194537325686030362) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 981897974504865820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198019) (lf 1144026463994839116) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 127558583386206) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 3449251) (lf 891817190561988670) (lf 12147957909)) (node (lf 103915996881045) (lf 927836089292013612) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 9371972933313251541088) (lf 1761491) (lf 1761491)) (node (lf 7584194609) (lf 990868890010124300) (lf 7584194609) (lf 7584194609))) (node (node (lf 4228046863) (lf 1135006071070359604) (lf 8117414170323392626744) (lf 4228046863)) (node (lf 105015911276699) (lf 9297978767246163886132) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1022421578950361108) (lf 15101272265) (lf 15101272265)) (node (lf 1144050110474928310) (lf 846754801579950094) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 4228325425) (lf 8855473083357955145782) (lf 4228325425) (lf 4228325425)) (node (lf 6510338129) (lf 1022418281489170468) (lf 6510338129) (lf 6510338129)) (node (lf 3227913) (lf 8560262109091584475156) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 6936669408524805292054) (lf 548871)) (node (lf 12416524453) (lf 1144040758115811430) (lf 12416524453) (lf 12416524453)) (node (lf 499761) (lf 1135007169977974838) (lf 499761) (lf 499761)) (node (lf 123709890961569) (lf 1044959919126413348) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13624369291) (lf 3342661) (lf 8117360110635189665818) (lf 13624369291)) (node (lf 105015240155279) (lf 113257751363612) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043708269824413548682) (lf 8486466157483194499150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 6936615359831718608908) (lf 614443) (lf 614443))) (node (node (lf 5838921751) (lf 3441021) (lf 972885282389688388) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 8265123224305089069100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134467) (lf 1080987063925211232) (lf 14430134467) (lf 14430134467)) (node (lf 111225344864161882050265136) (lf 990868890144440332) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1288081174635429910) (lf 1026920779524898870) (lf 8117423177522647384120) (lf 1288081174635429910)) (node (lf 9224218816401005428890) (lf 8855274923874838855732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961290) (lf 124804502634516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032761) (lf 855762000834707470) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 106501) (lf 3522845) (lf 7305658333195195957270) (lf 106501)) (node (lf 11745452171) (lf 810742494416699420) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 8855419042361449857082) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 124806381682736) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5301739535) (lf 3260753) (lf 846761398649716762) (lf 5301739535)) (node (lf 7583703085) (lf 123153356161052) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 8855473096552094679118) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 8117243009348296425484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 113254932381701) (lf 855774095462613028) (lf 10268893333)) (node (lf 135802505339063) (lf 1080958476622889004) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443482309) (lf 1135033558257041510) (lf 16443482309) (lf 16443482309)) (node (lf 2023669) (lf 675618015739559950) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1080976069815566412) (lf 882808886426894396) (lf 1351717)) (node (lf 8389107757) (lf 8486511179185817124916) (lf 8389107757) (lf 8389107757)) (node (lf 53332555816989) (lf 124804636852246) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 7010438369321756573716) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 204817) (lf 3457325) (lf 846759198686937110) (lf 204817)) (node (lf 103915460059301) (lf 819754091852234780) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489704943750) (lf 1144016568390189114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 124807321092158) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3539291) (lf 828752502127525924) (lf 5435957261)) (node (lf 3691421747) (lf 8043564137036567134252) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 9371954913417183887446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 87970326233100) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 837764097616855084) (lf 7010591507102250238000) (lf 120409073868947)) (node (lf 3825655861) (lf 9297996778346138517550) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1130506869958737932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 87970460450830) (lf 8121131109) (lf 8121131109))) (node (node (lf 1368103) (lf 1135020364855738446) (lf 107758448410692) (lf 1368103)) (node (lf 1564735) (lf 8855274924974350483510) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 124804905173018) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849841) (lf 87970862989332) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1384593) (lf 3506487) (lf 846764701211131930) (lf 1384593)) (node (lf 8707709974640019669132) (lf 1080966172666970140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 9298140910026889052236) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 138003205521488) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3285391) (lf 882806692772347960) (lf 12013723795)) (node (lf 33538661720085) (lf 8043618180232095678508) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298487368) (lf 9371972930014716657754) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194343) (lf 828739302619283468) (lf 16175194343) (lf 16175194343))) (node (node (lf 51131384569877) (lf 1135002772535476270) (lf 8560172052492199690288) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 9298239972726016966702) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 6936804512115580141582) (lf 8523800663) (lf 8523800663))) (node (node (lf 8486322024707295297670) (lf 1035951068523839584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 9298140897932261146678) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523604059) (lf 124807858618438) (lf 8523604059) (lf 8523604059)) (node (lf 991345) (lf 8117396136133673811988) (lf 991345) (lf 991345))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 792721505414152214) (lf 1204357)) (node (lf 15637881001) (lf 131950456012912) (lf 15637881001) (lf 15637881001)) (node (lf 13356277955) (lf 918836586618650682) (lf 13356277955) (lf 13356277955)) (node (lf 15101296800) (lf 1022421580158320678) (lf 15101296800) (lf 15101296800))) (node (node (lf 42334217805837) (lf 3342663) (lf 7010591495007622332442) (lf 42334217805837)) (node (lf 105015105904783) (lf 1008923970718318620) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132727140421) (lf 9371909873022863589454) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 720657313635139596) (lf 2056429) (lf 2056429))) (node (node (lf 819738705199775878) (lf 3383707) (lf 10738188368) (lf 819738705199775878)) (node (lf 34638441930791) (lf 9371927868729675431980) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832836819) (lf 1144037459111116896) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367919587504) (lf 6493920524759159963662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805772432) (lf 1144014369836744758) (lf 891813886658396216) (lf 10805772432)) (node (lf 4094124077) (lf 8855355988668131672116) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 1022407285433204758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 882783598598979598) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3490079) (lf 792716003158392854) (lf 1155205)) (node (lf 24741897609229) (lf 981879282806915100) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 8486511182484352008250) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 1022424879901212728) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113811198713999) (lf 3473751) (lf 855768597904474138) (lf 113811198713999)) (node (lf 132503030849709) (lf 1080989262411497500) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062962225558880396) (lf 9372026966613175435342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194605) (lf 6789095450437302304780) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780629) (lf 126452897726492) (lf 6936804525309719674918) (lf 10805780629)) (node (lf 105015642841239) (lf 1144008871808794668) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854691524) (lf 1144046255204139120) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007219) (lf 6936669404126758780942) (lf 2007219) (lf 2007219))) (node (node (lf 88253503491431971867082756) (lf 1135019265344110668) (lf 990895278289190972) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 1026919679140855860) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 124805308432410) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548160517701820) (lf 6493947549655459119124) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598041) (lf 3440943) (lf 855766397941694486) (lf 598041)) (node (lf 97318390243469) (lf 98964099989532) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 8855365009061525962828) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 124807723745348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3457381) (lf 855775199403425830) (lf 11879456911)) (node (lf 12550840499) (lf 9371729710346070769708) (lf 12550840499) (lf 12550840499)) (node (lf 130855776895174) (lf 9298194958719975735382) (lf 130855776895174) (lf 130855776895174)) (node (lf 15906480301) (lf 6789194529629104635916) (lf 15906480301) (lf 15906480301))) (node (node (lf 119859250946194) (lf 1080958477495304236) (lf 7231970450385677025328) (lf 119859250946194)) (node (lf 3825639449) (lf 927837188803641390) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 124803965648908) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 6936723447322287325198) (lf 7852564533) (lf 7852564533))) (node (node (lf 56628540203047) (lf 1035945571099918422) (lf 990900775981645894) (lf 56628540203047)) (node (lf 8523341883) (lf 8855355989767643299894) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 124804905287706) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523817057) (lf 1044923084413141012) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1646761) (lf 3440955) (lf 972865490777735194) (lf 1646761)) (node (lf 26941189316623) (lf 927853678659469340) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214723) (lf 9371954907919625748556) (lf 5302214723) (lf 5302214723)) (node (lf 1080992019110461640) (lf 1022438076188426328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 855787294031331388) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9297996777246626889772) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298454544) (lf 9372026973210245202010) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 8560117989505461846028) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 837768495663366196) (lf 990888681353740336) (lf 10478164998020038606860)) (node (lf 94905178124557991190806554) (lf 9372080992216517935150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900403601495359512) (lf 137998239514638) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 828740403070435342) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 105015844192430) (lf 1008906380142968886) (lf 105015844192430) (lf 105015844192430)) (node (lf 8523604047) (lf 124809335013468) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 846758100114833428) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 882793497961725974) (lf 1335431)) (node (lf 3020251147) (lf 138547391594616) (lf 3020251147) (lf 3020251147)) (node (lf 14161633475) (lf 9371873833230728282170) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1044959919260631078) (lf 843875) (lf 843875))) (node (node (lf 112711552835723) (lf 3408207) (lf 8117396139432208695322) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 1144031961552699420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 9298140911126400680014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 3539327) (lf 120957017243740) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 1008900882584829996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832787605) (lf 9298240002412830916708) (lf 14832787605) (lf 14832787605)) (node (lf 132506990739632) (lf 666610816484802574) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 123156108083344) (lf 1026922978548154426) (lf 990893079265935416) (lf 123156108083344)) (node (lf 33539064504349) (lf 927840487338524724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241098) (lf 1022420479572934678) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089211) (lf 78071634460686) (lf 2089211) (lf 2089211)))) (node (node (node (lf 122887) (lf 3227941) (lf 7010591492808599076886) (lf 122887)) (node (lf 33538124849165) (lf 1135001672419213340) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768226848774) (lf 9371954898024021098554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 124806918553656) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842263877932630150) (lf 3227993) (lf 84668704227354) (lf 7600842263877932630150)) (node (lf 132503030833297) (lf 1135033558256893980) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 693631314737446924) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563942553) (lf 8053293061) (lf 8117396146029278461990) (lf 14563942553)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269451923604) (lf 1022398488668962828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023603) (lf 8559982882616152113166) (lf 2023603) (lf 2023603))) (node (node (lf 99517413499043) (lf 963883579015348302) (lf 8560262131081817030716) (lf 99517413499043)) (node (lf 139100906021037) (lf 9298239976024551850036) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305051) (lf 1022413882771505178) (lf 15101305051) (lf 15101305051)) (node (lf 115457101795695841518534718) (lf 7969687075554907602964) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3244337) (lf 990874387568263190) (lf 1253511)) (node (lf 103915460010125) (lf 1008906378532012060) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 8265105227498765598796) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1044959921273897028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 3457383) (lf 855780696961564720) (lf 1204243)) (node (lf 12282388643) (lf 9297969755648862617644) (lf 12282388643) (lf 12282388643)) (node (lf 130855776862350) (lf 1135024762164019286) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584211023) (lf 792710505600253964) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944730714125) (lf 1144008872278605868) (lf 8117414165925346115632) (lf 15944730714125)) (node (lf 833265998702641304) (lf 8855419035764380090414) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 747675609777618958) (lf 2007269) (lf 2007269))) (node (node (lf 100617059360931) (lf 1135024762902249558) (lf 127550328914000) (lf 100617059360931)) (node (lf 1040447) (lf 8855364996966898057270) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 124805711134758) (lf 6510338135) (lf 6510338135)) (node (lf 1040481) (lf 7010555462912068419604) (lf 1040481) (lf 1040481)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 738675007592628250) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 112158239719452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980291) (lf 9298239989218691383372) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110232232) (lf 124809334472796) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182836929063844724740) (lf 3252619) (lf 990895282852692028) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 918828890037256236) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 8486529217773582450784) (lf 5839151123) (lf 5839151123)) (node (lf 17114718383) (lf 8117423153333391573004) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228079631) (lf 1080962875541815348) (lf 7305757431078695960632) (lf 4228079631)) (node (lf 103916399648923) (lf 8043600170231632674868) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 846754800640425998) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046766629) (lf 1080989263955099748) (lf 7046766629) (lf 7046766629)) (node (lf 139650796011694) (lf 1026920778652483638) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510338141) (lf 127558583844968) (lf 6510338141) (lf 6510338141)) (node (lf 3383707) (lf 81370169344020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 87970997321750) (lf 1335443)) (node (lf 12550774955) (lf 1144052852273938437) (lf 12550774955) (lf 12550774955)) (node (lf 11953940559313576148996) (lf 8855401027962940342330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 3539279) (lf 7305757414586021543962) (lf 918828891447050372)) (node (lf 1450033) (lf 1135026961187029020) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1008919574282502222) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 6493929530858903093260) (lf 1859755) (lf 1859755))) (node (node (lf 5972893719) (lf 98965106622492) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 105015777091763) (lf 1026915281094344748) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832836757) (lf 9372081021903331885156) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 6789077437138304417806) (lf 974899) (lf 974899))) (node (node (lf 11476967587) (lf 1144016568389681159) (lf 1044936275599802424) (lf 11476967587)) (node (lf 4094074925) (lf 9298122882434240004148) (lf 4094074925) (lf 4094074925)) (node (lf 1126020317460381850) (lf 1022425977131155478) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389566557) (lf 720658413683654676) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1171591) (lf 3227943) (lf 828744801116946454) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 1080959575597105180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7896134315035445444742) (lf 1080966173204283450) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 1022435875286089788) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3391835) (lf 990876586725834778) (lf 1140973581)) (node (lf 1080961229026328720) (lf 1144046255204073500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 61028331806735) (lf 9371927891819419615318) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 855771899526365196) (lf 16980517101) (lf 16980517101))) (node (node (lf 3959660571) (lf 138547525812252) (lf 8117423167627042734118) (lf 3959660571)) (node (lf 9076626847213796245654) (lf 9371765740242601426990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 137999447851020) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 855771899660582926) (lf 1859795) (lf 1859795))) (node (node (lf 8412490009117514285188) (lf 1080977169192976462) (lf 104459913527358) (lf 8412490009117514285188)) (node (lf 138551150198964) (lf 9372080995515052818484) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353243) (lf 1022421579353014298) (lf 16980353243) (lf 16980353243)) (node (lf 140204511772862) (lf 792721505279934484) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1253509) (lf 3522869) (lf 1044917583902130198) (lf 1253509)) (node (lf 6936768500368374268044) (lf 1144014369366392860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 8265123241897275113548) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 124807858077766) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 3391851) (lf 96767761432624) (lf 10403094675)) (node (lf 1482805) (lf 819749698234925100) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 6936804511016068513804) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129237069837) (lf 981880382318559239) (lf 855780692532379696) (lf 51129237069837)) (node (lf 101717040758936) (lf 9371954891426951331886) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108004270019068054) (lf 137999447867406) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 792711605111881742) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715398561535624495238) (lf 1135026961791287386) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341883) (lf 963870383869182006) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 138001327063100) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389533793) (lf 8560081965106489327636) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10403045515) (lf 3178821) (lf 6936768489915630878746) (lf 10403045515)) (node (lf 105015240155307) (lf 1008919572671741980) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698537163) (lf 9372081008709192351820) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 5534662810227242549260) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3187075) (lf 990896382364319806) (lf 810731505810817156)) (node (lf 134702322458773) (lf 8265105209906579554348) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794259) (lf 8855473106447699329120) (lf 1794259) (lf 1794259)) (node (lf 7584161873) (lf 76972122832908) (lf 7584161873) (lf 7584161873))) (node (node (lf 6375530511) (lf 1144013270325116980) (lf 846777891324133432) (lf 6375530511)) (node (lf 105015911211163) (lf 9371765743541136310324) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1022424877485293588) (lf 15101272217) (lf 15101272217)) (node (lf 8121147481) (lf 7305766415188206534670) (lf 8121147481) (lf 8121147481))) (node (node (lf 11879653543) (lf 1080990363332509798) (lf 11879653543) (lf 11879653543)) (node (lf 516153) (lf 9298194941127789690934) (lf 516153) (lf 516153)) (node (lf 53332555800657) (lf 1022420480512458788) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 990873288190951444) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548899) (lf 3260685) (lf 7010456384819777716246) (lf 548899)) (node (lf 15637749925) (lf 131949449314309) (lf 15637749925) (lf 15637749925)) (node (lf 466993) (lf 1144014369366933558) (lf 466993) (lf 466993)) (node (lf 15101296856) (lf 1022413883576811558) (lf 15101296856) (lf 15101296856))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 792718203121172506) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 1135020364117164060) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 8855401038958056620110) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 8117206980551277395980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 108862389338182) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 8855419034664868462636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 8560280119092047478796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288081174635429902) (lf 1080963975187660854) (lf 855785090578890808) (lf 1288081174635429902)) (node (lf 9224227823600260169882) (lf 837768494790950964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1022401787874983958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8120901689) (lf 7305793436785970806798) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 172037) (lf 3408159) (lf 747680006884605974) (lf 172037)) (node (lf 12550758563) (lf 837764092583575580) (lf 12550758563) (lf 12550758563)) (node (lf 15369609413) (lf 981886981401952314) (lf 15369609413) (lf 15369609413)) (node (lf 134706081112293) (lf 1044959919931719728) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 3154239499) (lf 3293521) (lf 7231979445490303877146) (lf 3154239499)) (node (lf 91882494582086001678942224) (lf 1135030259721961500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130306960629901) (lf 1035941172046774350) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 675616916227932172) (lf 1941613) (lf 1941613))) (node (node (lf 10805780631) (lf 113258757996572) (lf 6789194543922755797030) (lf 10805780631)) (node (lf 101717107859607) (lf 9298239971626505338924) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832672917) (lf 1144040757646000230) (lf 14832672917) (lf 14832672917)) (node (lf 2056437) (lf 720660612304289806) (lf 2056437) (lf 2056437))) (node (node (lf 55528357437477) (lf 112159112495180) (lf 8117450201319434911804) (lf 55528357437477)) (node (lf 8389107741) (lf 1008905280631341108) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605901) (lf 137998776385558) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703836) (lf 8117243013746342936596) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335889) (lf 3506477) (lf 7969840199041750106134) (lf 335889)) (node (lf 95119232770189) (lf 837768490630152220) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 138001460740158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 3318163) (lf 846766900637040676) (lf 5436219409)) (node (lf 3959857203) (lf 8264925065921484406828) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 1026938370838528086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 1044923083876270092) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868939) (lf 918828887084204039) (lf 8117396151526836600880) (lf 120409073868939)) (node (lf 31339772813353) (lf 9371783754641110941742) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 1022421578413490188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131061) (lf 1044923084010487822) (lf 8121131061) (lf 8121131061))) (node (node (lf 56628003282983) (lf 1144027563976278094) (lf 1044942872669454404) (lf 56628003282983)) (node (lf 4228341815) (lf 837769594302578742) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 1022435873004388378) (lf 16980353229) (lf 16980353229)) (node (lf 8523849825) (lf 972865490375082004) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1646737) (lf 3522871) (lf 855771900465889306) (lf 1646737)) (node (lf 8707709976289488437388) (lf 102262634922012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 9371927886321861476428) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 15234482256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 3457393) (lf 990893083829436472) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 8264979109117012951084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553310987325458780586000) (lf 9371981937213971415130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 7969822179145682452492) (lf 17114734831) (lf 17114734831))) (node (node (lf 51131384569869) (lf 1144009971790233646) (lf 891809489551409200) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9372026949020989390894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 124804099866638) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 7010591488410552565774) (lf 8523800631) (lf 8523800631))) (node (node (lf 1384489) (lf 123154228772960) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 9371927874227233570870) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 15235022928) (lf 69825364418639) (lf 69825364418639)) (node (lf 991329) (lf 828743701605318676) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 828750302433181718) (lf 1335429)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 8855364999165921312826) (lf 13624713411) (lf 13624713411)) (node (lf 15101264032) (lf 1022424878693253158) (lf 15101264032) (lf 15101264032))) (node (node (lf 80999653353768227677749252) (lf 3391821) (lf 7231952423892539605018) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 1080981565829988380) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8265123242996786741326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 6051198665889813790732) (lf 1941707) (lf 1941707))) (node (node (lf 963853893275631750) (lf 3408255) (lf 127554087092304) (lf 963853893275631750)) (node (lf 34638441930775) (lf 8412724198492798189612) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352197) (lf 9372081019704308629600) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587504) (lf 6789068429939049660430) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123156108083344) (lf 918836587491065914) (lf 7969885253729721565240) (lf 123156108083344)) (node (lf 4094124061) (lf 918833288083767348) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1022408384944848918) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007707) (lf 8117459183229922230286) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3522847) (lf 792716004097916950) (lf 1220741)) (node (lf 33538393350181) (lf 1008900880973791260) (lf 33538393350181) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 8855446063959214129210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022425979412856888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198697611) (lf 3490135) (lf 891797394923503642) (lf 113811198697611)) (node (lf 132503030849705) (lf 125352379449372) (lf 132503030849705) (lf 132503030849705)) (node (lf 1062970472097464460) (lf 1135020364117508174) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393365) (lf 131950321729564) (lf 7231952430489609371686) (lf 12416393365)) (node (lf 105015642742935) (lf 9372080991117006307372) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679371776148) (lf 9372081028500401651824) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056439) (lf 7010456380421731205134) (lf 2056439) (lf 2056439))) (node (node (lf 88255274378863047984037892) (lf 1144026464464650316) (lf 103360401899580) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 1035926878395613236) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555702301) (lf 137999447965722) (lf 53332555702301) (lf 53332555702301)) (node (lf 9335178535360133824700) (lf 6789095454835348815892) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 598057) (lf 3457327) (lf 855766398881218582) (lf 598057)) (node (lf 103915728511117) (lf 1135006070465789980) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 927853681478058060) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 1022435875822960708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3359079) (lf 91270203293734) (lf 10805715085)) (node (lf 12148170915) (lf 6862999537914772619308) (lf 12148170915) (lf 12148170915)) (node (lf 113813011087502) (lf 1080981566367072342) (lf 113813011087502) (lf 113813011087502)) (node (lf 1957999) (lf 6936768482219049484300) (lf 1957999) (lf 1957999))) (node (node (lf 119859250946186) (lf 1080958476085460999) (lf 7305757426680649449520) (lf 119859250946186)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 1022435872064864268) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 7305658328797149446158) (lf 16980549861) (lf 16980549861))) (node (node (lf 88858040197222780681601030) (lf 1080981567373705302) (lf 1044943972181196870) (lf 88858040197222780681601030)) (node (lf 4228309039) (lf 918834387595395126) (lf 4228309039) (lf 4228309039)) (node (lf 6510338139) (lf 137999044821018) (lf 6510338139) (lf 6510338139)) (node (lf 1040505) (lf 6493992585651732906004) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7379454317793767374980) (lf 3473723) (lf 990879889287249946) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 981896874993221660) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 8855464088253328293964) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110461608) (lf 124809066037336) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1220629) (lf 3424627) (lf 882808891795603516) (lf 1220629)) (node (lf 103915996995749) (lf 9371783753541599313964) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461164236816) (lf 1135026961187274842) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 7010609501709550452748) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127759) (lf 981883683739484212) (lf 8560280138883256778800) (lf 1812127759)) (node (lf 105016045559987) (lf 6863008549512073887796) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584074776) (lf 1044959917650018318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 8560117990604973473806) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046766631) (lf 1144037459715145824) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 9298167919530025418806) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 138003474546780) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 8117423157731438084116) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 87970997207062) (lf 1204363)) (node (lf 3959808043) (lf 138547525812344) (lf 3959808043) (lf 3959808043)) (node (lf 8338874188302428700867) (lf 8043744288718243676218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1022418282294476848) (lf 1876195) (lf 1876195))) (node (node (lf 774698310208405636) (lf 3440975) (lf 828747000140202010) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 1008926169741606940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 9371927887421373104206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 666609716033650700) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 95666437472284) (lf 1044956070567280732) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9298167914032467279916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14161584277) (lf 9372026978707803340900) (lf 14161584277) (lf 14161584277)) (node (lf 958547) (lf 5682272792713718054926) (lf 958547) (lf 958547))) (node (node (lf 123156108083344) (lf 102263507845178) (lf 101161378644024) (lf 123156108083344)) (node (lf 33539064438813) (lf 9298086853637220974644) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820241050) (lf 1022421579084578838) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056411) (lf 1044913185855504398) (lf 2056411) (lf 2056411)))) (node (node (node (lf 188423) (lf 3260709) (lf 7305739397988488773654) (lf 188423)) (node (lf 90671650296583557193433100) (lf 1144008871808172060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118211393167559) (lf 8855473085556978401338) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 1044959920468590648) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 927837190414786694) (lf 3277145) (lf 1044919782925271066) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 1144040757645852700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784583) (lf 8855419057754612645974) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 792721504743063564) (lf 8389500973) (lf 8389500973))) (node (node (lf 14564139161) (lf 8926461980) (lf 8560118003799113007142) (lf 14564139161)) (node (lf 7010591510958326464662) (lf 8855256906177794457646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854576788) (lf 1022399588180606988) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056419) (lf 792721504877281294) (lf 2056419) (lf 2056419))) (node (node (lf 125906229436579) (lf 981897977524863054) (lf 990895278423507004) (lf 125906229436579)) (node (lf 139100905971885) (lf 9372026952319524274228) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890977997) (lf 1022418280818081818) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204310388927) (lf 8117261028144852451348) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1384583) (lf 3309873) (lf 82469680971798) (lf 1384583)) (node (lf 130304812884133) (lf 1080963973643681820) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 8855401037858544992332) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 124807857963078) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1543675923) (lf 3506535) (lf 882802294725836848) (lf 1543675923)) (node (lf 12282388627) (lf 9371756731943835041836) (lf 12282388627) (lf 12282388627)) (node (lf 1071970524325265550) (lf 1144031961552978006) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584210991) (lf 8117360102938608271372) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537051025429) (lf 837765197128482862) (lf 846773493277622320) (lf 33537051025429)) (node (lf 101717040857256) (lf 8855446057362144362542) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804116066455) (lf 1022399588314824718) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 6789194530728616263694) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005338427555) (lf 1144031962022789206) (lf 1044953867785846872) (lf 127005338427555)) (node (lf 34638576148527) (lf 927841586850152502) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338127) (lf 124806382223408) (lf 6510338127) (lf 6510338127)) (node (lf 8389599345) (lf 792714903646765076) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 10403029131) (lf 3375425) (lf 8117315074638915878938) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1135019264605519900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698520779) (lf 9372026965513663807564) (lf 14698520779) (lf 14698520779)) (node (lf 1080992018976014504) (lf 138003474006108) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516071190675) (lf 3375481) (lf 103364831199292) (lf 99516071190675)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 8855464099248444571744) (lf 6107586627) (lf 6107586627)) (node (lf 16040714415) (lf 855760901323079692) (lf 16040714415) (lf 16040714415))) (node (node (lf 6375563279) (lf 98964972961844) (lf 846777890384609336) (lf 6375563279)) (node (lf 103916399583387) (lf 8264961099116549947444) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 7969840194643703595022) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825606697) (lf 125353252028516) (lf 3825606697) (lf 3825606697)) (node (lf 1144019321196298414) (lf 9298185933928534933558) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018385) (lf 1022408385884373028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 1044923084547358742) (lf 1597587)) (node (lf 11611234443) (lf 1144052852743716988) (lf 11611234443) (lf 11611234443)) (node (lf 11953940561512800755716) (lf 963872582892437562) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3178833) (lf 846761397710192666) (lf 918828891648401540)) (node (lf 3288719405) (lf 1144034160575987740) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 9298167932724164952142) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 6789077436038792790028) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 100064618266652) (lf 6936768495413189017636) (lf 3825410069)) (node (lf 101717107957911) (lf 9298185928430976794668) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443449541) (lf 1080990362460094566) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 6936651389728249266190) (lf 811059) (lf 811059))) (node (node (lf 12013838499) (lf 1026932871938015239) (lf 7231979464182001549372) (lf 12013838499)) (node (lf 4094074909) (lf 8855419039062914973748) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 124804636737558) (lf 1810525) (lf 1810525)) (node (lf 8389566525) (lf 6493929535256949604372) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1237127) (lf 3309863) (lf 8560117995003019984918) (lf 1237127)) (node (lf 97318390292645) (lf 95665565057052) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 9298239979323086733370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 124807186989116) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3440987) (lf 8560280126788628873242) (lf 3288473615)) (node (lf 1080961229026295952) (lf 138546787581980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232104501263) (lf 8855446079352376918102) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 87970326118412) (lf 16175177933) (lf 16175177933))) (node (node (lf 6107144219) (lf 139646903238684) (lf 855775194974240806) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 8264979110216524578862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 87970460336142) (lf 1859763) (lf 1859763))) (node (node (lf 8412526037914533249156) (lf 1080977169327194190) (lf 990896377935134782) (lf 8412526037914533249156)) (node (lf 138551150198956) (lf 7896044233139708969014) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766861) (lf 1130507970409906202) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204511707326) (lf 828750302298963988) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1384581) (lf 3408183) (lf 747685509408800794) (lf 1384581)) (node (lf 8707709976289488486564) (lf 927843783054671900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 8486484170782192386124) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 1044959921408114758) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3457387) (lf 1044931881311469616) (lf 12013707411)) (node (lf 33538930286629) (lf 9297978762848117375020) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192783) (lf 1008926171352268890) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 7010591487311040937996) (lf 8523735119) (lf 8523735119))) (node (node (lf 51131384569883) (lf 1008901982968873006) (lf 882802289357127728) (lf 51131384569883)) (node (lf 101716906541208) (lf 9371972905825460846638) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 1022418280012775438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 8117360104038119899150) (lf 8121147479) (lf 8121147479))) (node (node (lf 8486285992611741450374) (lf 1144034161046044762) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 124807321747518) (lf 6376087639) (lf 6376087639)) (node (lf 1024113) (lf 6936804515414115024916) (lf 1024113) (lf 1024113)))) (node (node (node (lf 11476787339) (lf 3195205) (lf 7010555466210603302938) (lf 11476787339)) (node (lf 97318524510351) (lf 1026933971449659420) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197963) (lf 8043744299713359953998) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 720654015100207116) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3219847) (lf 104464342827070) (lf 1237015)) (node (lf 6936804533563976614036) (lf 8855401020266358947884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728707) (lf 1035951067651424352) (lf 1728707) (lf 1728707)) (node (lf 7584161841) (lf 1044912086343876620) (lf 7584161841) (lf 7584161841))) (node (node (lf 6375858199) (lf 1144013269854748679) (lf 8560136028093227171896) (lf 6375858199)) (node (lf 9224227824150620029098) (lf 7600896326860307644468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 1022425976996937748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131097) (lf 855761999895183374) (lf 8121131097) (lf 8121131097))) (node (node (lf 12416524455) (lf 1080990363466727526) (lf 12416524455) (lf 12416524455)) (node (lf 516145) (lf 1080963974181027894) (lf 516145) (lf 516145)) (node (lf 6510321753) (lf 1022421580024102948) (lf 6510321753) (lf 6510321753)) (node (lf 3293449) (lf 720660612841160726) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p34320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac34486bd0e4a2ecc3dc926e90a71b0423e92b28fdf214c52692b70f324a4c34784770b262e3c7c883730fde46fc2d9927117713e469498477171e214c2c9868f149a130495b87991f221eb48db85b317714a4e4298a4d028e130495b879912f24a4c5ca92c506e63e449728bb90f922eec1f492dd16654b962dc87ab0e561652962c4c10f324b145dc92e38b724b6e27e8594a58b1f243ef92c4a527482c2604f91874e0e8c5dc8ad30b724a4a429c4c10f32214c24185b50b31214e96d8bb910a611f45ca869712f21e6495b92e317361f245dd92d70f722ccc05c876f01522ebc8ef842d1f214b8e95392a890a71e6496d8bb90b3a1ccc3e48bbb10a61ee2970c1050152062294cc7990e820b6416d92990b391fbe3f783d507a22eec3b98b78a5bf142401147ef87aa0f4c5dd87ef16654b7605c80a91ef54b6e26087990b7213f42cb52d984461a9296bc79904460fa437a87c10e6a0e1a96ac42709514b4e27d855ca5a31cb43a08530a5931e6411183e90dea0dfc39a87c09177243445d44c189822e9c95b819121ee0fe43ea840321fe2eec87492c787ce0d5a260ca4d258e2e8409f8ba7256e1e640c8907106e61f542608bbaa58f4b1c2de92c8a59f1e64114814707094b36033806b031d4b2696492b703224452965c43b03254b269638ba70f3229342d785a5171e2e8427e847723b54b1e5dc87e1174d4b165d98bbb25871b9c3df52c181523d1295fc6e924691fbe37a87c089bf038c08a44c18f7e16943c792b70f321b3c37986e70dda2e545d98baf08de137c2c488bd0fde2254260842d17361dc43de52bd8ea214c295dc4ff0a02008a95cc43909990af610582b685730af403282b8a56f4adc5cd92bb257a2e8423e92b8a57b4adc2ef8b9aa5774adc5cd92bb0bbe2e8295dd2bb256e2e6c46e8bbb0f324af42ce8595028e051452685d50bd22e9c5ca85b917721efc5cd897907d20f9c1b98b79022a04141d3901109a6032c05852bda57623745dd87990e661ee295dd2b7173623745dd86f3257317a45ca52b791ba2eec3cc92b71742140c95c86970de61b9c2ca8b951766175c5d385b924f54ae646e8bbb0ee21e643dc52b791ba2eec3b887990bc62e5437987b8a56b15cc2ad45618d820f0a2adc5610e66156a959c6e90d494ac623f847b0045190e30a8642a55f170c30652ad8c321bbc21d87750cb14aae239928ea5531f245dd52a78ee21ee2952c3e90f754a8e1f587baa54308040fd8634a503186430e81de91b71fd446d868691bb1f4c5d988dd0d7a4a0246ec7990f921f545dc9273174d230e343827511ba240c42547f18fe2230a94fc90311794a762419298a53702140a292998902008a94bc47908ea008a902d20511794a5600f814a882b021420a80eb00454a4e36587aca523186c30e8022912323a4448528f8d9a48d2946c6170d8e48d2429c6e724f11fce3f98852a517190442688d391f6234a1acc3590d0d4a262168642a50f050c838528591aa23a445652838d0e230447488dea5031f245dc527f85920d9293ec21705920db293dc7df177149e63ef8bb2a4ef1f145dd52758ea216f43d352738b8649c63a887a6a4df1f4c5dd526d826e0d7a935c7030dfa45c2934c5030ac5499e05b80cb019a4352932c8bb121a2402427c8e9109d498e42788e91221498605c80b7002e018c087525f808207743789216a4bb00b492a80fc8ffb23943fe525b881a10fa184c03103f6066c0df42ff85fe1cb4184525981a6065a04bc02d049e025a92bc5030b2d495607080df0e85494e166837ea4a304343bc810ea49f0b2c19d524d805e0b2c16b80fc83271ddc0c9524b8e6a1d042ac5249805e04bc03752298c9a117c914464f8c32193c35252478eae0c0a922c19b0379490e18182ff0eae081c33952418eb20c0a91fc043082211cc21e523d8082086410d81dea477185c30d8428a47337942258de6a46f116c25452358f32087435250c183d607c48605229808248a2919c04103fe01ba918c0dd01f948be1f686f507e148b606e812f01f948ae23b86a4a45307840108440a44f04cc0c652258086117c037510f8dfe1c0c8875223849e0b02910c6190f2a1dbc3a1521fa4320264366825ea43b0dcc0a4521b819e063290cc02d012d20ce47f8832a42f07ec90b41958266065290bc04103360782443c04103fa078a435c8fd110d1c664358903104d1c5e3c586790b120d9c45d87190fea24043d046798f1621a443887f50fe2240446185870b121c5c33c87a0a42b0f6c0548186a4270dac908c7210b15483e3c986c30e9e1ea23b3c78d0ece0f843da520d91de23ec436520b89fa16d48fcc79723f1482637b84d6a40f243443452058fde243a8f0c4d9092f11a424b51a1a3c216728cfc43900453bbe8cf8eef091e4682901c2cd060d18ce30b8632a4031de43a148798fe621e28ffc14306d947f60828184a3f71e5c28191f988fa16528f7c79723dd47de0dc91f58c2e109c31c51f3920621aa8f8c2c706c947be23e91ed8a0616721acc90311b90d5e1ac806906ad47ae16982d903c147a63c7814306d1479e1d1808d1d7547961d191e3811a05b28f0c5090a16008a0c9c6190de2076c32c41918322018c0c951df882211128eec7730f81476e2de85948ba31744234842d098119be0318069058119b6336806d0cdd) (ReplayFast.packedGroup 6 0x16522cdc7970b35226e3cb889a8f571e4c3d5409d805a027204cc02d0131068e30e81a2882f186c20b40fd805e03f205ac03d016902e601e80b88cb3186432c410f807e043a088c03f0221045601f8114822700fc08940b7807a02da058c03d016102ce01e80b2813700b404d409f805a027a086c03f021918d630b86348caf186432b46558c321952329c6190ca506ee01881ba838700c40e141bf806206fa0e0c031038110a6019842886ff1e641bf43818f320e021c1c79907050e163cc83848c6f185c31b46398c2e18e23d7c7930f5d1eb63c987ac8f531e4c3d447a78f261e9a9b8c78b26e14b4e3cb92d2a66f1b0499b528180824a0291dc03324754e5e60093958fb62ffa3dcc7950f714e4e2798be08fd71fac004538f818e4e3a9c8c8a309dd4e3e2259302a71b02c403f938b81021a92565d38b05460a94565538b96ca0a7c593538996d20a8c695538789aa134c20884408827110430d84130e854e1634e8229044e1d0c9c1c5050a0e008a9c0d0f10c0643ca9bfc69d0d36021c948537da252450c188902aa6f7438420390d2a6f302040595377807a010414b53758d6606ac11c53738bb2179467053718f1e1e34679536f8086156a9b6c6dd0ec61ed29b5c61d0d3a06fc130536988d213642615367856a4d0a9b2c40721d14c5600d847f26294d8e27d8532a6c304d40cb535f826e0d529aec6e926b711cc26953599d7a3f0c0b190fca37b3e148de84b923754d5e01f804106814d567998f1502aa3a229a9d06f203605bc7a153518022004c0a548698c2a1b743b581cd0c811fd63fa8868908b23a4422534f805a00cc259534d9ae634ec0aa8daca69710b472e5349a0c23ef40aa8eb6a68f1ba426a511b879e0b141a286130dba1dac0e6911b062a196c433864110f623629a2c21724fd47c610b91f0a6871ba438853418dca1c3299fc3e70f752266474889891bf3aec0aa906490b73eac78581771f95152e2a58742891706ac42d44898d621d343098791042e0b1c1b2886910de243447488cb11be188c343848b0912353299ec0a91ab54cee16382e6919b4bf499a485b8d66184c3a6839d058a0d1431282e7119a23a442d533984260e3493f5337805a00c4156821904c14c9e14f9326a66b0b141a28314a6671a643885331909e21ba997c3bd04c948369068722a5171b743b581cd251609e2424c90d10914cb60f48e14a6334c64028532b84fe0a141c353298dd21c2a89bc6eb04460f9414d512f80b6017c15b47bb8dce1eea88dc0310066446c89b8621225d4c9e1088274a64b1f844f6532391d22332990c7950f320a141f9531f8db218fa3fdc8f50ff60142981c4ed2606014298ec28103bd205e47e8816a61b04cc98648ed920623b4391531b8a7e26d2407c8ff101d4c6640187f8a62f04ac08653158882135a989c2c705922dea430c8fb10c12b561cf83a315a94bfe3a688ef91f623bc39148b591ea22d22eec5dd25fe32ea2eec5dd0bce3252942c7690a864a1431f53119142200e47f8802a61f04d4986c0d300dd4c2e8f9885ea61315c43fec0510ffa22da981d3030ff54c1e2779305916a4c0e47a88a2a6030ad4037483591ea20d20a7c13700dd05360a7801702994bfe2f08c8aa5d7093c1df52e386d222ac2c6453786820ce40718129021d14be297872b0a6d4a96209840d0a5949e63ca86f5254922ae439887b118920ae41584c50c06151c0c488ab11f620a2415c89911d220ac0c452758f2a1dbc37687baa4e71db497551db8f2e49d25d6c79324e52b4e47d88aa8da71b4c2608b86913713f48ed47d19192226a369d27917721b2c56982130d862eb430986c9171e1af45d987910d4e1a3434486d317761efc3dc83c50ede1dcc5d78b790da20b243e88ba108d61a1c46f88e910de47fa3e8d27917721b4c5dd868d0d121ee4399868f23b51b4e93c8bb90d922e3c369846b0fa22e82369d27917721af45d986d30d962b4c10986c3175a184c3648b8f0f221a9c34388df11d221bc46087d117424b8c1cb8a4ca5c72934909c791028216a490947d1a4f22ee435e8bb30fa22e9c347868d25c54b6e43d8872a4f34b6c56986c124f14bf643188d591d2235296dc79107324bf4486890124f21a9c347868d0d7e1aec5c78bad0e921e842cf85a725b62e8297ec39910d24aa4109868d0d1249fc5bc87730f714bee14f8276a5f3481c480527f8f220f1c93f52118f220f2c0a192f106ce1a1490852f789e6172c2c252f58f22050c2e78588a5e701b416052f1879647a2977d2910d494a2630a9288a5db033405952eb820a0c6a974c42d0c7d4b9e35e87a8a3c316bc35c808d23c14b96104835ea5bb118c03752d388ee13f42dd859aa56f1ff4028527b840e19d246ec4f30a891fbe2b992d289834adc3cc87ef098223745dd92a70f722e6c59989790ede1dcc5d78b7906ae04140e6927b2052044c09390cea4f7221c0f2801d022a40bc203903c898313045dc927b17661b9c954527b898249ea3f7c4c117724b7437587ef17654b762608bb9255249de3cc83e90f7d49c632686728feb1fd4420526f8d7e1c2a3f7c6f524ed130626085c30fdd3e4637587108fdf1fbc5d092b70f323e441da926f24e14b1646f8686a5271b9c3dc526f95a629344bb86c90d7a2e3c5d985a9011a0a94782916d01a2027a7c8c7990f5a)) (q (ReplayFast.packedGroup 6 0x23e65ff931d17f623e497b88d7276e2ffc9ca8c01239e24443928733263e2f8497d8bad0b862f343618bf30cbe4e4c8ec51cf97b6235c5ff8bfb17aa110c21691cf0cbe4cac5f953b797fe4c745ff92a70d121f6c5d68c00a76b170430353b381c64ec6094810c91af083433a48d188de13cc46888d7253e1f44457858d098e05bc2a453af8b8614c29d6c54327572b4c45f53a9825e03f29d3c22306fd21ce93285888e3b0f74439871ca74b01f405c53a3a4aa03f27cdc7331f3546763c387832339475e8eb9198a4cb49943d053a1820e205c3f652d588e61b142e092d4a73f1b243d34adb80fa02ca47cd2f711f22ffc56d931d0dea1ee439287330fb630042dc8595273b1a3c3d3539b81c6052256dc8f917c22b6c2f285df18064e1c5ed4adb97fe4bdc47c931d17c22ffc37a9277270e1ee43df8bc517b61c941e2814309e61f6c6008bad0b864bec36587ab179a2b6c1c4846b0426488a9cbc47309994e4e2d48a5691c7168423588e2a71f16ec9c6c4fd0b294e1e37a92a6a6db1bd43df536b8d8a1d542138632a67f1b242df87a68ba313642e84f9b88fa16542dc8f9aa6571b0c5d6531f88fa16e42ca531d8f9e300a98ac89911814c3637992a6a3af1e148eb52fb8d92171c3d352e989e6169c235858497d716dc2ca4b378d2e1ee247cc8f924fa1dc459b87b90d2e1bcc5ea85e30bae2f845f585030b2a16e49cb4f9b8fb6300259bc8f924fa1dc459b8bfb272a30049748bf325f64c345ff865f0f721bcc5ea80a91cc23e6a986c20b0ce14bee9ca8c0125d22fcc5fd8bff0cda197c8ce840722e14bde5f587e717fd4ba63618bff0fce2eb45f552e388de1612970c0e302194b162ad85590a0e0432951c5030b2949f693e8c02a5171abc3d0527d8f9e2ffa8f8c21706d944ce10586749cc3033405b44cf8d2e133a47ccbdb11f217542f485df17d62f549058be091f34e5c5ff8bfb166e1b7447c86890d1e1a9c36186c90d9619b45f98bcd15b6197c108913317b62fec30a844317aa10b447e84691cc249f2899cbdb233a13343c3842b23e2226c9c948f9a72e2ffc5fd88f90cb6197c5f9874f0c661e9c31a92170a324a143c18785226618f48c75285881a110247cd39717f62cdc36e88f917aa02a494248f9a72e23e49458793130e1ee49c38731243e0194065867522314a2e5ff8bdb17f62cdc36e86f308862f5421680a9250a1e148c9528597f62f6c216861511fa235c3e884c708de476c5f0527d86b22342488c6f30f7123e69428b3718062fec9cb83e317b617ac47c89110f1a1b7430a927d0d1e1a9c36486cb179a2b6c10888e108d22f5410883e30bd623e4488884f0dba134c081c0a125f5040608081030fd61fb2942cc03272e1a2493ecbad0faa2faa415c5d71055498601d938ea4bb0f4497052238f224b8a90fc03d2719484e30b936aa3ff004498a51f18c2a4a128d0c46b242514de9ab8536921f04b492e490d8f2e4682481c02d243d23fe30a928a91fb1da497448fb8f2247fa2e8c6db0ba123e63c6936c91eb1e5499f48f38f2a4a8a478c799265523ae3c891f091d3185498f48e780824c72472c2092619238e3c792f6919f00fc93048c987ae49f231fc0d124450da63c883688c47184c31140f1804e03c220dc6150c7d06be01481ae836300a40d841ad805206b2015c02b08351076015841c81270094049408f804a023a048c0250121041e01b810681eb009c07a40ab806a02aa0e8c03903a1073e01c81ce883f00ac20f41b3805206ca079c02701e510c601d8430886700ec219442f807610ba21ac03b0869190630a86409087240c421488f9206223a400c90d1001229648688ce91032394440483791ca20da403c8e5100d222e47288a491132394445483d91ea20f2408c8f5102121ee47a888890cf21ec433485d90f62172417c87b105d209643d8824915f232445748939192224a416c8c91059208e464882291c323a496248c791d2239a442c8fb11f1216647d885890eb21d444248b990ea22e2454c8751151223643a888c90af231c42b483f918e20fa41cc8c7107121fe47f887e8fd723f43f5483b91fa20ea391c8f30e4522f64788722900323ac391468791c61a1a3ffc8e10d0d014640080508ff31ffc02847f78ff201423f6c7f700a100263f6800890e721cc43d89150f691c762f283dd02860d9c390878d06d21a1438e867f0f6a243c48188bd0b190d963c8836486db1e441b643678f220d9a1b5c79106d51e863c587a08f6b1e343da45898f1e16222c6c78f0b1916163c785848b0f1e3c2c3458b8f1e162a312c6130c494de601e9378a6cf1b049b35317807e4c5a3ddc7950f754bb601e92eca7331afc9a1534f8d7e4d3a961c79525854b9e3c992e6a5271e5494952778dea49da953c795254d494601f9250a4bf07ec92f409781a2025a950c6172541496e021925a89bf00fc26f51ed8f2e47b292bc79724ad494e3cc9252a48b07ec922522d805e48b2914c201245148c6017923083bb01040ee41df8082077a0f0c04103c1079602081e48883010c22044458086111221fc043087d10f6021843c8887010c22151df8086477a3dec7950f791efe3ca87be8f831e543e051dd8f2a47720f1c04103c506f601881bca3d701048f545998f2e16622cbc7970b2d0e1e3cc83868b3b1e5c2ce45958f2e) (q (ReplayFast.packedGroup 6 0x8a4486552189e6163251dca3f0fb61f9c51d41c3840a070aa8fc6190eea502aa8ec533094614c2a16c6bd284b0ecca12540b89f650b242ed2e90b4e502a38ac1ab10b91c4e38a86890e2523f630a88fcaa37049c0875519a96e019c9b055178ee21ef2a8ac43b285654342b18659262e080400e81dcaa2704a4089551180c6043294cc59d09064a62a87c5030ab1543621d87750ab1542e3638262aa13171c3d6550780ee0e0aa17c799285d541623b91eca3eb1d548fa550383be0ce2520c47d099928f610182b6947728ec51e8a40a6770d3c99d550185a60dfaa47c6690dca1c2a51ed48f147a53fe35e8baca9fb1b9c95354fb91b62102a47c7e5147d2176a4782c510b953e63ca877329ef0b2c3a154f584260d92a79c7770e8553c60cd81dca3ef1b348fb54ef88ee120421454ed87c247f2a75c62f0a6553a627d857ea9cf11f49c646358d8e18d2a30c8d910ce0c6a91fc441087a48fca3054e581ce03943a154bb80ea032490c8099293202c423986f72975493609280fd0eb20434928924d0e8521ee0608091100a21ec25c842ea9c7007400c80cb024e02c40ea810ca9c3032c0c654df8256154408744b381ae03d2255c4b30d1e12aaa6ec4a7093e1a92a6dc2d9044e0e12a5cc449081603cca5c802a910720e444154d99076073c13480b0a9af009406287eca9ab19242a78440a94f118c35f94a6a9a719d4a68c6bb0ce5533e3ab863889ab102c01544cf899e1352a66c03b006e414aa65c02b10ea2022a64c675298f01a42bf54c580da530e035835ca983018c2bf544980d251229c7c477271d4d6e379935aa97f1c943998530a97b1a2434b84aea9771b34a0e54b990ea2052a5bc1350afd52d632e8ccaa96701b415f54b18ee61ef2a57c7770de2076c32a54ad8d961d4c3d7433f8082049406d806f03a6043219bc33f0e6a0cdaa55c12101ae14fc08354a98a1e147c3a154a78c5210a2a52c2d705a20d6aa51c0e90e85495606b80f285fb081c00e925505fa528631681bea93f1924339431f86560c7c3a1549d80ee0262a4dc0830295526603a80c90165525e39f87310679525623e859ca927080c0df5491840a06f2a47c2c5068a0b9aa46c5a70b5629c2a45c1990362074430f863b0ce54b7601992dc8a871d7c2b385cb0a8552263ac92bb0a65458609782f506bd13ae22a844f22c11396272804909d5521e0978306a90b03341429321243d520e1918112a9030c8ca3fc12906b951f69c1855ca8f71d042ae5479842e09da942c45b250951de0cc81aca8eb09340de5473850a033415b4acf874a0e441d08acea8e30f6c10b92150e320da2a36c21d28da50fa900c79905a64802a37c21d070551b63968384a8d702a473f544785a6511aa34c0cf013d519e0938112a8cb032c05b54638dde076432c54618dde1a92a2fc0770295517603e814aa8b7032404f545987c61b843da54578ea60ecc16687a90d220e12a2ac0a91e7951061e89440a8a71f543f38d2ca8a31bcca1a544f85a60f9ca199434a89b1f54620544b858e0e2c1b3544980c60afaa23c3e5288b088c1c3449988d61262a21c8bb103d5106082876d287550fe36583b50f514c469888092a87b038c087543b868a0b1418b543987a608449fd5437829a419aa1ac77307ce1f02a19c699070d50c636587a8a85f0b4c3a1542d8eb21d0aa15c6ef0eea10ec329474d83561d3431254298d0a0db2a13c39b157150963a987a891e71dcc37a88f2a8470864131542184320a62a0fc7570e85507610c86a4a83711bc37184c6a8331bb432c541786ea1d0a902d2050b11505695886a4a7e31fcc34348a7873605049f8485790ae229aa09d385070950463ba8742a7271bbc9c954058e961adca02540f80ea008a47fc0a911fd2fee3a58bfaa81b1b7c3b3540b8d6a4992a04c125021918d60dc8634a80f073413a52fda5fa0c52a02c3ab0f41500e3e387d91a595006a0087d90f863422a00cd2d0f8e34129ffc22907054ff6237846b189947de3aa91f6a4ff084c1cc927ea7f702a43718276900320044805369859249ca45ec0a90dc64da22a2c8bd0a894fe63518262a7ef04143b688dca7eb11bc05486e309854fce1648366a7e319e41b353ef8256044a9f6c82f11894fae06784ac970b2e145da8395187d2e161d6839b17094fa636281bc90bb217439153e783fe078a568cad1075a0ea45934ad1976a0ebc56852ef828e05141be92eea7cb019c21453e38a6214bc9f0c75508514f7e27d8530a7bb04cc1ae53db827a0d9a9ecc2cd06054f5e87b90ff20e24f561b9814ca7a71d0c16c929a84af095c35253d1824e04329e7c1b9279b1b1c31c53cb87661eba9e4c38d278f084c1b453c58dee1a929e1c21d06fd4f061668742a77f0e1411183f4a77b01fc05c53bb843a494a9dcc22704524aea93ec07924312fae23b8bea91f323e498e927ca76f16a42c45395904605b29c9c43b09994c7e44d868f23b54c763b786ed0f71478e2d0813f23c5067e0cf81baa5ef07142158658917b22bc45e45c58b8a4e7a8ecc4fb0a59473e214852c9f37043400b80b8980708040ee48f991f24bdc03580670af606343074bfb875a1e825f0c02b10ea01425edc6c30e9e1e9a47bd21f09a1229645288f697ab01f405848f997fe4bdc9db8bdb11f217a42ef85eb17aa2f846018f9b1221) (ReplayFast.packedGroup 6 0x447c8ac81e10c965394184c7590611575e18494e4aba3036ca3f80e5248151fea3f91592ba2079c70c8e1b2bae0c9c3bb91292b9a07a488f55d78252079c1ae55d3819e4862a3fc1e703de07e48949143064e51faae8c1e7003a57448ac81ef03f244a4abb9142aba30b7406d8fd3009e012c0f380d5002e386470d95d329ca1d5cae88672abab02cc7ac55d381b603940f38725060604a4195835caba3019c22f8463229e45448a680f51026220426a8487091e573e04c8eceab9b039c00e94e505d6528221ac1e7102e21ac06a801d0a7e041c21a830b0c7607240f09128a83f0b2ca0f55cb818a123c04855c98ee2562aae3c44b085d5716248848f22aa14648a655c3865a0ccc3a155c188ba10f2adfd4bb1eb156deadb90d2ab7b01d40648098863b0c9418e8742ab77527406e8077271e052aadcc207244956de2b9857d22ae06340658f5902fa05dc815959120f956d6032818cab6713f42cb55b1a9ca043aad7c6f30f7d56b6106835eab571f6c67455a980ee240aad3c00d002601ba17cc00b002201ba175c2f905d61d0aad2c06300ce53a2207c40f08512f8601d840b17c1568e1068672ab431bbc32a559f85ea48b2acec07900f61a92acdc62f085154e60fd9538aaeb009caba5599804e048422a9574ab2f102c31e8430812701c4247809291d31b0447455958b86564e3a887aaab2304aca1e558f81924862ac6c02d019e01ba988c44f0182123c038931109d1562e37987c0a96b133c23984cd297a1bdca5a48eb87160f2447554ad876e52b2ac4c4c909961a9213fc27f05121a9233dc0d902b252e211ec44700ce21f426a8487013108de11b867b04790c263168308ab0f038c98b558583be560e00c80b0836307a40cc81b08003222495b8001085d560603f827f016955fe3a9874f037d028e365872901461ea2abec25f04ca034404c557b8a7e36a2ab3c07d2521553eab3954e9aef00fc02094969aeb35d46fd8e2905ca35daab7c7011bcd4cb6ab78e55089e39aa6fbcdf7265a3812abcc2e528ed55de19381e0aaeb4adc40980f2aae70324a5ac0750161524e30b861d2925331e30b8619199e52d46634d79825a065a6bad5731af20b7c6ba557385c20b8c6fe548786ae521c1ae4df783ea07bc6fb556f88ae114c726556d819a0a1415f55678022014c04c555585ee51e2aa6c0750169329625b863d19495526032806306bd33f6035806d06bd33d6093818c974b1a4c34d84cd0e7a16546d28d9d096e14ec63f8d870b06368a555c6650cce2aaa5d1c12501b603f2051c0a3126b1b2c5d640a38c2e18640518cf5126a06446ec8df5174619cc23287871bd52e8e67a8935032237d4105955896ef0d2c5bb493599ea24d405183b70d96196c5d18dd92ace55349b089389747185c30c8ba50cbe0d3c5d14ba5869e2e9267ac93501460edc34986170c321b2caaa955d1bea552467a86670e1633f2aa4c6cb076e5554051955d1bea24d4aa4555d8c2e1864106867300d60d7aaa4c6930c2e33dc3c1957124da37aaa3cc6170c3a557267bc65f0cca33da91dc017013138ce6db8db105c635c2559c6211bc528fe440881a927324e43c187851c6524e671b87871ce524d63f380a2923b1194339491b8d0a162a48cc6170c3a245e10381be91d30ad438848cda5f648ea43bcde70c0637aa330c46508c614ca244c76b079e21a40e688cc869b246c48e806e814f245c48c806e814723a41da83b707121cc434986170c321b2c1159549126a29345338aaf12722accab687d515821f041e284890e1a0a7412782ad147e085c36e88eb10de481c427887704ea51e40e381910146029c6fa8d3b0812023c330834d2631122630c8ab30c2e2abc1c486930d36196cab7867308c61c4412782ad095a28fc53a86dd091155be0328069056608340cb9558aadb1fa455c54538fd2514aaa4d56d11d20ed4aa4956f032204f46d685bd029955c6159820d0e1955be3ea8c44aadb1ca4ab5c6cb0f4d55a61888d8aaaa300bcaa8556780b601740cb5565955e2ae432e8ab2aaab5554099805b032d558e73587031c4d55860ef833caabf17b4640555d840a06faaadcdd91ba60b8c6b955599bb2101c6eb55579cba39bc29f8da4aaab55340ca555389724982aa8c0dd2a9f01dc948554d80ca034c0679212aa971ca43d355498e621a4c3dc534b918a4b6c1b348e9aa92341434986cb11d2196c38548e98c321cc4aa48d05252634341da8c312a8a0edc5d383890d26185c36588e92696117caa6534b8e624a4c686861919fe552c64e954f1982179c9a5554f8e621a4c39e86170c321b2c2ac84652a9b19cc1598710aa971a4c34d84cc91d3186467f86d90ec61a4c34d870d1cf60a741568b5911d621bc42788d528f223a4050842b097e135c64e55498e621a4c3dc95478fa63432aa2c3c717da0f141e483cd16b2343437a91dc8c6b1d5c31a527188be49c23fec7fd0ad5550e3448691053155063638632aa7f117c3395271840249c2a9ec47d09a515562aa85570e8554ee0ff81e0aa73066c0dd52fb8ea24beaa9bc0d12431150e2798542aa6b0b4c3bb833a98070b64113837e8ca719646018652aa6718e41038632aa6304c4918552f81a212b2a96c6bf2a57033c25755299e8a40740bd90feaa4f032c5ea552588ee16dc2cc52998e824a62a91c6a3044e)))) (q (q (ReplayFast.packedGroup 6 0xecaba4247807600e48a78cc9225106a670c8e1b0656453c11e80932299014670c8e1b0352453c11e914d00a2024e227915080a3386c70c81a9229e08f48a6845f1fa6046401b80270096004c00e801f00a25354123806301761fec40282eb21a656340658ecf22a23d64049822b037606f4168924685d7005c009800d003a386470d82fd2bce0c2c9c182eb06b5091e00683472449014670d8e190352453c11e914d08be3f4c00e91532486187c31681bb1112450c028862b0c3e117c08c8037004e012c06a8017003e386470d8651083e21f443f8875102e22cc3fb88150966507c1238099247e14e408383490ad9507e20e8ece8ca3005c24380990ca1014608c8037004e012c00980bb00a221d4a44841e9113187c22f8119006e009c0258013283e014443a841f111252268698a3f80c656343284889801a2222316d2430c5a3f4c0d4914f023200dc013804b001a0b7416884b30606204c51f92b6a48706a48a7845f1fa6046401b80ff004e012c06a801d037e0b7416884b3101a204c40b92b7283e490c326937d2ba1507e0068a3f81762226912813321a5191e00b8013001a0074a44423d88be005c009800d003a18bc95d81bf05a21d64a4f874283533f4c08c8037004e012c06a80170026003400e801f065606a48a9823d229a118c317959b257606fc16e875901ea54744098ecf256e10760629150847b14fc08c8037004e012c00b801d08160cc425982dd037e187c20e887d10fe21ac11e87f6866314fc01b804b002e2034409886b256e08f621780bb096a0294aea41a986563f4c00e8465035245343238331047a06fa323c013001a02ec0378347826a434a198c61f0816046401b80270096014443a841c8657113422491530352453217ec465006e012c06a81372b4e579c05d8539274108f616884651c361d6418195e72a3e19ca0d4c465003a386470d862f037e0b44a549241294a1ddc339404f823200dc025801708c645448a694d7047a3b3a025c01d03ce013c195902b0352450c0f981f9223e4564198845f08ca118c8a79153229a012c7e995e305ba0d1c0df861f0c8d012e195902b0352450c0fc91590662117c8a7846522a614fc231914d081645440f9911f03da44a4027804b03ce035400e8e191c360bf432581e10616041c40d8889085e10ce25b9156866306a48a181f922b207cc88f81ed22520cac81581e7003a386470d843301ba0bf483e864b03c20cc40b8914a8ca33b3c24791508c8f102ca558a3f083910d609a958c886706a421982d1248110ce009800d003a005c95d81a9228607e48ac81f3223e07b489481e71c32386c0dd81bf294218ac31785330a6a56dc32382630866078416b87430ef207d4a608434886756dc0d4914303e6447c0fc91590c5e453430f81ed2252013c31d864d229e102c20e887d10d610cc29c94b721a5192600e81dd03be0b5ca794647803a48f410c864b03ba0b5c3a14435848e537404c41f58c8e077c3758674835319248ac81f5223e00740f38435037606fc36381a903de44a40ee821904c64dac00b835b00c6026221ac1e703520074324915903de44a40f081f5223e004c00680172576013c02580d51c32386c16e82d101f20baca8f8fd30ca203d48a7880d1026205444088b9086a454c09b95b70afe019c230914d22a2102c01584872b8a573a21ac32b2056013c02584348c93004c006801d002e4aec0d481e7003e386470d941f1fa657ac8a7845f199244a40f4911f2bde1d64175864929aa53ac33955efa6be06fca5094eaa83f03e4a0f55ebabd60b740d48356abd703bc0d4832b2056013c02581e701aa03d44068815117257ac8a694a522a610d629f84350ad6175c8ab54a588c6386c09b95e70a3e4d7ca5283072a3e57b63178672abd7035402580f5102622040d4832b2056013c0f38e1b0816578c20e91530c3e04dcaf3846526be19cca52951eabc714fc027804b09662034409881510d6220445c95eb0ad5507e097835a999319340f04627a8fe40aa292c13706b906a600b8013001a007400f8e191c360b5caf1911f03d207d48949159065206a4326845f087e57a49c1874324e2235c31393428353453caf1911f03d244a419481f522b20b5c185832b2056013c02581e701aa005c009800d003a386470d81a9026e1194af385392706041c3a1881b0a3e22248a6840b086618ec339941f2b5906a68a795e3223e07a4894832905ae0c2c195902b009e012c06a80170026003400e8e191c36454c29f81071032206c40e880f10fe222445c92bb0ad61d0c2af87550ea257ac8a6852b0a4a3f4c8aa80f501e606a42d88cc8abd7013c205842f005613648a855e386160cac815804b01aa007caf1877706521de489481ef22b2579c8a995e9229e14fc0838819101e21fcaf582dd05ee03d47e955eb809e079c00e81bf0c3e18bc8a6840b083957a622f8440abcf04dc23295e5ab6e15faaf1c2d703ce007470c8e1b0a020bac3a18755037d57860dd9541037d57660aa8ecf019e575e2518098aba3041ca3fc53d22ad0cae0f38e191c3651fcae89143064e0cac89481ef03d24564ae6911eaba351fcae88e191c3607b40f981f92252447c8ac83352bad51fe0f395d9228604a4a3f8354abbf00ac76795dd890e576e0678098abb3079c00e8e191c3607b40f981f92252) (ReplayFast.packedGroup 6 0x564079490383f2048c3fd489f8d821c3a444c0d105f922060668bd490ff0a34352487d8d121a6412f487b810a020c3524875859e008a435c5770ab920de01081bc902f1ba423986bf0d4920560a2802286370b2418d930b06c9201e3cc93c0900b1afc239935d100309fc3d7c0cd243d125623484948cf72fec16288008ca3194464685e3197919462f485df192d18ee3ca86f50f721cc4352462d825a0632313c067298109de36b82768adb494c3a984eb8d221eba26ac7cb1a0d1126a76882f122a1d9a219c2d3274d107620e81868863032c56d441d905a244a1a3c72d06750cc61ca83668657033c17ec07724310bae77b81631fe1099e35f820b25ba12a2123c095043e021a11ec1ab223d074608c9254836704a4191810c835b4adc45b856e83531c942994093887a5684220404f81d6528a025c66d00571b148fa4003a1a6000c003c0692b6900160cc81ce8007000c06d902b01ba41f40b99156800745448698093035a038c83e800722b2013c8a9845900563f4c013804b01aa005c00e8e191c36000c0d4815502b2019c76791552bb652ecaeb84871eb2453401a92b70fee204c43f81b301e9000e0d690d3024e024c0039159009e454c22c802b1fa6012c06a801700260034aba80f3007600d400180051026453c7ac88071102032c037845b229a572caef40939c32386c0499150835b40ac0039159009e454c22c802b1fa6012c8a8947f035906ce20f82dd0c3e18840df911e835b00dc0138e191c36455c2fb87fd012703140d9404fa1a6455c049914f009e40ac01b800722b2454422b813500563f4c013804b1c32386c2a084b7035a11848a6840b085e21ac3f694d703670304adf8ece835b004c006806f019605f47ac4093809e40ac09a8013001a117403780cb1eb205f48ab404f826a004c00680e320fa013c8a7845d00de032c7ac817722ad013e003915922a2115c09a802b1fa6012c06a8013001a00ec027914d08c206a403780bb2ae9013e01d80e320fa115c013804b009e3b3c039c15500e6031498c95ca809f038c83e8135002e033caee867b22aa0136302818e80573f4c08b804d02320484815915301c641f40158ecf02aa01cc049914d035a453c205804f22a106b622e82668127039470c8e1b08c252a42a995e4809f123ca6595ca80573f4c08c902b023e450c090915321a601140268117000e456400b8013003a563422e8461229e45348a884332bba00ac435889f0dfa13a2015c40b2b2e10c4894863b2aed001e7e980130126001c090802a800f024c00980070057454c02890d2800f024c0d6804f1fa6012c06a800d01e62034409883b110208f412384870366453422884d5083e00ac8a7861f000e117c91292710ce644a431d81d121a6049c099937c848f3f4c02781ad012648ec11ec04b01aa091a0d9c0d501e6205445c81ad0096004c251915522a2566422a85fd017615ac96e90d3024e189a049cfd3009e06b4767823d0126454c06a804b083a06ca123c0bb0365024e0d6804b01aa004c00684650a3e4534123902b02320d1c03780bb012655d2123c465035a012c06a8013001a04ac03780bb048e55d4224914f04cf1544af2424781c641f4039800d08ca004c095806f009a047c8699143147e032caf391511eb214e42a8914f081621ea11ecfd31c32386c11e81190242047c815915322860baca72423d9d9e107402780d51fa606b402581b31fa6013c767823d22a657148a8423d835a03540259575088e03cc4098807003e386470d809100e641f407580e90e8608f48a994d5229e112c8a8423d81aa012c0d9d59922a106b601b82472055022e09b95ac80a3119421a404fa1a63f4c02781a920560464028911f004e012c70c8e1b047a41f407580e905fa3b3c0b191550116569c05d9151035a454c302857f0a36571428c8743229a153c2278be1229d06b68a880bb023200dc013804b01aa115495b881301ea0b7417195492285022e7e98051009e06a481582fd1d9e046401b911f004e012c06a81350266454c8a182e301ea204c41b808b035a06cca3b80070c3e44a41339271229d099e22683308117012c04592b708aa454212ec25d0d22099a17ec119223e012c06a801700260074ac680cf243204d409989030456454c8a1821905c603d44068813102e20dca3b912903ba48f4185864d2956453a11ec1a9205604640258017002605540ac8ecf22aa563406792190132576409a81330456121c8a8914d228613ac17184b3102620dc44081ad000e00aa0d4c01301c641f40aa90d31d9e049cac6404f80ce111c22f846508c6453c8a89153229a048402781a92055013e232915308c6453422f914f081645442238067002e14fc027886b2b8e12d425c95d48353009c02580171c32386c071907d02aa3b3ca5d80991eb2121c19540519fa6009c02580170026386470d80512056038c83e81a921a6049c17e823d02aa056476791552b1a033ca5d80992bb2117c7ac848722a245348a7832b81822f8211ecfd300a240ac17e824721a6049c0d4804b01aa005c006823d2aea453405d9225229e4544a5c80c5090e573a17ece191c36048408f915322865734175c5532bcd091e00e801f007600e4123914f2252042c22f864d088108f6028902b21a6049c0d48fd3009603540098e191c3608f496e914f0176)) (q (ReplayFast.packedGroup 6 0x2b1ab4bc13d20c95a261d99688ac671e443b083c7059258ccb22563990f658e2b4ac1611d512c8e58d865f16455a4e10e9246ad230fa49d3541d8d96028ca0e568f8e9e5a363618638ad1700cc0188638ad130fa4a7956878ee215625bbc34f16ed5a160be9002ad07120c04e50ef9d7643c424790ee91c31b8c47041d5ab2e075494d5681891e3bc2b3fc6eb07e9499e3bc9266acfb084414f961cacf7567404e5679827a05b2b3bd29d2ceb1a6c3a15673843a0f0a94ec2cf253959c643a8742acdf050c09e8a9eacdb0e1c1c182cd078559a6b3490fcacd70554761566986e643d2b33c6f709a55996071814a91c311a4470566382de3e62b30c6e311c1597e02080430cb159763518260acb701b40ef56598ee249e2b2bc13f02d5595609d95feaca7066c0ef550f8ee2543ab28c3e72775593e031923aac9b11f42cc48ab9156512a24ac4db0929592e3c882c926721db490656498792085c1b456478eba106ab22c3c727e5590e30a86db11c159062818742ac7f0b5c01152438716490ab1ec77703b60cf2b1dd2dd052e0c8414c4ee58dee1332770cee5091a3b82b1cc04f02a158de11d816d1046211ab1ac8bb0b1558ce341963190da162c34088eeac5f19bcaf2400990720022a65c2cf299558b6376876f0ca91a0e3c888bf118a23bc96d868306d9234621688d111f9446688c8f4702fa407aa65c21b299558ae09e8143153958a61c7838d1469589e00d801f029158962308608ac4711cc2575621a32a123c774522b8d7e48aab0fd549244d587604686b90475586e0348063056d061e05485e3030d586686e906102e64032b0bc6b911c1585610482b69e8340640be8f40ac273cec808817d21ed584607181b2ac1f05840b190f4a4c312dc930560d9e86406c0be9114ac1743a4807817d1e71582683190e902e6403ab03d60302c258167ce8fcb02fa3c2ab01cec51cfe05f474d560182ae418aaffc21d059a0ec41c253bb87624eeaafec06500c60d725bdcb7b17720d146024b7b86962deaafdd22700ca4f72afcc3e92bef088c1c15299aa464a641c255f59a56345432f8d20abe7199c6924fd98e661672252cfd9210a055476b449d893a1294352544587d25112af8d4492b9557be235858aabdb567404c557daafa01dc13255eb81a2027aaf3c6890d2e12a2af2c20906b913ae2758384abc70e8c1cf8ad6ab6b56d486d443387ca10ca94ac01b25294efe9df8380abbf41840ad8eb6abbb019caecc06b031956d67de815920c1463e8c795b5165157567f2909502aa3ba2adbd5b717760d14603423d873a08f2ae8c5030b2a1a6c90048f78d321a7435188f6ab9f04ac08755cd8cde572e069818ca333082c160518f854a0a7c5b3503ba33240ec2a0918eab8f01ec90c55c58cca344aadfc08500ee12baadbc34f06962df2adac2a315995686046948cab374b74a5e52df8f320e1c3a1804f028e4b7aacbc29525da0a6a950d2a103c1492e92593170ac5563e16c948f070d5606a9986750c652cee1e883d3167555e6356823a96f70d3c5bd557786ba0c12ab8c0cd0581553ea919299070d553646a86428a130b4ca238503028e142429b81d500454e569ca8870aa1301dc04e55078d821c42a7dc84f10c553d6094810ea9e7088c92954f181b6043a9f8c6e3053e08449f846258dd60ab4360870d04be196c0d28624a9db11dc35f92ee8c4b1abc3a48624a53b1d04168929d0b3953ae23e92eea59f0b3496781450a064a4440354d78906008aa6ac50909021652a69d4870601532e0da81a2a9931afc23b8beb0e7a1a92a60c6e909a54fc623793f127f552e6a4794daa95750d434c9246a5fb073497e865f10d1529610e9500a947086436086a4a943117c21e52bf8d8211f495f441d8dc217b4054841d0f69527e2818beaa91f006400e814a90e711ac2d38872a91b0a8410894fb0475522e04e80792a0d0e4e163839329e9504e0f4948a820300dc08053858f32504a977c79925dd000601d800091a3178c46852678f324e12209c043082549762f4925c920700f4933445988b2240a324d2810c9111262f58448a91317aca76524d81b649328ebc46529910cfe017833e914f16ac453471d8bca1c728ced19d23ad484e345921283eb08040fa548383d255e2a3fc02d2a9d51de3609570a8eb1194a69546d8b465232a01c7df280122f62eb88bc8fbb1f74a01452b840e14aa5f0c45f17c115b61d9856ca8c7081ca50424788f2091a323c0f90c8d4d7e106935ea847118cacd4cc984023322a0fc1e928ed23f636d88fca81b1194a6a53f58d76523a9e7c3b528d94f063bb9462a717080ca3a533b8252520a98cc5ed2819239e0fe88e691931e44464463f841218fa47ac77311e94536064914ca5bb01d4ac752b783f653c2938c0c92a991d5e3ab93cea4bf1b24a84525b8336497a92ac45b24b549160189244a48f0f9ca80487585a221d2921c747267548f61569422a3eb178c9fa514f8ee64a4a441c4f324451fb63bb8658829f08240a74453840606ea20fc455018e1fb20d7c4530c42026490c84870456107c44181ae8a57118caf645178a2e14ac3a1514d80ea526437b80b0a2531bdc5ea502b806e04743fd41af83de18840cc81ae9c371ba415f4e19819a02d4ac0938a991b0894148938a97c3193421f4a3f8d1e134a06cc0d90242) (q (ReplayFast.packedGroup 6 0x5d7e3ef87e5157d5d763e487cf157d5d6e55e87cf15715d66b5b8d0b0f923432babc461006600f4066814eaeab093c4444b61876a2d82ba9c5b52b661824b98c12d24615bf6b9896fcaea30b6c1c357318fce5cc4a7f8baaab6b027404f95092bd651a400b806301fa56d2ba7c54f099d5cce0829034adfb1f6c5de56f987665baab5ec09d2a1208a41c25639802e018c07e56338ea250fa482d405075606acb7c8904a78b088c9e2508d89e6176c9714b678b6a56ca24cc5a909310b9e5b396b716ce0b9c84687cf2e9658cc35e87e725f6476c58c8c6d19c64ce40a09732ac672d9c3e787e72d7942363e783158fce2aa2173cb670f9e0b9c3a387e72dba2eaa173c6cb01461d443c98b6706960f1c3e782c906c21d8418587e70fca4bec3d396dd23b62aa4b518d090b3e0d5c5d58ce306620504436963310b2218427982e7062a33140d281c50fd60fbc5ae908d2dfa58e468147eb8dd6086415687eaadff1bac10c82ad2dfe098ab99c08d0b524e525b3c7cf16ce0d2c1e3836106165ccc1df83612e460fc48b995fd244e43b2b99c7cf0fb62d9c9cf972306960f1c1b0830b2e660d5c1de917307de5c9e3759726ae671f6c3e78b671446287c561972306960f1c16487612e6633cc27e85b524164f6c4368861062e0c5407f8105038a3364a65971101f2535ab99c7cf0fb62d9c561834b078e0d84185858102820fc40a6908d2bf6419a5b3c7e506960f1c3e782c906c21d8418594ff25f62eb4aca97392e661a2434886cb07122ca4109933910de21b442288612cfa587418a8b67053a0714ba6c3f105295d2e1c7838d146d58e637287752c711fae3f58296ae931afc38857478a5e13fc2145477856651dab5bc7e72d6d4b663cc92d8ad8f1e4cb63567d874659f2ac7c2272b1d58a61c89628a4571e5c915569d8d7e5a723a6c6b30e99235e23288d68cf71d2c33d574580ca19da5b0c6cb0f592d3e5a98b61085a2d3aba1c395072e2b5aba0d1151f96058c76256fd8ec24d14b7b886f0f0a5bf2b7bc2c92dee4d1297cc5b92e7e1e9c97c8725166d5cfe344868f2e7b1ee43998594ae770d2c18b57398fca2af2b9bc6970b295cd63f28cd0ae671f9463b57318fca2eda9cfc7e51a5d099e35f870b04ce1c421ccc6b707311d4e3a9939eae5f1ee491787bcad171b9c93746c38d865a2ab96c05f006200bc02e835d05fd5cae3348636ae53023477a53db85920f649ed436d87b20db2b93c6c1055a1c42b92c21706c92e7e5cf8b06ae470e3c1c88ac2ae0f1dd4b834b9fadba2e7ab90c6cb0ea21ea2b87c38f2e1d5c7e1c7838b149d585e2068428a85347cc94f9428aa831d54aa0541589fa525236fc6df2c2d06c63749414801300a400481b0a40b1d642968531084a4812198c14106615c7629885350af610a2a14d4290b1950763c9941cae37118429a5475841a51d2902c0fb00dd1786b8185e124095c663a892e6a8431bdca1057178bd632ea24bc08d0d72125ab8ac55d0eea4952b89c6eb052d5c4627d85730ab61574392877524aa14cab85c4fb2e155c3e0a093f2ae1b16f4ad9570b8ae65432b84c1412bdf16a4af757078876158ab82c6e924dd5c0e36f85e10f695c0634786970e195bfeade82968feb1fd4b0e56fd91aa21a2a85c21d2a1504460928110adf702a42f68f84ad5f087415b5579842e0e5c04682a106ca1fd4abc56318e661ee2a0ec6f72839504630c9410a5f35abc3d3436d85921e3c0a186832c620db27ecc47d1fb2244293fc0e502290e661cc927f25f21e82b7cc85905cd135648d84d51a1d50462819410a8ef081443e9476adef073443688610629553600e8148a803539408a53abaa9a22b23f5d5bd04c1107e3f5841e92371f5ca00436d92360db246ec1050bbe04fc46e93ab0b0d5bd63c882132c2d5afe23b96beac2f11a4b0b520d8402078a47dc6850d02483447d56f38d2e1efa341c3d90592050c34156f180ee576ab77c50324015bb643d814895e31ab43558af0add71d4c3d55459a48a0cda465d2071195498e9fd926328b159862379660add31dcc3dd56e78d32098a319c6bb0c655b9636082608847108c20b54d7a9aa535c2ca56e38d82098ab70c0cb01655b7e0fe82baac7f0b54b1f462584321892b6ec7530d960edc3d456db827a5922b6cd517254e0dcc34b91ecadaf57ac38856d58ee21d0ab69d517245e4a9ab68c6bd0f4d22c618b88671161501e108829f280d5b3e95196cd8d2e4a9ab65c3e72a2d59deb3b91ecad9300c40178306ad8f1d4ca7b56c58d124a9ab61c7710f8153c609294f0ad835b041d283a3154d50e614f94389187185436e81cd11855b0658b83a7145d5a6637386bd0f521c943dc4cb58bd632d2589d69916260a7c5ab56b9ad722e0c1d08c32ad6311dcb58555f8bd6557ab5fc5bf25455af63f28d08ad775aec2f685e5191d5aee67185e319415ae61c8838b17514b6637592d8ad6f1f3c3ed8d0ea9471baca5145058aba156c282843ead6b07f415b4805900a4e62b59d399050a4d72b58c5bf267e5abe3958594ad5b051c0a29290ad571f6c68354b380ce52cab54c77307ce1ef2b53c753267d5a8e1c596a2ad4b082c38556a3871e2922a38c13d28e159ceb398386ad430f2c1b2569f87960da2b11c6bf2c455a7623984acad3711bc0a183cb0bc6488ab4cc2a50546) (ReplayFast.packedGroup 6 0x1bac96c922b090631a404e808d1d71498e686810305421f4c68293bf2eb21cb49734103862e2c54150944716b20a7c3da81910206341415c90d507ce551a081caa503220a843da810319be04fc83383e71a1a1794838456d88d64bba081c2a102061cf434d859c82072a9418b8b1507460644150944716b20a7c10882d30f6a15b41c383e71a1a1b84931922b18d2587442094551092040c4f354558d7a5d624f3d22b154a0c5c3cc86a52d06279a931c6e50dd233fc64e87630bda498a4f3c317162a1e64352922b08fa31a464e808d28d515b615089e913ce548a150c2a106e62a9418b8b150ada31a4a84808d154a06441d18eba8adb15b47ead38f19bd0a861508d0d0ada337c55289e713d205140a392910f6a0c5c58a879903220e8c87687c906ee342c1d98fd50d7a58bc23b85bf2456205c96c959b193a51545ac562f954a06443da8317162a31a4a84808d1d79452e411890885431ed415086e72d8633048a58bed09be04140c89012a29723d4150d14b062e2c546828b5905421ed40c882b921a9452e6828fd52d125df27eac56d19be2a9418b8b15174e0ea468287b503220a9487690d5078622243378ebd246202349ac85bf18d13b4618081ff290d15b6bda8d0d062e2c543cc8aa5074615b41be837307d206445ac8ddb053e434c15c888911023aec79d808d015231a440b8c9c8adb5ed468692c32f6a34342b6877317da5ca46858317162a2a941d187b51a0a0a94768914b07662e9c1ab834522893b46bda8d0d0ada1dcc5f697291a161ed418b82b90cde58bcb449259174e0d14871456dae52342c55297b51a1a1ed418b8b150f763414152978d0b3e16a42b68c6924be0dd493c82b92f723f540b190d506563b42bdccba7245a2e8c8a2833b068a2fb2bc6c317162a5ed468687bb1a0a0a943da97b92f765e348ad57bbae52171c68557b9862e2c54bda8d0d0f7634141528aa50f6a31a4a84808d1da25e3693c82b8ae532a94bda8d0d0b021e6c2d5972918d25e343ef87bb1a095e362d58317162a1adc1d187990e621dc43b78773198233fc5f697b911821fc446a89090f421d243ef8cf91a0a4dac32d88fd10d23274bc68b58af731dc466085ab211a56bc64e5729890e1ed418b8b15154a54242e49728af6b1794bda48c384220a7c46157b5954a1ec409d97592f6a5ede23597b2af6b1ec4bac8317162a4bbcbd9d2fb18d14bbe2d4858928864792944c3b32eb12fee36d928891df13cc47747b587aa4bbc686441d8b661ad45fd43178f6a0ed46858aa5083a0c5c66f8191027e5d645d392ef0fbe341447a8bed06ae0d14871837320c50c5e3da83b5083a342c5d381912eb24b0464e92ef0fbe341437388f5254e2fb41ab8cc1058a0d14871876d020a0fa418b8b5910ca5e9e416925ca5df0f4c1e897a6a5833f6437983730f7d491e3e98d048f6b1ed4b9097588f6b08749238bed083a2e9c1ab8345154a0e7c3124765a9fa5e2a312c19121c1107620e96dd2f02342a2f0c077004510763cc82cd2bfe0ec49dd83c50d8210742f089e913ce4bbc66f86251a1a59445f6876518d211ac09d8aa5032216a42c488c5105e06140828cc10ee237c4a0547658c4a34341d8841d13d21b044f385e125de337c953978a8c4b10744f486c10762279c2f092ef19be17941668799083a27a436083b113ce17849778cdf18d22a942d495ff043a55f40dc8cf902761d9423593bb078a162446087f12646244c3da86e116b250943128d0a883b1b9c68686e519fe1d8c3748c9d0dd62d649dd83c52bfe04ec20e45e18d820ec49dd95ff059a08743cc89e913ce53b45528cdf0bc23434b4881912582028c6ed83a71a154b065ac887b102e02e464e85e32581178616687990eca5ec468580a3295a167c2f057b18f625ebe3cd97588bc34eecaff89e913ce53b466f83c5027608743cc8817251e327423385e0af5b16ac552579f87625e7a3b2c7630eca33fca8f8cc0af57167c2c4846b0b8e31a2b20c7972c810d961b297a9078e2fb2bd4c8f307922d62bd3cb592f4b23cc5f657a3ae4629ac1d38c46af431d64018802f060955de3ac805f006200bc02e9576af3f1d6416696c925dd5e7627981430b195e6ebcd858ca3e3050c2379215104e4a7c8f9858d0e4247c2977d2ef2bfd5e6e462882f0315194e3728652a47b1b0491e5799848654da977d2ef27755e5e35184a8992f175c64b5795824e1572bc9c72b0e4a1562bc8c6eb055a5d22bc7c14d293a087413153c1ae0e10ec9c993c102164ac2b30c2172cc15e361118816af17173c2ef8cc0af13173c83854138ce61c4a41fc6e92a7920e641f883928255e1e21691aaaf0b1b0443e8710a7574eac2a45783827e2ae297bd2f70a915e063ef8d048a8b1e4416481050eda1512468c76911a14ba62ef92e8aeff2444654577d8fbe342abbdc7c91a355de6375922aaa2b1bbca8a52ef86fa4bbcabe81b525355dde38486a4aeeb1afc96c4d158f9634520c3c3d3030d5dce332865d1a315dc637984ccaedf01f49cd576588ba110261dc07d029130e606982c0986f04fc8384c2d987230b461d8bad18761af4bb28c3698731f9c61c576b88fa226a61dd76b18755db627e85b50b295dae3ed8c38aed31dc4bb3c7b90d122eb2bb2c7e518715d8e269847b2bd15d8644c84c69c3703343d78e1b016d))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c001836519d2050c1b096d3199e13cc2ef8655820a50a4413818485431b741504635a5f631ca2ddd31d1a3d0d962da8364892b04f455c441d8f9234aa1b2d31f1a560d94bb6847d19521a5c3dc96cf263a1ccc3b98ccf1a3e477c2cb8bff085a137c2f4810520a509d63d8877304e910461ec9368879b11bc8469315098d0e2e0588bd527fd0d963e48d2c86631dcc5ff8771199e1d6c93a8d1f0f7e4db436786f316c632a41e781cd0ece23643f98867266a2ecc9dd9327164909d63de8d2c83075e0c67440038f6a0d9468580031a0a1af41e691db19bd000eaa3818316b2104468282a30dae000c618821706ca342c1e68cdf0f220cc45d388eb10de4b6c42782752d624c746348cff0d5618540e6838b0d0d0cc62088d050662060c5ac86d706ca342c55283cd19be000c61887912d4e5b746348af1162a55e4046871f059252341c5cbed0ee61952198c3651a162a940018c31072e0e541c54183800630c4552813d0dea0f3466f8331105a23cc9538bed198204140c281830bd20284a9e8c9c88230f3466f83651a160f5e35e91da86cb0d945f697af0ee61f7c9498d0486cb1ebc58a800318622a9409e839b0662224c9ed886f25b62354485884916b210442cf85bb18d21ad420e87a1174e1d2467c86c70c6a06e4a67865b083221a467f86691a0a0d9424a876f07ad16ee0018c31154a04f44248b5908220f342dd8cde90932a940018c3107364f6c96d890b10da218416487af162a1ed41e68cdf04325ec468686f5254e330493981c5109211dc366863a90932a940018c31073631a435a85b3083a1e845d3874919f21b1c0dc87eb2f011ebe0018c31154a0e6c19888230f5e31a404685b32cf11ebe1e68fd48ecf1da45fd47658eb21e5c34d84832ce11d8e3cb96750b391b863ac87970a061dc4b3b4411800630c410b87b5079a337c464886f25b6213c48a84111a1a1ab464e80a90dc609ec0e6884888230f3466f86e1263210443b346ada3f21ccc488458d8ed65bda1e6c00318622a940a0838f0b1a34341e686ad19821d8c67f87750eca2e9ca25886d25b6218448a87af2e06327421d86ef0cb2071499a8bed25962d64370871c8f5f1c6c0018c31154a0cc43f897090f5e31a23b2c58d1a1a491c3ac87651a161af43d3800318622a940a0858d1a1a1d9468583310fe21794bd54763800630c4552838f0b1a343436c87630e391ab655284f30eca342c19887f1000630c4b8497b28b1b163434486ad254e3302356c58d0eca342c3648c69000630c419887f109e61ab28f4c5e30b1136ae10b93fb266247a22c6c7651a165edc3b28d0b06621fc40018c310b1a36ac64e458da61a330427983310fe2000c61881432f1616326d5c1430bc65eac4f3c7510f4d212698e8cfe908f1d44b6847ff89e6592a3d7c76525f6342a3b2c00318625ebc19887f10fbe34143b297ad02860e4433c92108d5b5c2455246258c32185c33944118bd632748fd8cc086cb1f146864331866218946854331866234141b29546871710445d3436590e2000c6188365174e23ac5ac97a510e2000c6188365174e0e2cb22813d15491046b6e8b1486cb1044438800318625b7458a8213071a0d92208c003186210441c78aa48823000c618841105922fb435697a91a191ab61ea8411800630c41648bed082234341988d0510e223cc5ac821706d25df41988d05000630c41648bed11e62d6436b82170ee60b1c5d3871f0f225b7458a86ad0ffe195463487530b7e2a940a08cde8cab11a41eb4411a48e0cc60018c31154a189468584110d8221c4b6e8ba7058e476c66f9545066118965528003186221c41c886252db62d62312c00318620e443cd975911e64f6c5f6441190e22c540018c3126722fb41c68847042610445ac86eb11e63434bac83cd0d7a0e4c9e48ba70eb22a940a08cdf267e31a4b0e829d0e211046438800318624ce45f6838d10a2211c10988eb07920a7cb248ba70eb21044bac8aa5028259f466f933f18d110463b993fb07af244464e43178cb2195420894a085430f5c9a281cd266209d211cc2070379040e16c8227070d000e0818bed0c4a0d145d393f102060a8493189e72bf236ac312834317da0d145d3875906024adc0d293d9070a1a8c34e86990d220c5c58a8b59053e0844a6d87b50f32000c3d78203037a483c68586b70472210442493fb09a63272001c00328124df2312c9e705420c5c58a92632bf22d6414f819102064a245d386252bfa585486993f185420c5c9f88b148c4b0c5c58a82a1020606444f39289174e18949f8c3a528ae342a312c9e70c494a2616e839d06ae43826d5c317162a279c0c8810317da0b345d38357073a0d1487049e782062fb46d58ba7068a0d5c931819105421ed418b8b150f322a941e18dd921c6418c1f48371027e2d6466f829f21a20ae437386bd0f5e279a6d5d2630322040c5f682a10f6a0c5c58a8799059a0ecca228aa51a162d643c586b7053e4a248338dab20c236b41b882b90dce515440b922b193a4fc466f5455954a0a8418b8b1518d257ac0468ea8a5130c5c58a829f04220a843da813f19be1f7c7ec8d05193a1b9c9fd92a710a25e9c6605263a4c651549448ba6a8ab5d646868317162a040c5f687d31a0a0b741ab834524c6064415087b50d7a2a9483190e31bb204fc1fa837119be) (ReplayFast.packedGroup 6 0x1ed606996148f5f210c425471b9a2e1fa467d46e19a1e1fa469746cface60e02355c02103b210fa343c689147d174e3ed8a188b7713ec3a892008ad328643ed8a1e89eb1f3c270c7c91429136614f82a512c112560a6814909fa0064a6b446d8e4a1cac2a4441fa3a23e6425c91cc88231dc42818548881f11742664183806256e20a2c183082211b40a2840f263e33442e985e71a0e482c655440f828a12546694145881e34bc20f8a111426140c0a282d30ea213d20a2c751083e284450985030f2e136468485d7195a47bc0a28147252213843a144d98a061e5c2dc925725461a6c9e9441f8e4a107c13c87e71a11103e20784d908fa226c2ec8d0689b317642f68c9a881f140c3cb85b524165db42b9869b081e1d64166951f2dde13622a4c03f0086158a27ad6ef2d5a1d8a270c2d9233e1372236c18308221f2423644dd8e6a492a236c79709fa1254669846d0eb20b34a8f94030b6a482c2b995d109b314c429683650d0d11b624a8cd32806103e27e85b52eda15cc23685310a5e1d5420744958baa17a4684920b195911b62b99752881f15cc92b949f0a06103c035845b24625e4c29844118822060c62087c9187d10460c18c41082230742f3976b181d10462088751083f16e49ce92a2882330bc0c1944c86635b3444d418383060cc461785d50bae30749868c0e866310440c1c18308fa0cc42ea889b0de64a9c13c87d919a10cc623e889b24160da468341838662107c1b485d70bd212543b8818308d9125666892f9197d060e1f493a5028e05141bd837307ce23e43b88183092a1d643a88abb16ca2ed40548345073e0d5c7b244958086140c3cb87432822186c9488061087d11c623887b888db2cdc8f6441f95060f1420f83691955107e4de89bf25f2326c0c885d5190e1dc4b5f8c4d0b5e107c3ac83b3259e1b8220fc5d5190e140c5c9839f0b7a59a42cb4331883e545c19885d70bd211b465f44718d2e5db2236d6f32ed90cc619895af0baa321a198c3312b5e326a198d5af25f232ac3de87db0661107e20f95171839107e2f495af181d10763f3827888234be461f83698fb609e21b2c0db28110d662e785d919e109e60e38c7325f60d920e3c27906d2104459281c7187a05b42f7835907d22d8c15c829f0322437213cc411164a121c0e38c3d04f233a40b685ef141a2824aa783692a122ae404681911d8910460e38c3d2c660d921b4c16d0bb217542eb86ab1a59072e1cb808d272a18d2080c10103950d66a29816c8397107469641c782da0404a294185a4e653ec13d41838ee2140ca8795870ac5040624a816d02022d8c37a92a7199e17544798bff020a0f640c2882723e64fcc1c78ab8820309a410b83db020221bc42781c7254e4c3498e86cf1952347c054818304f607345ff41c7820221c4416886d10c205b466785d5038e244465484952429071e3b9876f17fe347c0e68410820316ec1ed821704d205b450386dd0e362ffc3b989111952175c05487af038e072c0c18ccf06b21da421688ad1132131426384dd09c211c423681011055060e0b6827919d21dcc4888ca90bae4a9c0c1869718e647b426c93a51f290d6613c8ce90e362ffc3b989111952085c1ed87af038e072c3da885127f602a40b686dd0c2a1e445058a07199e1da4216841f112a0da4639846906b21a9c35a91db1a550da61ed821704f233a496992fb027634aca138368883f175c26284c709ba1384238846d020215242a384f50ad2107a3dac773122232a4054816d0bae1b74503882d0fa222f46398183199e10b426284c709ba1384238846d020206220c1c16d04f2060c67447af84f233a43b98911195202a40b686dd04f6213442888d30fa21d9c45e8ccf18e6060eb6785bf03051c6e36e83db042e09e4674816d039a232409d8fd9195202a413d884d10a221843e88411117a333ca828c728c6b0e5c9e3427982da514c0b6871b15721ebc31a8b6311e62ffc13c8c3d02820b24b8788a710e234ac3f887b484f309e431ac16d0306209461e9633164a18d455c884988d604fc97747b582da2ae42d287b4904b05b455c85a502820e3cb2488710cf21fc469587b58b1211ac31a47af8f5e0f4c5b147af91e60f445ff471b8b9a172c355cca9261a333a1b2c16d03071f84695416d84ea107400187511572060c1b28ce904ea1794aca85c5175a0e2463986cb08d616a45928589011a2314412816c8d0f49542ad467f88d64eda13acd2d0d0e30f413a8279a4ee2d8a13ac6ab1a5a1a1c61e827504f22ffa13ac3e704e909e6667830b020a1c6c5d98357068a1eba139c2790cfe09ca3d7c00306ca33a466785df207a519c874471b999e04141e9800306ca33a42ef84f30eb2060c55c800306ca33a40c28827253e57bc2c38c730b561714695418380060d940c146ab9a5a1dc4bbf86ab0d0e30f469680032cb22d8c054836519d2178c23783d30ee21fbc07f97832f351aae0018687187a34b4b2c8b6307a61dc41b28ce909e21c6c39085730fde03fc3d78ca90bc61aaa3d7d68708561bcca8694351a3e2ffc0e686dd28c2190a355c4f1000634b41b28ce90ae65a1c21587710fde03fc3438c3d2cb22d8c1e980a928362274417978303151a1e696800306ca33a41e5868717fe1dcc13a83eb16c624443558ca88e3f0f2c355c5e323e11a1e69682c90616)) (q (ReplayFast.packedGroup 6 0x1a7439f9551070a5e8a21bc6170c32083433043bbaa3a10a211ac2350776073c0528a07195a03441fcc24f2eaa5854a2383be8777073c6548a070d261cfc30b868b0c3a1ca472083a1074e2944183938b0e1908d60e780a5140e08d41dd80a5041a073c50386930c2e1a2c30c955d0ce60ec403382fd288e585438843bb839e281c349868b07764bac38843bb814a073c50382358d261cfc30b868b0c3a1ca4aae830727161c420e7c0a50c3210dc1dd8351039e0bdc11a852b144108d630e8617014a10dc1dd8351039e06f450382f3247a32a472083f90469288639e86170c321ca45108672846b0fcc72441cf814a10dc1dd835119521a6c30b868b0c32073c5ac9161046a19cc23184ad185e2cbc6238c7d071a30c66a18e39091e38ea617c69b0d1612b45778d431c7238ec2478c0f8fb631ea577c391074a2bba11acd551c0a390411a8b2f07222bba5acc1cf086e0eec39f8729060e10dc1df466188c619ca0e7c0a5086e0eec1a8873d0d3a185c34586190e52099417a8661039d2b3e39e87290a6520ee3ed8c44839f281c34e868b04c20ab421b83bb014a30bc11582dd19520c2c7028e151bee507c0cc88311076073c567832307a63922567c7310e7e0fcc1a043bb814a32a434e868b28f2557499783bb181e2b3c7204b2196da25563ed8b6a92134cdc4aa4437814a281c21b94470866567c4849227014a32a439e86170c321ca46fa820d0cc319843394a2188ca14ca484c6930d160ac43884437814a32a450386170c3210dc115890900ce568c349868b1bea1ed438749098456585448483c305e6489c50ecd3b1bae08c46e94909a44e34ec6ed82331bad10de21b8ac3117b1f6c5604437814a1a74345843707120e9c1cf8b2f177a099413182f7119235cc0b08d3a886f029434e86170d16187445e88c9086e51e410281bd05e6098a464c1332b9510de34e868b04c210da45ec0a5195237d46ed84370762557221bcb2f0fb62cb2052ccff014a5562116c20103bd029667f88c9187a0294116433f9ba6376416f8dda845b1ca439f8301174635d45288bbd074e376a052cc3d19fe232450387310e7e02941278c2f067208b41d883731746556c9a68a50845b281c05288c9186102961df8c3d19fe23246bb8ca9140e1cc439f8729014a0f0c182822d06e60ce40fe9280845b1a7439f838701b61a4c345822d01a25a9415b422da25e4dfca39820b1be90296a239755187a038c09d8a0716b244dc15882af071233fc4648d770e7e185c39483c32f420c1494880ef29e20cfc0a385390aea111c21b9371117a08b468e8a1d14422cbc6598dd31bb2356c6f581a7014a048c43b87fc845b1cf430b8909045a2c8458686af0e92595c8a587a09213167c2d985ab240a319a116c6b70c2e18644848d13194633946e98d3b02d611bc11696431041242635b87490f422424411816a981f185c5978bbd188e0e346078dfc99ff33fc61e8d05824e572a67dc29707e5333e70b8dfb0462350265fcdff1c560b8c6bd48c9940e1a4c34588c92926246438648c9806235dc6548a070e621cfc30b861d0e5233ec1818cff187a080c09280db037a333c94882ad056a4a0419c8cbf07e64e14316807d086e23246824d0b88de47a2464cdf51bb60e9c4644d0596da4cf46594cff99d2281a67dca07164a33a6349868b0e21337e6fc86211c3d333e30b861d0062080c98081bc9983186430d8551088132fe61e873f0e52524c59294f1060530c6398873f055a0acc127928118620ce2656c6930d161c32502ca050cbe2862654c65b193b281c639c6930d161c2a634c5c1085130f6398873f0c32187419d88e7292d2ace5598dd298631a743458261055a0fca617c69d0d16098415682b32501303e68e81ab165d281e5038bfb8bde1a2c5d687dc940f281c5fd8bff8fca000a5fdc7e9140d2fb63ef8c7c976b08049404bb38c2e186403380650ce12e4e30c8b92974f38dc2038e2697272d8c333865d1a4d2d8e30b86192b8a346a5acc7310e7e0a141418338966f1fa43ee4b258c2e18741258af1840606f2552c6930d3a0fcca708296941337d4ab78dd6940f2a945db8a0718821a2ca128a08954b0b74552947915e12c56302819095e3185c68b86191a4619b413c865f141238140518ab983562ca2503ca07154b242c521c6171a2e1864691868b0e5209e432f893914121e9c4338df50c0a3422503ca0b140d28fe39e8729141b11842984a0b8412185c68b86191a4619b413c865f1412028c16080d31be9281e1b086171a2e18646918a070cda09e432f86171a2e282ca3c8bb71c0a06ac59480a30779282e71386930d3a0bcc7028a0901462ca48c782312c763552504c2790fb634ba503ca070c2e345c30c8d2304f2197c3368e40940f0e341c88b29014634ba4dec93904f1246e0719566922b1544266490b8c2e186433648d988ca19c221bc6930d3601ac087843709a1232630c86930d36185c5218ac10ce6019c22f846517aa134454480a91abe1e1c6b448bd958210cc1d987db15851fb6377843b0fd922663e7800291271fa458c48699432287c3ec89ec90cf1f9c3f4827890574444301910a904b13ec2b98751275d1f763ee939f1a611f763ef87db02d913563ee891b104a13523eec7dd000520963f18d2e8fbb1f7469847d1aeb21f54b5b87e11a61) (q (ReplayFast.packedGroup 6 0x294349869d0e7e185c30c861d0e52215c1829217037a0a5c032806925ba06349a6485785f60d9442b92dd143a231e065862c90af1a4c34e86190c3a0a5c0f0806500d206343eecdad0cc3362c0b78d5a89cb070456181c9177a1a74349823b26ee0aac1fc80a50e7e1a2c3948c47077e139418282612aa20fc409e8dbc89cb1a743498619242e5d321e0c6930d161c3426a41c98c32029430e869d0d2608ec0e4829703c201a4032818d068a0fe46ec41c9878213940e4865b195a1b82272c13b0d361cf430c8ab7027e167467341c985ba0704155863f047619841e1828f07f21f740e48191068a37620e4c2dd07f20d142f7822b0d3a1a2c70b8e371c1224640e482612b7a526424384b51c62031c2728857054d1f760e086f9166d19861e0813b05ba0704155869d0e7e0e1c1de43c185ba1a74349823b26ee0fe405286190c3a0f045d18661052e07840349231068a36da330c7051b7a0a3c3304705805e187430d807d01ba008a1e0c2dd0476070415586170c3a1c141e08069037e1f72382c2dd07f20294349869d0c320a6414b92170e090f0634e869304764ddc0e082ab07f2029446588c70781232e30c810d119600c490b929100fa1982465ccbf1c660dcc61d43c1a9320b74349869d0c2e186430e800d002e02cc03281e1037e484c14a8e3306e60f02463c2dd0476070415580a50d261a7430c80ad0fba485c14a83bd031a0dcc6d647dd85ba070415583f9197e1c1671986d186e60ef21f7c6930d3a0a5438d8e48847718fc59081c184760fbc15581c10766028c31f86930d36185c30c866d0dc20d2c7248b6b1a3631145968d2704f21acc99c876b0da20a944378e2711aa231c142841b0e0a35bc21584b909a232c211dc3ef055607041d980a307120d2c6228b2d1582084c99c886f108a31cc67486171a361acc34d868b053a2d6411d961d08c602242568c7a87df0aac0e083f90d261a2c71587dd0e160ecc052871b07de0fe4349869b0d3a232c6af829716b238c422f84d11c5e12e460a82e71961232e1428ce88fbb242c1fc8e371726290a0e0c1c101461a2c39487a7165a1f9c2e18b188383185c05183f90c3a07043ee8dfb0c7e28dc5668e2b0556232c577896919592bbe30b861d014607041fc80a50d261a7438d8aef199e4b7414b4aef87f225a61428d5f07f202941f883731b6e05bc6ec8d051b25232e30b80a307f218740e08dfb11960a9470b896907f22e4c71b4acd96be06ac5664a37adfa2eea4b4cbb323311f761a287dc8e37186430e820103c10aae15583f91c520d1405283f90e3638a43eec34b17751c6e39f8e290c321ca41808303242e1c6a155c2ab0fba028caf18a51073a28da3eec7dd177a0e7c56147dd874e0e8452846619b66361c1888db68557029430c872907f21cfc18092170c7e1a4c34e86170c3a0aac02b803d12d206f414b80a3055a2cdc50942ab87f21cfc39483030c7e1a7415583850fba1e6c1c88aef0cc22d1c91e87df18811f7639f869d0c7e0aac1c280a50c321ca41fc8301242e1a4c3ee8b47188e028c11a974c85570aac3eed74b01465c8a155c73f014a1a7415587dd168d0aae1fc873f2f421ca418180dd252201f405286190602485c349869d052e08d415583650c5a2fb66ec8a0baad2375238dc3650e3518fe30c80a50c3a09a40f28a0b07de38341fc8e2b069618fa505c6190c3a029413481e514160fd47064a0b941609a41fc80a507ea38ac1888ddf1a0a365a505c269014a282c5f683f51bbe3874a93826d1ac12fb605282690d3a1cfc1fa83869417186430e80a504d2079470386190c3a029413481e507f2101c704471b9b2a0c44705463f9a4e301c0e68b6a87f30fe405286930c2e186c31f8a0b09aa49bc38d806b08512d8e3458bac941718fc46680a5298918f631e8de48dc32e4c370463d9baa18f46fa48938c321874a9d471b8d261a2caf2870c8c7f0fe4345863f0d261c3410480a50a4a0fe4345863f0d261c3410480a50e7a1ca41ae812f0a6518fe30b861d0c7e081461781bc8c7f2d8c31f8a0a8dc3185c68b86191a46197c13c463f96c608241fc869b0c2e1a2c30c872917f61f7c3f4871b0dc2340c05187a90cba0b04449863f2a5e3554554808d18d92d8e052873d0d161ca45b1835709aa1ea417a853296c70fe45b1861717da345c55984d50d161ca458a87a696c7185c7138cdf16c6345a617c0a309a92ace5598df497db1c0c37f8e6a8fbb0fd41bf44d58fba17bc26a4bb797da31da55cd3a90b8248ea465cd1715722eda1fcc6190c2e083405294c30ce50e4e3a688cb07250be617c9218814b02941fc8315862a2b02510c46516b1281e3f38ac0814b029450394ff140e33a450386930d1628843858b5984161892510c191014a028c50386930d161c2c232887716324becaf58c6d011a34ea1fcc0a529fe281a11ac6170c3a2bc20e7cd4909223932052cc9d046a073c0528a070e7e185c30c861d0e520834aae8673086e019c2328ce9271628841fc83069443288caa891610e7e1a741c28c470e7a1ca42968ac32f4636e43e881410b6a33ca11ac1cf014a32a450382350d3a1cfc30b861914420834339843722c2016423295510cc20e146dc87d10fb6311439e87290a5a2b042da814119e12886349868b144208243864a21a2c239041d389410cc3) (ReplayFast.packedGroup 6 0x5b22f8c5f10a7614f46ce45f19cb215046d04583824e50f20b6c6930c2e1a2c30c8c83190a322c35787490f42241c99186230cb6197432f870b02d900060f780a1011e1cc4349869b0e7a18646f884d31bce495406084bb1bca000428c8deb10ee156429d860f190108d630b861b00ee128c9f295d68003186492a8de51ae6379c6f8869b0e7a16546f6816302ca17cc69d8ddb2eaa08d42728d8b0a82589430c9255247237946b9873d0e5214c42b9800089cb00fc27242358e621cf411a89bb0ac6139607183f888b3009c30b861d10221fec07a81e703e20b740df8dd28003186464286171906035c08c861b0852121c64480010cbe204c40d8df501ea041c21b83491bb100066f386170c32222c00084e903ce19cc50443bb8e7a185c30d872908c60eea1a1cdf51bd6379c349868b10ee23c20f7c08f03de0d0a1e0ce791b461e0c29f8cc6868703742938521006a0284349869b0e7a185c30c861b1cde39d42ca8e6709a617f422a80c124aa397425c8343085251fc2318d511cf60094248816709ce38fc451959f08b238d21a1c0dd0d1656fc0a541ef811e07bc34d852701421a4c30c84d324aa073c290873d0e62186492a855901ba00cc30b868b0c3639b472d853b190632144da92912b7e10a42318e790cbe32220f7c69b0e7a167c2ca871b03dd08d664085df191d07be34d873d0b3e1654047852101421a4c345861909a612bc92a81cf03de08d42f885f31cc508d662585a9191d07be2cf8606839f12ec25f8e56811f1cc4349869b0e7a1a2c0478d7d09ca07bc7288343046a35941e08dc101ba394c2ca8573175a393425484d30f7212eca3f80a5039e177462485ab14d90f06729823502ee359211ace53078207bc345869b095200f40478d7d0e0a3704728815d04690f060f78e51007a023c6be87051b82160c345869b09521cf42cd95bd039e29ba1a1c6e103df023c6be8de3025a0f0448a80db021a06cc1978e2d1c1e0d0c0f74915922a370472981731b3524562728de30c0a394c0478d7d0d261a6c2f08d6509a624540be8d9a922b04b4398873d0c32186ca78890b8ab210fc033818c91e31c2c3c186fd02d9239e398873d007e010c2af48cb807a503a450c2610785224e6168c1f085a3042419c0db25211fdea3688330fed215e0969258906716942d48c6a8fef51b455385a114ed16b654e85ad14dd16c62d785b118c91f06345954a8e374d44aa846e18e7a1ca429645e1807a1c12276cafd011a3152272c1911bc5111e065818e87f3187430d802d0bc10a660fe8283250108d6ade8d4883df101c70f408f9bc6023c71686190c3a07bc70f808f080e38b20f7c3431c1e239c1e04183850a2f52047cde3078204cc11a81ef0e621a4c0479227019e35240aa81611b8238e41b987b91549023e09982351c3e060c41981ef1c1e0a64401808f24363522155c0cf244d023e155808f00e235941f7c0cb244d0aae30b861d045608c4a488e008533393430b861d018e03040628e1f1aca352404b938b07f238e4700822b2905060e0c181ef91260c9c1908d9b07de390a0c1c0271c1e00e40f782991b3604640c182ab0fee39340638e1f1bc608249ee42ab888e185c30c82aa87df05fc72942998532387c09481ef2bc90a66349869d053a0a6414b83ef0196378a1f7c12903de1a74349829d05320a5c08680170166044c1f78e0f03d600e401384e51c9e04843fb84551c991396349869b12290fbe0638e4c85330a64721812903de1a4c08992a707e90aaead1932c85330f1415541ef8e621a4c1f783230532390a0c1c04703d207ac0f78e011c3e3954592818287df0c2c40c8d9b0232035c0838e530a72186430d853d0a82393cbb28e4a846b23246f1418381de22846f1813325ca034c0998e4d0e7e185c30c8729060e568c336871b046a060c23286f9055a392c727860309da12d425c8e611ac90d0e069834306221b821a1c3ef01a60714272818d1c020d0c39f8729025a049c6be8305292e0b8c5bc43038e7e1ca4592830329250fbe1f78b5908ca1e1c727471b888e2d6499646e199ea366a31fc24f0571139659284031c710fe603a953687df1e1472a409780ea025a1e0ce4305571cc434982999ca61f043d980a4852b1f3c3ea8cf884771f2468a8d188383197c32e8278814b02941e881c0839323c41df40a5814a07240e083c50d261a74052829504760a6459e829b0c2e2fe41fc873f0e52028c5708235078237ec0d58b7d1bb20c1452e92dd025a0aac6a043c187fa0702155c08d24b217145e9429583820f141fc80a50d261a743458299167a0a5438d870d0dc22e9a14cc3d303830a6405281c116c62fc43f38c06853302940e08299181107260e48c08853302940e081c98fb6301a0e0c1c109aa1a4c345870b038218fc59081c916b201ac052823b05562c941fc873f0e520a64adb83052b960d94505429983922d6422f81c107f21a6c7158e311c5e0a146af9209097232c43ed8cb28477186430e81fd03c10726052823b07820fbc1f882ab039228dc1d880a504760f041f7837305321a6c39e859d0fb60fe4052873f0c2e18743948ac1165a33c442b813f060a08e46e843c18382196c1e04299838207245de869d0d2608ec15580a50c32187427288cb06e60a5414c8ddf03c2032c034818c91970ec45978ac307f2)))) (q (q (ReplayFast.packedGroup 6 0x1a4c05084d10c2e023c04884630c3219cc05086930d3a082c1008e211c220a5c1368a3881230284349869b122a134472f86930c2e1a2c30c809080e30004050808f0d261a6c30b868b0c3210ac06c8de700e213447358091950205b453f4071885601c405e86170c36118c21480a10d261a6c2688d4d0946188c493958d041608040f38e2304da384a038c42b0142048c0d3809100e2079a048c0a10856069c09186170c36118c21484870156202c401809103cd099e311818e83cf185c30d846308521a4c34d869d09a2353425189270c4628e4330958c834f118c5ac412388c609a45da8e1304da2d6471140d980021a6c21586930142134406c8123011e37b428c86170c36069c23184290b8221dc53e41a78c322a0430b8a7f1bea197c542412381b21a6c215869301421344000808f0246033c0d3862303ce099c53c8573031d099e34d873d0b2a29ec2ef8e7483cf39d421587310e7a39b42ac853b14f1069e06787310d26128c04f80a3150e1ee405287c31509048e047800101b21a6c21586930142134409181a70a321cc439e85590b0613920d3c6191502185c53f86930d361a2c30d84af0852118c0b68e7882471a6c215869301421344047892700661a2c9bf8267024612bc1174123811e10ac34d869301421344493803326fe099c09180d5018200d428c81a71b8e05dc73741a7811e1464515861714fe10ac398873d0c3a156453c853b1b0a56640f381a7037a380a133c42b0e621cf429080db09d1048e34d869309a2028c54387310d261f2440d40d98856112c000808f01b2048c1fc422f8e7a185c30d8729141a10a2091c59f0d3610ac34980a109a2023c30b868b0c32186c53f8a81024612bc2148a6d08c612446aa816d8cba1c2c5414123811e167c34d842b0d260284268844b018200d439e80cf04ce166c53d822f0246167c2d1816c8247188c49384252b1a079c24389250c322a0430b8a7f09ce228c3fd81231ae2047c6db8a85086e197c6e841238a42048c6e3422f94da027c2d380a3150d048e0678033090e1094273958d1146079c41a87fb2056048c6c38db717465554472923305ba0bd46d88db51b6636e4117941e84cf033c34d842b0d260284268832b293a028c1338a8689d3157c272c5f114f1099e047859f0c46249c349869b04ce2a143eb8a8287f31a6c34980a109a2030401a86170c32186c6d685fd09ca362c53f8a81124e55441fc8d7301aa046437084610852121c0e895751026079c331888b1bea13a437c86708dc3167c3b145fd8b3e030434d86170d16186c2578d3b085201c4248809108c220246f588a90bfa139a06cc60101b11986100829681b31a6c21586930142134406c859f0e7a1a6c09d859b0cc22a1c5b18a7c8cc3169c53d40d98b3e1cf434d813b0b3610ac34980a109a2112c34e873f01b20e241c28a5f028629ea1e0c0cf0c59036606084e702ee228c45a88110d361a4c05084d1078238fc2cf869b0d1603642578a6c81b3167c06c80cf0c46063206cc0a10cc237ac06c8d73174653c417a85391bb2048c2b543c18b3e1a6c30b868b0c36118421484af11e237c21ddc7110cd905b634587290f4e2a1a000c00102da36b40bb8df082db000404783bb0782149c04780a10782245437089690d361a4c2688919011e146450481551a9e35340b68d509413023c28c8d811b0a360c0b6c4b902d925a648a85190e621cf42ac49199a9605546bf49158d261a6c30c87048dc3023c1e08dc50142370c25c86e082db14ec2fb816c8dc3370c34d808f0d2613446e285191b8e1cc439e86e10ab2373429d816c8dc317dc6e643c1814200cc30c891524aa1b8402c846308c228fc9bf80db0d161a6c25786930e521e9c3858919078205740b78d3687831cf4398855f1cb60f0473649198e7a1a6c2cd8dc31b8a372425c85f28dc31a6c30b868b0c361b82311c0330e7a185c30d806b00d2015403181350c4610a248ac69b0d26028426b869b0c2e1a2c30d845b0dc10eee050808f0d261a6c30c83bb0e0b134c92a43bb80020eea311d2050e7a1ca42128531025a569c07e45f38be631442d58c488be716a42d98c948777023c31183bb0e0a148429381770e7a1cc42ac869b0d2602842688dc71b8637146e4853b0be6181c6404705811e0eec34d86930142134406787050ec604d40c647638e521cf429847058e7e1ca4398873d0ec6023c06786930a32128c2ac809f01461ee438d80a487771cfc39487310e7a1d8c0678dcd1cba399c3828e3f122a361401381591cea146425183bb1cde027c73d81210146095412785c91c0638942f781f10e02554a48acdcd1cce1cc439e85210a4e1564737816f29e22e92382c15702be36142938e748c47186411ac4b524aa073a0f7c6930c2e1a2c30c866d16b21c42000c0a1011e1a4c34d861903de00042699255039e1cc431184e50e7a186404786930d36028426992550ac608d419580a30e0a17c4478c1352435206e3dc80a48e371f242ee47058d261a6c05084d30e7a165463f8c8b0b5639d40be8da28c47023c34d86170d16186c3118a3f0dc312bc21446238142023c349869b0c32134c92a8623039f073c73384b91cb9188e04785190c32495439e87310ab2160c2f8816d0e621a4c3dc80a50f9a32220b6c59f19022d8c0b645f18be2555a0b6cc8b074e) (ReplayFast.packedGroup 6 0x1a5c14d425991e60aec1fc82590bce1f3c4e8442f8bd617b44da43f9808600fc3bc85630a0617942f689b68577010c01e84ce8517010c01f85e30bd2278c4ec877924d109664e087cf139102d601c8035299a40a479280b508960964753843705761afc362924508b6408c82e83f9051640ba1fcc0cd2dbd0aee05a94cd05761aec2179057007240a421b80b505761aec922902304b23a9c2478947133e08c4310902f0e12417215dd057057641741fc84588577115c21b82591d4e112c05a80351e4a00e481482010c5218ac8289023091e251c118902f019a0aea22cc43704b23a9c4a789a3011a24c222bc43704b23a9c01c9029299a491422d902320ba0fe44f989a30c42115cb0b9050886f096475380b5007240a4a6686cd0d821b1c22d905d086e115c1fc89a2886f02d436386cd299a585c8289057299a00e481480b50d821b1c22d905d0d9a096475383f9091e268a12cc0b5007240a4a6684590d9a096436086c72046116c82e83f9086e27ca22dc20108be19343384459806a4b74792445788b6415c2479050889700d4792803920520a3c827828307fe40ba21bc621085f4144205c45b2c2d0a2e11883f9129d02d601a8f25016a032c80e40b5806a3c9401c9029299a369c6d2828b016a132c90f40b5816a006c00c807f0102193cb2d843e851700d47928039205253346d38da505163234ac480b287f31bf482b436387aa0f2c5a3434392224c74221433f8a22148c3a142998ee6244211ac24324f908be53287e314c506be39587250b6a5cdc3dc41838f9229aa0a7c7e714cd023e9498a6480eb01d48e284b9238501d625f84bb238101160478045029e02ec00086170c3a36a46cf80c1018e355c6c8807505324e2c6c781af1b19023e04780f788ca07ba047c045029e1cc4349869b0e7a186430d8d9f0182355c2ae95e9099a5262022c08f008a011e0238000808b023c02280bb0002106439e87290a66013609a804c81e335d404bc7c90f9e2ee2047c045025a02ec0c64045829e02ec00084190e621a6c39e869d0e7e185c345861d030601146d68de70182031c6ad8dd7007a01d414c81952b7a4b749c580971baa03b4254822b1ba6376c1c280f70a3a37ac0478209249206bc6fa80f108be377c1a08de50abe0d8c189853f177d023e6ed8c3d067e2fb45b7839b148901160228de6808f1064394822e808b053c02280470176185c30e808e8307053c02280470176185c30e82351bce023e06080c71ab6375c0ca85e12716060c04742359b5a053c05d80010e621cf434e873f0c2e18746f380c1018e356c6eb80750532065496e938b012e375407680a31ba6376c1c281af1bea03c46ef834106260d8c5e440f79ba60a646ea8199008e02ec39f872905ba0c0407b941f1062536418595e4832b00b430e861b1195053e0ca8235018602f406280bb0e621a4c34d8d671c4600f414c8e670f7202943d98e45050a02c473083f50016103c0a79496846b065405e80c50002106439e87291b3e359c7338173068637120cacd4d018234cc0ca8d4b046a186430d83f908ba15cc22043f9800210646a88d370e7a1ca40b98d39068717842994235832a352c69d80bb0e621cf411a8267a6c2157211ac7310e7e1cdc30c8729259a104a0cacd37046a34d406b8d5104ce0d0c0ca817d1a6506562a08001081634ec02280490176549c56d84b5085e05fc4468d47103a0a3c0838d3f062206546a0434382e634e2133cd3b0002106439e87290476181429a423b8002106456742359a6e35340608d330bc234e40b98d5081e3082c01687310e7a186430d828501e257a491281310ab908be39e853483a303340c141a7807e20ca0b6c45509ce4c142b540f38a7e1ff2078c6930d36133493840d99ce655ec72f40d580aa065a047cddf1ba60a646ea819901aa01d40648d730e621cf434e873f0e52362c076834106265d54a6c8ddb060e0dfc406883105ca520c078839716dd0006000808f01b203cc6ad4123841a4922079c2350246379c01e80330d261a6c345861d0c3637d41a1870b0dfa148423085191ae608bc6f684af0c02032403a802301aa03cc6eb97571bb21e1413c40f3890e379c6fa84570c32031c27788a3102203cc0e88117023e362c0378dd9198207fc31e8ab08247379c01e80330d361a2c30e861b046a37d41a184570dfa148428c8d73045e37b4257815902ca121c30080751b5a376c011891b2eaa03546c58dd70232031c01b8459272103660478123046a08ec06c87310d261a6c39e816d0ab2133496681a68247023c133823b0d161a4c04783f90e161cc43dc80a516c61a6c39e86170c365db42e0842908b6156409143f98c2e186c2318c688247133409142678c2e186c21b92cd04ce0fe421444378476181a212c6fd2ac50fe634d868b2a5508ee23088cd0a32148411786930d361a2c30c84af047615ccbb69285099a526439886930f72029438d8d6a8477033c9b0423588c607ba0f3c6030005069e39886930f720294345870b0c2e186c21488cd271e048a0b6c0cb0e621cf430c92850aba049c0c741238c2e186411d87c90bba39bc73d87830382349206ccd6f0d161a4c3858d691ace1bf4048c78304f100060008619046a023a038c7cf127500060008071012102ae349869b09a50246050808f0d261a6c30c87050d36)) (q (ReplayFast.packedGroup 6 0x16d429740a7801604044b2800f00be23d40ee898b22364c74501405b820200c4115829f035644bc88e402d9f8e180c7e2400b8016040402d805f005a5c6415f402d8016029c0808031005a054426c81c7047a054c0c942758fd22ffa0e3c15104e9064e4b987e912e90546354843700be018436186c4805b002c016803104ba029c4a487e712a1002e1ad80a700ba016c0c9819702020edc89783b3005a00340058957128a248414f86e11d6e054404681c7131d0d6e354931d06b610dc02f80610ce511861e3858c86b71aa40c98101076e44bc362800f00be0d6c0ef80a707660034005865d02a2002c080805b016201740cb8461028604f449444618202417c793906110ce09b44af435b8202003c02f92752c5a077419084608327064c3d286a909ce1dcc1ad83b90f72040402d802d0062017c34c86e7096117f63d386cb0771139e35484370202003c02f806103ba139c3b7962d252619da273c35b00be0e2435480a7086e1e6c03086730bfa1af4373870d053a1acc31484e7132e25b44c08c2d0cbe1222314c62913061f9c4c446b3814e04044af87e712c518a61508a010fce2792150c217054117f60c987a50202016c02f82bf06b61aa4053802d006218a41dc82610d321ee20c9c0a703250d6e02f805d06be1aa4080800f06b61dcca1a82d307ce1bb4a81435b814e017402d819702020ed4897805f06be10dc3cd802d006200cc03086b30ce617f487590d1218a3ae487282310c420d6a382c2d306811b86017802d26911ace98e86a883271d440c946a989ea029c4f687e7143101d603a8f891f1a12dc7c340a7a9fe029c13ac43713ee10dc3f289f0814f10dc080805d00b6017c030827512c6029ca7f86770d524bec4ac46a9820253fc4b0866709ea259c97c895b005a16a45d685c30d963c1c046894284eb53fc35984f50c2617bc13a86a90dae13d450c92f913b61e3c49b92fb175a56544d386cb071211acad089508d67040402d805f0d6653fc15f46b38d660a8c14f94ff126a2532362c6bd0dce1c32359c5c30d651b0e98e86728d6710dca7f84f500be018433b87e5142224bc359865f263a27f2359c02f005a3b6c7ee816322dd115e359845689eb13d4338c7cf0b7f1f4c3ea827929fe000a2c4c6e91481150e309861513f2116c50144e98922457a270c759240512c615f826088b71aec01880332e550d6e4a984371295096635d8636838f1b24016803308ee16fc258410184b2116c1ad810109c253fc3e981c689c313d4080445b8202116c4d392fb09c1116e1ad810108b64bec2e0934f0f961f0c507445b82021f2c3e189a129fe26aa22cc03727410daea2382d32596076c3bb853686b7040412c83498faa000a12cc7cf0201064e02e802f0066018412c4101820228640c987e51421064e08086c313f6064c3ac875112fa287c3628349135e19c42d389de8693167c9a741938202064c4d78349269e1704434434980ba00bc019806129fe171c12cc52f29d214d20c9c1011212286402e805f0dc2287c0c9898d08b625f41ad834908b1064e08086c313f619c44ef86e1143e53fc4f685a108d6242499b8a1900ba00b402f806104b222fc4628ad325b60dac27d89d70afe159c2a1842b032624fc3398a05011a3c0a1b5c793014a0174017803300c214cc2bf85bb0ef224fc4cd87432d8e5d0c109814105860daa12cc05f00ba016c03082590202162409d944709d2266a370c1010ba51b160808a190d8627ec3a28909280a241c991874d0cb62814a57898d058a0d2448246c3806200cc3aa86bb0c7119c6080865d143e13f4484802f006619c42da85350eb225f40d5893f005a00c42d9808d1d95197627e802f00661d4432e467182024c92331c61325fd19861e891fc8c530174017803300c21c94314465d8b7a14d2327cfc71d82055483646298e661dc42bf85328203017402d818d0201187635a88728b4705dc0b7901c88973d140b98f188203040437a88f3073355dc39a87b882a7112cb96410191e649dc2d181010bfa017c02e835f001a002c30e896d0fb625ec2de8153073225ba30ed2770b4617f4006805d021a017c1af861d077a00bc0188fbf0c47431417290e08c3b003400585bd02a65822080c5fd00be01741af800d0016265c4bb8989020216f40a989db0733050c83141018b3e28543a5839912a24cdc3ef81008bfb17f44bb83451311168e37a85a30f7117f61a5834f12d5179e3a085348bbb0e44b8f45a3805e00cc2cdc7250e6614d22b1d34b0b0d157e7e4966b20dd13a60a0893e89cf265421b899889cb261421b898a88c30b2cbd0445b94322634abb82e7059a266a22cc02d006210dc4fd893f0356023476444578c26236c420937485171de43ac82cb2c810966145825900de23cc22b845908fa116c44d886888b70a2c479825900de115c22c847d0bb2226c00187c313d5116622c85ed0bb226e222cc9c70bae27b222bc28b04b201bc479845908b6271c2da85e908ae275a22dc5eb0bda26cc2da845688b3482c1454457805e00cc2b9852e886f1d3c361428b84b201bc47984370516277a225c75905965b2221bc25900de179401788f30bbe173c4eb89ed104a15a2145c7cf13b50966479803f007a010c12c828b1392482423e89e30bbe173c4ec92b513dd0a2e479825905150fe6020803d0d46) (q (ReplayFast.packedGroup 6 0x50c45549758eb24f2a4b9cad9020a2bf24b7c1410ac525b664c85e319b525ae2fd906a92d3425c7dc82e320e9259e85390a9091e3ac24b2c1551f85258e066806e92c3258474b80c31fad258606280c71d21257e4af8a63027e308a4afc13d02862a5a4a9c94512a633142ef8ce292b7256c7828e9902b23ad24adc95b217a058c7dc495b82aa05747fe4959807e010419b495782c23f2a4a9c5e5196925462f285ed14f5253e75e90ed02c23f0a4a6caa314e2136c53e494387ba250a4a5cae5027e289a4a4c9490e061bfc85b4949a1061bf484449478dfe45aa4a1c94317e125162ec85d50b9e32f24a1c3d9186924feac181dc926f13cc2b1488388d6220a498c5d92abd13ae3ac82cd076613aa497c593029524a6082874c924f02e405b801900ca0772492cb1d0fca1f6c3f38b1b124a2c7a42fd42910bd2496a7f8b0e8ecb12043b2452d8e8614b420c800091db0f44162878f09e60414476885f2875248606e814a923702a465849199fda0b8c89144e39362284c27189ee922b058475c490d8e5a50fa1b5c6f104460f940ed944706d6565c03e829a921349143199216920f081c1068304920b1f6c00146338cd218ca47fd71b0a6123de104820504b913be38180c709dd23ae3478697093e5674aed43f9854a0a7c5a441d58446511c1f283f903a9135626a88db8f9e236a2c2c46b0b521612419c20306011fb63bb86ef2cbe1fb40ec88b5106611fc9c948b58eee1bbcb2f88b491cb0ec4472464b8c96485a20bc80d082d23960dc91f7043a1b1cabe95fe91c306dca7748dd80ee052246dc7d304f1126635c849891a30f4415188fe834f1fdc2d88ce08017002c0d348cd8016246a3b2c00b0ec9232e005954e892b002c24a48b580164f020d8c00b036122a600592989147002cb1f489b8016499a284c00b0a11223600592de9113002c94e4885801653b243ac00b29d521ce005887490d3002c9dc4835801651f2419c00b2705105600584149063002c987481b8016239240ac00b2561204e005929a9023002c94b480d80164aea405c00b121920260059232900f002c91240238016008a037c00b00dd20163cc8797029903ce08e80f289d320142749169091e458a274c49309d1201676b8ed5091a3b4a401c05503191fee373967e890b021424247eb8e924a2a3f1c7952da91ece39e87330e721caca00478daafe1ea23b5c5830ec713ec92643cd8bb60f323a7c3db1b5513763a084dc8e9b1d84b9d471b8f1e5982004c03900111c2636087ea8dc31b04b7f466b8eda19aa331c6a10cc5116e041845a8dbf1e649e245b18b4a16c218bc697062d1b1636d88d08d87177c9fb406188fe01821b5c3e506d500160f480048d671d649ec46b18eb2201a354c75929f10c063ac8300860f1d6418340b5806e02d233dc75928c506663c5867a80130664004466b89e62372331c69111ed19763b592fc8c6f1dd4a8a46298f1a1b7a30fc3e32df5174e1c79678830f04fc0c345cd8f2e53222c6c00b08ca082c9874413861219342094569864e4ec22a1c24d11110eae1d783ab14a1071e1d381c686830e6c9ed433986820ce407394f483ab002c0a3869708fa075226cc03d0086133c2a189ef143613643ec8a2289b3150c50d89ef09b21f8c50944d987ae13622a1c7d5137617b402a8053031e139a27ad0530972415a273c043007a44347a284b9220d136602a8053031e13643ea87cf13d113664f789e31392173426c84e58c02443226cc043007a107a231c463084e19ca263d397099e4534a5e44b1878214ba244c8e3262a174222dc00b044e205213fc27f1c3510deb82939904161ba423984cd100a117c3124399ae0a4e6410586bf0dd211ccb1184a901a2106400092ab25b20ada1bac0e32a222f5202ec00b008610f4958805c86b70efc1e18375060b1d64182423d859608f2137c0a90dae131c26286850e064fea135c66b268109660668bd5016611cc13f423d8ef2502a006c00d157e33bc2d48c78801b00342d985a71535071e1d083a51449064e03380650ce9054e03e91fe82a309bc136913c82033d7c7a9826b1f05029e109838d2d41018611280af010d017e45d92072421017621e809308821914269400d94ea16ac631400b80161f7c3ed827900be453c02f805d0019017e27a85d3001500c639a92928017002c27a8a1f0062283c8a7800d001613d450f8031141e017637383988063002c0184033864258b2017c17b20190036006800b005e283c018c7e5142900be006800f8fbe0da2006c00d12ee002c00687db12f5003600584f50ad200c4019800d04b2017c02e835f005e1f6c98e8a01001e04040ef89630dce27dc88d898900b71dcc3dc400d80be01741af802f0fb6196c006806113ed0036080896300ba003400780310066017c35d845b0c72077c50087250e5a122402d898880c3017c030861f0d8500be02f805d06be002c080800d001e00c40198965005e27e435d845b0c6e18e40ef8a030cb61c94396848909ca016e19e94fd021d00be0058a15069e150c08089650dce017c02e835f00b6254c36080a713321e44475821710de00bc93793291356270c35888e0805f002c50a805f00ba0d7c0808965014e2664475886d058e1e4432d802f29fa274a017c8850e8e0d3c005802f00661d7c331878909e61f9c2b289dd13d6) (ReplayFast.packedGroup 6 0x580c0b19604976b2ed49bd4c418dfa1c0c935903102fa3d8a170c4bf1f2501ce620807305c131063818fbc80e71c0c86490d11d6e01cc86b4c3d947e1c0c9a44a3fa0d628fc7e24a1998a2316c63286c518e10b7e16f8a18974b2e948164c2f99aa04146024c238dfa1c0c8ac43df85b2008a0c2c3df0309305685b8f35097242c2025c4650cea081c0254bfb82ca05648324a27ac52289c1d28a6884931b3412486a485c31c0c83042df85c23f4416f8fce97f3058c0b28eae97db12345dfc7df0fca31e24f8c94913e22df437f816f20b12ed620190d097670a147304ab7956e43d24f9c70313e52e9e0d3815093db1f7c50849b3802e02ca2d6c9ed0dfe26ca0d3c1a70b592e9637f905893cb016402a857e9357279437f89aa84e31f94006425b8132096cace415184e205425c9c24f2bd509c6381827084ef0a8c13b48d98df2186430b88d908492df67ae86ff1f2d01ce0f6807284e31bf48b74151a2d21bfc8e9410182a20404138915a884b558c21286ff1c4527a67f98efb02aa42ca177d10f13d1067e177819e96df052407591f896c7523c9a88a0d829620545064b5fa1a63adc0b08fbc8ccb19945084b47a5ba1bcc269935b08fe027259ec4911d412cdea6a929488f311e40434b21859a5af258fc15f02ce3aa258ed3790b392c6e1d383a315d9199600685ab0b66199462f4b0f87864b2451d82a3131a434a537c68b0d3612a24c6c1c7146a0e7452747f794de43e220bc811131a105a2d8c373077d16b63fb85ad152d09c6138912a834f16c40d385b30b563172577c795009e052a572c21b10150b960ab906e822321cc92040db81b60442170ca1905ca0b8488e4ae185020afa56cc6f3081e284a53fc8f32ac126560958a7e91bf237c4ca96951f552b3e03694c685e30bc419f4acd8d8e5602178c2f114712b2e942859a958b0c84afe4ab79d86056c837415182a20402512d0db144a3ef217dc2fb04c12aae12182530d492a96345869d04c52a06008814894ff1e5408793ef0ee6539253bd5490d5257f2537d0d30e0243c2536d0f91f9a059488b4a5f8d1e4fe2528c6892dcd290e5218a511d1a059c7e44a5d957e0e445334a5182ca583c7614a439d76583c7e04a41a1f23f340b08ec688bb1be4555956484af11742214245848a095a51fc1551d7d28e609893a2946f5124a59857e94570d145eb4a2582c63ada50fd0dd07f643fa50ec6f5052d286688f914305c63f4a4f8d08313e23d7250bcf6f207e05bc84c4a158d1e597220bc4170045188e3118fbb1f7e0b7c7e04a11aee657cc68849f988ca49ea08dc9f91f3a046c7df49638cde2842154c0cd12c60aa405880b700360204509c4412ee100a60138029004a3a3a508c62725e615fa507c4cf08ba280a506c07d09a5282e7a3901f02f64402189c31323064134188913a86270c4c81c830d204d0c4e18783132261179e39685e693d727ac79f4a098d225e5a502c6750cda081cb464a038de611ee26984cf08f611024fdc03713f5280625f918c93fb102c206923e93f700ec01c90248c47188c17082e3218d0db6279836c93f3047c08c900e92c700f44b149f791e60a64a32487fa45e21fc1f649f38dfa40c24f8c16f205927be354972e93db3b6c37e8ed493d7405c0be910c93d3436437e90de93cb3f7437e8fd693c7080c104830493bf3cdc806817d21b92776232857e93a7274c50b87cb1445276e3f4800293b31be426a49d7854a0a8c56249d38f921f5c50d49d18eb2241c9108674938f1f7c56549c3880a4dea4e0c8f327dd26e606b810681e700dc07949b7851e0fb24d9c7031dfd26ae3818ff684cf099c4d549a188ba1544300c12b0afd099e13385fb04ce18043018e710bde26cc9b046018c0226824d9c7970d3e1a343c985c90a324faa4a2c7390e5e049c09a855c84cf39a413387970f2617bc3e3937284cf39a413387970f2a26d2133ce690f2e1e5434f86950bde133426980cb128a26cc39c872f04cd26d62e78c96936715442fc8e64935726ac6f44073889e01ca4d7c68b0d3612b24d5c5fb1be5269e760815b20d9268e762907102b643da4d0c5fb1ced267e30085fb1e09266e141899983fa077244dc2d31135137616d84dc932f3cec832816f202126560ab815b1d19237e46f8fc0931f101c831496b92d641c22d1c98f0897168c225498f9e4e3ffc0be90708e4712442478f8a86933a0478681551e510b0e7668fd102aa41ea047d0031f42055474f4031adba023c01882cb29fe295c518933925b60b2ca7f8a570b8600c43c8874105861cb4aca85c526560bc4b8e8aad104a53543098a8f04f22a643b684f30e8a1c8a047c08f083a2a8a047c735059600c41a49293011d0d2601882cb0f62263c1738348931f1f5452a408f94ba0b9c5604031859a00c40a78a6280630b340478a6b006229943f28a6683074c74616408f859a023c53487d329fe2992047c2cd011e060a4c6c4210045023e16687350fbe023a4c5c26907d906160e685e9085a06124c4c4f3275a42324c2c7590c321ddca7b498390224a3a4c0c4f30bbe161a4bec2190dc7185c36386a48d0b1a8c34c973c8aeb13ec2ba8532830b02a43719273030a218c342976084a3046c06b82e101e9090612082512b1125ee00b80b0906f18bc41b94228ec71d8ca784977a9ca546a455c3cb25ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf24b924ba58d5e24925bec0192a991966b6287a685130a247304281850e0a0432c4b358bf6442a13ec27d050e1a92570c1771e792b2e6f98daf02ee3572540c155129127ce4f98ba494f711ccbb84a379be636bc0bc8de0943f038ca2f4a1d87660532451c8a30675286650c8a7d0bc62a5a50cc5cf0bae29ea505ca0b1552179454b4a0b8b9e176454f48b585e20cfa19cc741067118de45a863685e31cb41784313a7ce0c4a4e0d387138113960fe8ae089bb0b4c26e44b38bea139208cc119096526e608c89b8906f081c41b48eb8d3e23aa211c4750845233601e88cc8a130f9428448c3879e230a4fcd0bf0dfe4212017d0d5005e3cda4dad6bb0bb226d21b1c3d306c50926ace824893e327a425d82708a97133c055854a93db1e64a0b49c79d36058c7ce49959cfe058c7854963ac9a4de42cc494796ce482c218424984924862178c73b0e7e0bc246cd26b128e47520a8c1511356058c2d6455f8abe4744782848f239101c60388940880343a420090f691af287c8744665a93255ccade92dd08e6507231fcdf1093e37cca5d463b9dc2124424991888abf157c77c848d1df9157e24884932389127e88a907102ba3b12172c49f05ca3f240af8faa85cb127c5fd82e4893f3f045fd90f4892b445483881591f950c4e95b81e5059e0c02170c37b07e10aa62af82a91d52058c7d542a982ba056474642719e263a1c0aa8f3082a705645fc4101a0de406c0b9911480e73aa474d81731d89012e09e813f185100a6039804b0052147448887250de604c408087a70d1e103c306857e8203012c37c82a900e6012c014851d29ce148448887250de653c498e86f90202119433688d702a62b342e286f9077e49dc4e3961882a7054c490410180e6012c014851d29ce244439286f3026218342bf840f0d1e11cc3d3827080e7012c0148131263a5384507404b80e600a428e94f10c1a01cc014851d0a46148437c931d00962cd44e889632a8255ac18940738052012c06981310319012e170807300521be498e804b092a5264a78810085c300a428e8073092a31c4098931d0df20264a4e809f05c2005cad980fd2dba09c224ac073078200a2177ca81092901ce014851d0a4212ac014851d263a1be4039849e85c318348eb42718c1a2e9a039c02929e214742918131263a1be4a8c818d0196064c039959325f21e9c34487bf27aa27c2039c6f9263a00a4098818d032614740a8806511b254642bd85110a46148412b80732b025cfc1384073831a29dc37c931d032616b40a880cb00a60194baf816702ba252406e9231092a1aa493b81e300e60dcc4f68c8317da46c2039d27729e24c743df8697271a1994039409b85c2472a014c63b05de270409580290df2043c00b809b01a228dc04c409b8df24c74014863b05de04ac0878017013610944ca409b8096064c4fc809a8c770bbc4e086f9005218ec50e863f14324bec98e804b26d6282a50ec63b05de00a4068812b03192866014863b01a20bbc095923b021d18ee98e86f91432127e3068c9685df00a437c82ef143a2b2c253849f0c7628de2e08a36966b11948994b0f89fa167250ec02905de034498e8acb161e28744884b0f94321be498e8acb00960bbc4e892fb26d60c4a565c02905de286437c82a901a22744a4e85a28c774db413e863a94db582c201961285df28640148a6d263a1e5437c8acb29324534ab989112b5e0a3439894dd28b60bbc4fcc51913f12b2e98e86f90b46040403b804b03260262536c02914324c743ca86f90c1a475c02394bb0201287656594b493f327e4336851b279928664788028941727b4536975e93870efc1de8255060917164e18bb4805300a42e285c104e9171663981352b9600a437c931d009654643028c510f721c942e28c5e93f705f45be43138fbe284488c410193be1bfc88c407380e60c4c5e889fb0202472c8e890550a822cd24fdc5b30b522f92039c70300e63d7c8b6818122b501ce2f9800d09b61f5c50c40298df231a4014807327de23cc3b98a370f722c3c30640738df200a403982a9ab5e4c745078285057252cca2482a880e700a403989d197664db4730407384ea32342da8c6900e618e60a685a280e71be46468c69263a00a413a857b2266170c28c9277057255042d1807306e6312cbaf4073a63a27b45054029943a00a49f788f30ee624444674029991a31a498e86f9193200a448886f30e4a1cd43998c8f08ca27e433689d10a3216d42e18639279a1a3c1e184cd2ebe503494a88de805331a450e8c8d19324c7437c8257191e119433a819313f2235c10085190b862b6c01489fb00e65d7a64cd31d0df2325e8eb82ee943b323450e93ef0ee61ee4587c693132b146c4ca4a1d991a4c7463486f9191e11948eb86750cda08042e1850d0a32146ca998acd0d121a443dc87bf143a1cd43b983ed13a22c3c1e18c4a991f31a41774c8d98d231ca642d02d22d605f47ae4c6998d2321208dc11b0f7932160238135263a1be4a8c818d2b96032c0c985ad135605440b1975f263e2f6c3a89767132a1cccb8e929513e331044f84c83a2ca1c0c8e34c818bfa1d441de4c738c1a09d2638c60d0c4d31a6302951897a32f3c3eb8bd098bf16b44d5815102c65d7a2fec5fd0779046e3df8735286501ce08d8073147d314630294bc9897581cb094c49ac1a) (ReplayFast.packedGroup 6 0x21526e8c5730c1d373651f86030c9d37263c28ffa84d709ac0ee4dc78d224cca6e2c6e90d0e1c42135c26b03c9370e97d8d809b7b03446de4da989f636a26e0ce9b02b63ffa6dec2352bd936e6326822c9b6f13ec29a4db59fbe3b740b1917a9b673ff40b08f049b632dc49ef4b7796ee000a6d5c027004a3a4a6cfd6011f7d245648a90e0861b0c3481440c7817e031c7ba49018ab615743ba843e83d3430486481e921850e5648083951b3d2e0e1cf8b829b230d3c5e34d8f8a0e0b6c07648358ab6010c41a4b718e4a1cac2ae4b319de2363c8514b1fabaa2c7c0ae81591d252c7e75681631f5d2ade598834f1671250e55b8b1f12851b2636586c92a11026e6d5809a945736445b88a2a9b5712dc25d8f8e835313ec0d487ee88a336ac878444f889e44242289102889f115422791049b5b0a7c5834ad5838e2b526cdc039006a3d3248ac9151f7d08c675d823121a5028e0518d9a9b5741ac0ab8fc49adf0e7c6b74da99746369628e855c9b4711543fe4da188aa15ba6cfc901172d36761a58278914b0b244524d9b843a1b2c5288a5f0d49365e27e85309b2746cc29f904a96e72dcc1a58b9a9b232dc45ca423581a208d4a6e4d8f82aa3faa6c6c531093614ca6c5c12d24b21c426c3c12d2745127624e852e9b0b25941ff93489b070d141a78bdc9adf0e3c1d38b8881ab014c06a4ad782aa3fe24b7c84710cd2296279896e8f133204ac943ad8ebe23f44528788875735bc1d583ad15ad150629d8541208d0bae17591be9a2b34547ed4d81813a58e404f4d7fa0c6439c0ac8fbe944b28941ff8d7a9afb3aac840848f21052d564eb8b549af70aa41b993589aef14743074c978dd24b749ae8c969ac300842204b759ac22dd41a58ba09aeb1f7cad54d738fa631d21e7c3cf0dba501a257c6bf095d35861a78d60841f1b6c1074d71873e2ef26b7cbbd07522cba420c2132c3a210445d9207234135a63f28c7a9acf53fc46d4d658fa632f26afc7e51abd35865d0834517c5357e3e98cf09abb170c3034a118fca2cb2110c7e519e1075e11081d691830b2c18247af979631f23b3ca112be90f26399853284ef085c1e48276879b1f6c60f420f885a185427992e3079a1ebc46080a1041e23543b3829a85cf0b9c6784d5b8f9e33ba6abc7db19e135563e78b689aa31f3c657483b8f9220ea6a7c7db19ad35363e18c889a971f243ed8cb09a931f946214d47ae6a33526a1d1ab235214f48214d418fae335a5bfccab0f9632ba4c4cced0fae33c2480c3ad07362dfa230c3cf0dba11822edc4f30ebe176c21692e31312230446a878311f91e8607c80ec84eb000c13a96aa8d03226455441998e960eb43d0819912021a04b1a47af88de4a0c8464461acfa1ebca0342a188c2101c150452d8e6214b23b3c1c50ecd2a8698e8aa09a7f0adc20393489a77027c90c94dd093a1afc03d84a89a73088cb574d37891e3a22638c0030fca31c25c1d6a3170534d61da946e893f127c28e8c68923324648be4d338a3a255a4b2d06712ca3af2696c3bd077e0b3c0da83049a573efc75c815520c5255e87b89571d89089e11382d90345348e9c7949d013201ec5874d0d8e82343268bcd17230e101c8ae4d1fa10e3b640aa8fda9a2f0ffc1fe91489a2b3b640b1916c9a271a3c34b870a894f1a5434f84d284b7550c7c842498492096c04f4249894e0922540c9ab150216b2663d06502e64042660ccc121fd2e66663906702fe3ffa5c0cb8102862e624accf3b02ee4192451c95911453446a4286bd0d960ae2687c759195250024d7c001083226ba686c869070d3426ba392bc9a0b081419b452d8e521cfc39e852c9a0708140dd438babee0e2a67fc2f706bd17e62fc8cfe99f333e467481711e4933fe88985fb221106760ce8af099f305d46744be78fd22f9a23cc22508f133a67c290ad02de413a673c4cd2252133a672c2cb2481337e13e83f299b7455c7bd826d2271333e528889e8bf3180c2fc910c998f05cc0bc9012993b17e4838432d81ca0cb408a4ae58f2e11f45728c9c998b22249204ca181ba0bba5e1c931198a17a465049439d76057483243e1928630d41f08bc2998341c40b8901c997f1cbc39d833a872b0e546094cb5837e0972656c0672e8932a63ac94f6974b1adc5d241d783ae0a5a5e5c7cf18f12b0e5618abe96371a4414b482b87962f2a118c231218d17fe2ff882a944f289cb148b1a8803100486e421b8436008a121c8172c461a6412195068bff17d42ff48538f2e214a2ffc5ff2225328e7f8918705c6449264ec6c12565216642c944a993342b47f881551ded134637484d12731325e96e809d00f6134a647d74105fa12525f3d6d108390b9e5f382e71855168653a85a11535323661a82e717e1320e7f790ab02aa3bd2561c7cf158531ce636808d163131c63e78d0898d33f2c762815520e11f6677e8ff502aa42d23e6c6e518bd152eba7854a8f8f1f1c3ec87cd15851f1e55f87c71581317e5fc941283df1a4c34581ef0e1520261698809067531463739506989704dc9724809826e0d5caa48cfd10121c125fdd05b2cc642f25fcc4650e252166436885924852dc61a5834f16e11f760098011007a00fc0a587dc89a320042684bed856a0f0a5f2c3d521fd0abe15782b100dd0ad615982b500dd2f469b290dc976b1a3c34b8710974f)) (q (ReplayFast.packedGroup 6 0x4a5449998002480249cc001290924c6000921e921f0004487490b800248d2352c0010d491d0e000874291db04fc6854187827e061a41ac10b106918f631e827891cf1f6c54848cd8d221a6438540b3822a044c00b8063016522f60bf900e914334942168cd48933023424c448180360084240880a90af0fcc1b1885690ef57f44d993b08e1b05fc80843bb8776253a284c5090e19215e19c95bd12c9212667685df19a51f7623e8ee48f871c8405247c191be56f479d4731aa121cc23b3cac30e7f5d7445e473d8d825e7c3fd93ba8e6f179409f93d6830f342c9f681868e6356f404e809f0b46005c031810e8e53193c3c38d2a85f71b0410c82ad05f648f2386ccd90bbe33ca380c5eb18fd1a76a478a0c8d371f6c63d8cf110922cb2349d48f15e2000416687590f324f54270830101f63844af2468b9bf237ec8da413981f604e231ec7cf19d918963af834b020a4bdc18c461b87a21d3230cc7e519dd185e185810509be40722fad06920d6123c75445f19d36405c24790148bc3178454a85df153d17862f285eb1515152693c8a3a8a5b0e9cb0945098bca5c5a246cf4122250eee1dd8956884b43c42128a40889b11f4b3344258e022d7a209cb9919810eee0c08e0d1e750e362f68c8886730ce41c6817903023c9a1c6c33920e205d47a24339a1fe2b84833423fab7a08fc2d143038002570c1f842958bda17ac53c429385260fca135c2532bd508fe089964f022908ee6b98bb683df360c5b941d7933209aa0d4c5730351073e09d8cf8838317645f2400b8e66002a0cec5f516690656399833881ef1bc40eb40f3847e067206cc0ef11bd03563b98a7e81571db447640a58ed24eaa022c45f0825003622680f28017142c2844001801a002c000841914dd0036022800b00021cc4349869b0e7a185c3458619015603dc2ca87b90f821c2c00680a51ae6123473587c30ecd011606a800b0e621a4c34587b90f821c2c02280a481ab03dc055c737001614b2022c6190c2e19b400581951cf1002e398873d0016016405580450c0a1524a5b4045808a02ac06a800a808b170c00580590e621a4c3dc81ef13a60112055c00b015618940218041007e1cc439e86190a9227942f8863d139902ae00585b50fb901164738625008600fc30b8619139e27d44ff81c101b1002e022800b0e621a4c34587290f72384a022c045039e002c42b8045164a02ac00586930e621ee405280010832185c5598294815708ec02281cf00161a4c30b868b0c321ca43368b5908be02ac3d483031b1621da181c7310e7a156434987b9014a000ca7885f10f86330a055c69b008a1a4c5ac845f099a1cc411d873d0ab21ee4052806b039e002c92c89bd10ee000c49880aa847714740e7c0450016073c39886930d161ee43858c70839f288411d40458d161a4c022870d00161cc43dc8c7081e328bc1c68a62815739bc3c38e348017002c07880aa832b1f243b340f18d26288439887b90d261a2c38580f081571cc434980aa81e3236c05240ab8f720294345871111b5011634986170d1618641dd400b8b861cc439e86190c36183c0788045024e08ec00588cd0b0602ac485400b8016049c34d869d29c2021a022c60f047604b402285e10c36186439e87310aba02ac22285f10d261ee4052868b2b96073c3888c890f96321a022c60f01e208ec0ca85ef0d3a1cfc1c28045032a04b4ae58aa4832b04b4ae588a0808b01144d786930e621ee405280010832289c71e8e3b186238fc6ca8bcb13b2047429e87c31b4103c630780cf19ea24e430780cf0d261cc43dc80a5032a554439f92272482109418180f0832b183c1e08194927308ec2e08938832b1cf4398855d0d261ee4052873f0c32186c0768195015611142f881cf1a9a322a4dec20922c1228621282f51141109634986170d161864388866d084a26f249cc6930c2e1a2c30c8b930e2219b4212827912720bd4aa48ab89ae71f246b948a18d3a1a2ca3c88a09c2b081c1804d6b85e609820e7c1cf0bda35aa420c397108128f607188dc849b093451e4e138f521f420afcdef1b5e057c6ee4e118a2a0c72707c35d0b89383678581611cfd189602c80570c493816165924f1c0a0cda705c6e71be938269fa8df49c0f1b9c40087108e0f1c1cbbb4e058eee594c1824e038d764912700d4a70e2537fe406853095af3c0456b90b89bbf1b9c13a42f18e6a0bc24cad5df21a515863d2856083bf0cdca9a81de8c0726547a144518032004400b821f036100b62289381005a180c6ef4dfd8d821b9c47495ec81231bfc0484dfb9bf21e1c8bf4df98f0a1e0c8bc4deba5f637aa6fbc0b92c7202da6fac71329a21c426f8c4fd27c5079e3c381e682a7054c74a815d1f6137b638887130dca19ca6f5c75117b6473a0f8c1f703e244824d3c9a721e51346b4e8473250a134242ac77906790f2639283c8893b203442a4047808e12726efc15720d937264d582791bbe1e1c6e44c23984646c437f91509bd31c4c26a4de798ea1f2463b4da188aa4c1c6d04de5857217126f1c3b905c93786775909702aa3f9a6efcfe30f063fa26edc6eb055e1c426cfcd9f21c137661b983b898e3219c6384dd78e261c4422f86e5087d09d643382748adf1e1c2b74dd5843a49f23f7c7710fdd1c6e38d886e9ba753f43e84855884e1d54299483d907a) (q (ReplayFast.packedGroup 6 0x48bc3dc47ab822a03946fe474798b21f9c62a473f8fb63162364d3bd1bf202e22a2c4fb0e850bc65b381af0b6a08866508d9681571d44a7f85c30ae64cac97d87ab0f4e1a242a283b305e21cfc3d892f9005250d41108279171a315c6378bcd0e8e02aa178c7150ea2170c3d5854507660bc43a887a70d964bec3648d81013e56d4a349549080e35fa178c2f1255d262618e835685e31d442e187ab0f4e1a2497d932b0af615f42b9818d263e032c34382f1166e4f5421487bf0ca2157a178c5c30ea21e9c38a87ab0a8a0ecc2be818d01961a1c99594ff195a5524032931f2b961b2c348857313121484a7882f101fa157c2748387003e007432883e707d257040ee8029263a23e44eb8d9d0b5246548c89135194a285a4c4c5c30ea21e9c38a87ab0a8a0ecc2be818d01961a1c99594ff195a552498f95cb0ae62c7c4ad8a810ca25d9c3b988579b3a23e22a2c5c30ea21e9c347938d0a891cfe39388db10ad1c9e46d8c768a8b170c3a887a70d964bec2a294690c19151638a85730b861d443d386cb0d121eac1c492fb265653fc2bd857d1ace1c9c2b2873f0442215c13c8c0b18ae31bc09f8c77042613cc2ef83cb0c261d142a2922311f20a649fe4857805235a2110c22118c11cfe0a6808d0e7e08846128cb719da04f4754818d263a3ad4065847b1921088601482208e7f16a409f8eb28e4f0534393873f0b52215c09f8aff0bbe42f242bc02914211cfe579802915ed1c9e583802916191c562e187510f4e1b2c34487ab265653fc2b9872725f200a454c8a8f04f228c4556875f0e8a184c279878f07121cfc53283b3286a292c38a8a568e7f13ccb25805b14ad1c9ea7f8dbc85df4e3434784fd0b2e54c406e897505dd1c064c484948d37059cb014693825a049c6d844c7a5aa170423984c709a61a1c91b86950d3227f4af3421f8e4e1ce4298421b843e086a29fc53f0a7a464a0e3c4131f360ce2040c081038e1dcc30792931c25071e3cd81c709a914b6b378a6b027e30aa0e3c1c70c1d14666e38296881f1ddc19e43bb88ca344c20741c7810216d42e0857b0d261e6c2be851d0a1a215c0e385190e7e1e6428d83bb0d360874a5282b52dc630c4ade852c8d371e6c56a87310f9243bc60743bb810216d42e0857b0d261e6c2be851d0a1a215c0e3856117da1c4c9a195ad0e01071e39f851b0a1a14744f2877705a61e6434d8ce5064a5294929948b038e4ef41dd469b93ca1ddc16987990762071c32887c90d35071e3748e0d038e03344a7c9e3056d215e3cc86eb2e4e10cc15781c707851a4e28e85c10b6a053434988570e7f1e6c39f46938af6143428e857d01021e6c37597271bb60abc1df868d0e26071cad685c4838f071c38944e1929e1f245aa8848838f0b2c4c289071be9020630780811c261e6c26a408198a21e64307857b0a3a17042da93ef15b21b9c98e92c324ee020450785a3090a4f541be86a52c261b0435d81c70d26317c27082070e25020698e808100ca03347054ad98c1e16d42b2859f0f921e6c3b387db15b233c2628c60f0f3631440074e1380520da2628c5b5029a4fbc20985a307e21fec1f68285263a31443888713077e51d42e24ad999ae19ac6034081816e02c400d808115b138465fc8e0a909338444244c918bbe17a46484e118bca17ac65b4e0d8dd211ea380cbd10ca3194438085e50ca1381e3ac94d29bfb0d94a89924092171b044854af1ac362bc4af283009bf70f2c1e88bc09b5b19cc38540ab8c2602aa6a0c8152572008a5aac5df1a81275e4eb8dad16a937e604086a49b7b236cb9c8ac099871b9c66196d69b431f9457a4d95871e5a5a61bc5e5186d072e1e581ca9b270ed46c5d4b90d9608749e7957d0f1a0194101978e9b0f2c24b6e8ba09b0742bc805853f2175350e3f28a8e994f5d7c1b48aba952716d40a648e791ce2a4a242c593252a12125a6cbd7194e07345a645419a8615046c94d4d877a0bec1df4d3b89f65a1a688d62709010e362f5838c891b12343c3960a8e0317b43804989a9e2168a4a7c7c913111c364a7870d12ad1c5e0a187169a1f08f41de4cf9a176337e3c39096800300047034cd380023842228c00108a11c1e000870689a300042684cc3800237f211ac001046933060008dbc995300046c3424980020922643c0011a7531fe0008d1095cb00045724c318002570a5f2c00119bd2ede0008d0e97330004bbc42438002090a555c0011555214e000885296e7000465448b5800222d25acc0012dd909f6000827c93db00044f64b35800256c2592c0012cf527f600089fc94ef000453b4aef80022bba122c001048928e60008a3893df00044f749838002260a43fc00110fd25de000897684830004120476380021d8a475c00111d509660008258847b000411e427f800209fa3b5c0010ed51b7e00086de95c30004bba431f80020c7a3f1c0010fc50cfe000833e851700041454801800220022ddc0010b752b0e0008e1a836300040d84ab980024aaa559c00125b12a9600096ee90f7000443d488d80022232545c001245529fe00094a294f3000495f45178002145a537c0011c31205e00088168d6300043584a2180025672027c001009d28360009588863b000418e4555800215524ffc001281527d600094e493cb0004a1749cd800252ea354c0010d5126ce00094dc935f) (ReplayFast.packedGroup 6 0x2162471c361116b004c008814910d92266038801300224874436c03d007e168a038c07112764b0c3f2893290b31f3c4a048258ae629aa401c05310051d563ed893a883f0c8ca8993b112da0fc21efd4bf27be14bc2ac8755081503a607483df0291026e04d841e8f4b1f24607479f8bda1f245bf47618bda178c6794637a856119495682010eea1bbcb2f84fb2e0e04ac03784cf015a18da384cc7919aa238c67746d38fce53fc078467994ba0e9c1c78c428c2b19a4b16434586960d14000460b87721d845188a9914ca00c4556878f05924ce44fe86130e8a21b44778a8e8bfb2b3c31382b68bbb1f6c58045cd8fb62fd22b1c4730ac515de3ac88730e85158e36686a489b72b3c29242a1a50a29ea0d2c5b5034a158c1b3931d0d5a5354b67844508ce351c15084db0f721a5c9c644dbad9e00a4392877306ae30041e384da85430a8430543678b32165c34b96308543160c1de8540834b158cb67931d0d5a1a14233879725261b9c96185cd0e4a1ccc3ad8773078a165c4c4931302760d9c437886d10c2136c5ce873f199a33546458bdf266a216430a82a10db607140d28b532dea1c2458144db8276119c989836710da21845bd931d0d5a5354b67844509b62e5ca208bd889b704ec233931306ce21b443084db085a2ec4a208bfc89b7119c26d4563a63a1ab4a6a96cf088a119c3cb8b89182630b4610842d1a9230fc94992c318861c94399834f1312136e2fe917488cf177423344c38dce2a2a228c6c10f2e1144572446788ce35bc534446787220e846b78a46812f1b5423484db098500060008bb90da6279c0008bb90b7a00045dc86d3012e13040a68ba1170e293409e85ef0b9e06448384097975a000a000c001174213044bc92a91a2213045c3879b077a0e440008ba10f2e1b4c98e8baf001e53f431e8b9b088a2e542f49786800300045cd879b012e1f7c5dd94fd04f100063cd857709822e1c369879502861e943ef839104f2209443886790fe2169ca908b8f08ce11bc000935b17290db60a184f305920f641b6879f0ac520962608b872c92591459988f316f11e962f185df172a4c345cd463d88fa20fc3748801268515de04b8bba8aeb156c5b884fb2e2a47622a7c17902e6410227ad08b02e640ca276c10509e90a4eb868293265613b4b86893705264cac2a742938f260a4c2ba80ab104a1d8c2ad4575926e5c342ba854f8ee24a4c2a74575ae1a13b2149d70d126e18f414997190a9f219c66e42938c7a5c344ed854f052613b41b7c9fd06de545a276c2e719e21f9c67142e78faa2262149d70d0f260a4c11e96d305ce0fc40c88dfb21fe419c3ea84ed14150a4e0c887a500865c343a88793077222d49b185750aee26842d18413052653f4433894c852731c414982b50e2122d66d487630ee21de41f884128a9f276c3a887931b6e47642a788b493b74bec205463d926e5c343a885c32da25da431e498f8ec628e42ae494d847e2a5a49bc7e5126e1dc4bb389da85cf5c343c9823d05ce0b341d993be926f5c346af48c3ada2236a441c9fd0fd200c238cc0cb1af10cc603e961285470e3c09e93db0e321982078c0f10662298c4418a49058e5a8c15183cb151a4c7c6408a9712be167c2ef893681e35c840784883adba03c61988a63145e084c07882a307962a3498f92fb152e257c53885df11050cc698f889915525aa444c8aa9054606445468a5507a2041419883e925ae137c809433194aa4bec5388d93145e1ae454b846b11322aa43c78a3b11862a82151c68106624c3497d8a19261a29f4a7e93871546253451d82a322d602a44e88f9490b70a1463f47018c7e1c0234ed07120ce418c4a984fb131113b698f895f027e5be41d982cd2bfe171cb5e8b0523ce317212ac5a30ec6216a11fc23f2dba4c7c12a895f029a064411f92fb09da1dc427d89ee89db41c43988ea909da177c62e808d160909560c8823f263e1d443c983b32d12497c973869d05722c4c5908b5f0ec6095234ec3b31b1509560c882b916262c84b0c89df16be4d449d280f90de61a7211fc25503221d4497d943f2d5249dc5bb8357131e08fc96195af2a2e046c15c8b1309be4e94017423f83221e4c1b9836f13fa08fc6958a058ec658224c7d6991bc925b63b889f485132b642a993ee84ab4c7c4af814d0ea2000c3c981910f12095428e87630a2a104c4c496090f0e41b212acb8303224c7c4af814d20ca4c7c0a6895f0f1225b40c883b92e5e24443dc825511e6168c14480b72c3255244c7496d83221dcc5bb835720c5095698e875100061e4c949972f12221ef44fa88f318620c8c28684fb09fe144c67c8729021e1114467896d049e0954035968f140a33dc4a48c1519352a7e07193d092a3254454f85e315112e3622f8db90c9a3582223c127088d2d56360845090d704243bc886a897328047b691970972464a500ca011ed212dc7b54a018976280229fc53f207513d627a8f24967b02ac6ae4b0d803e37aa14bc3f50ff60a5a583d1a72d0246b2555c6bf08e61ba49cc8a21155654da57fcc6927aa255a126c0d104991bc637b86f124a92bde8228b3d20910db63b6836c95b327d498b426ba61a00a43074235998208d41354a6b807e4dba50bc9f5022927f627d87510fc5217e0a1885f0c351d1e1528da08e7f1d1c39f8c5b18b21f94a7f8c5693cb)))) (q (q (ReplayFast.packedGroup 6 0x14e4613814d0bbe04fc83894672015060e0c184b50b0a1224001844d1886299c44791e115d61b2c8ed41838b0a000c1e688950ba2060a2c2c3cd11e62f1c2268c4325f2309c2ef8585104e1d522c2d2f9184e13cc94f858514cd11361e686f50f36199c3ed844d18220a6c3dc87df0ede09e461686ad115a235447e865b1a265db2356c3cd0a721f6c3cd8667089a1bd414d87b90ede224c60885e911e62f1c082876d0a8e1594178444d8a720a6c37a87b90ede1ab404084e30fba113422080ad2bb112266088c27079a000c24481828ccf0f343338c43184e4ba4462882f184e177c4798bc70eab299c09f86608ccf05343f386670fb630a2333c3cd11e61f6c29c8bc914d230cc08285a9027e177c335900b0aca519c30743cda70e0f322ecc7e718650f3660f83cd0fce30621e6c3cd270e308497c85c329fe24d49958c1f183630743338ae3182e121c530814d0b5204fc04690bf0bb23aca1e6d387079914c6a7893ef022a044c3d985310a5e007c03593e089b72b3c26d86a924d91cf639e8b3f0fce2d0a39ecb430e7a2d0ca7f87db16891cf63f28b408c0735ec30181812e8118fe0ab90f6892b18fc24a80ef04a91c5e3f280008e2b0fcca1b43478e4a0d1a32ec6f911b5196602788dc8ca707ec68246378ef22dca30ac5df05451766656809e8b7343b496390e08b1b10ec31b40118f2e5354ad9938d09fa1d0c04280108aff57fcb2887590f2a1b0401e887b09b22bba074c5b50c0d004600880e88aef00442bb44518022114210dc011043513b60088d4089cf00446ed44e38022344226cc0110e79020600880808903004424044d18022331224ec011093911b60088dfe88b7004468642af80220aba15ac0110569105e0088416886b00444c1442f8022116a20ac01108691046008858c82470044091431380221d92186c011119506c600881b085f3004445442ef8022226a005c01100150aee008888c84cb00444444203802221d20ebc01110e5065e008958c80a30044028418f802221a2088c0110829026e008883080df004440d40678022205202cc0111025015e008881080ab004440640538022202a011c0110045010e008806e808343fc874830f061900f601e83b10dce1afc388870b041601040699277056d010635f86e70e221c2c105803d076250d496194fd07d20dcca39961b0226168a01ec03d007f1b9cba4403d859a5a4437394350d7e00f4a6d95ff070a075cb0d8af10d46579430a830104060adca97852b0e1500f600892c30eb21afc373879510f6221401e876f15dd00f600887950dce1afc1be86a508ea21ec1669691286a1d64189803d2996260c159841501ba04442928d8c807b004435f961b2bca490418080dd0406008c15b81b700ce36b200acaab09a1004615d8043007e00442ad805500a600540c7803d008217e44e540418bd217544dd403d80a6005402a818f008600fc008855b05f10056008803d007e200c2d186090b6a4d42009cea702de3a22008c015271e01540298013002200f401f814b031a168a00ac803007a00fc2d1935100b2482c0098011007e00f42d1814906c24d440208043002a065c2088029139e26fc0a284ed130d00560298059007e00f42d1935108da004404c80150a3a14841778825013610bc2af401580b200540098011007e00f42d1814906c24d4402980990082312402b85b913a6051202cc03f007a168c9a8805500860164132446d80aa010c01e803f00b226a423685a326a21364132c57f099e104413244d9807e00f44d4846d0b464d4402089a509c616e426c44e3802a00fc01e89a908da168c9a8801100822694029809918920bbc26cc7d7135911b602089a500aa014c0c786050f961f5c4d889ad005211b432c42658082014c01f803d0b46004404c84d90a3a27ac02b826509c5026e01e8043099e005451189c90b66026a1ebc17b20150d3619f924085f3010c01f9107203a444c273931a84cb17642f689ba80af00540098011029200f401f895706e654a2020c05704ca010202bc055007a00fc02b92930ee64b0c40182f906ba21b41b98a6c85f3200c45a404180aa014c0c68041007a21b49a8883f138a139c02085ed0bd2288ca7e89d48083004c02080110292014c02a818d10d901c637386a4808350b402083d726a1010602080550026005407e8053031a004469a921900e23612020c055002603f435e8041007a00fc02b835f069a44dc169833d0e4a0be41b987a885f3014c00a8055031a015c17c8d2b279e34fa17cc05500a6015c02c82f91baa14661da8384869b0154029818d007a00fc3fd85a30d7a1e4c9a8837d06e61a942c987ac858b4a7ca9042c184fa0fd20cbc77307ce065a038c05300ae34e403882b6857f169c38b42658f361f24132429b8fb61f84001426594361f6c51142198dd614620cbc2d326ad01c6020803d0dd60a6a00ac01500a601540cb8755127a01c438a860680e300540298055032e1d542e1893c802b01c41e28755127a1e4c02a80530086005402b80591132216448f82c10d96238c90794312dba1e343d685c512561c9449d834d068a08641628a3b057e1974329892c8433086412f8265050e08d2471c2c110b21d5449e805500ae5b741aa42c180ae216402a835d11321d5449e80530b8a5c64160485980e224ec471892307ce) (ReplayFast.packedGroup 6 0x2ab4a568a3108ba295c1c486a70ea629cc5328031267221bc2348a832eb6184c53292f9261a2a6413c867f0e8a1ffa234c2130c261e4423486292c862af455892f909e2488222ed6eb07661d643d386bd04222994a568a31042618f41c4845d1506236c55e92f90d5213c654c84f12d3511763ac87a70d7a084414c975a842318f43ac87a70d7a5bac3a994ad17b6236c3f28ac1146629d497c82a504222a6c986931d04d619fc336845d000e30e42ef91708c7b1d643d386bd0a921d643d386bd0c7a1a4e11f8c708c7b1d645f3454990ce03c21f0c3e10a9116363ac831d19c915d605b86e9126115be2e588a4857f1ad423582be8a7f1e5c31e41a5a5f2069207fc0ff0a7d153e3e48d5a8a5314a466944e19af6290a26bc80516b1129609a869281471e64051443b89f621aa10fd42b255a080421d858d0ab60cbc37784d7051e07743ba92c500c6560a0ccc5ab0331011e10f804688b31ac44f7425980fa09621d7d27d190d0eae208860682a7054c59843a989c214221cbc13f027a309a188c311209642940b891a28623153c84d817f20090c2656883ab0f961f1400083a9165507e60fc839b072e2c9a0fccae9075e30fa0f9c10d0226141c07287e280971e4c0254049809207cc4e6866500971e643ca87970a5a1f2402541f38092372c4e641ed8ae615d2083c2831cc1012608380491bde1d8c08041c9827e04f4612419f827a252a083c8c70093256c1548049061e05cc7d381551d49012615480cb031a0aa40c881170552049c8048fb71d6602f406b81ed020e207445c813515ae04cc58f8161166201240cf81c883db0aa409a8ad7024e1f74804419f80d207dc0f681f303f2421483b9073217e0c240cf40498bde01242b741c9822e0aa409390091f6e3acc05e80d7026a2b5c012845908aa42ca0cfc24b033e55c4b0d96d103910c3e0658cf484e308349ee40bd811203bc1878271017a1292187c0ef0112055415480cb0616001c0c69227024e2c7c8048311061e41dc641828f127d129618581551b9603bc04482a904e2129456b895b02fa27c40c0900919061eb4a33855105122c7c267875914551296077808902aa202c2f78271006a0aa4401880d094a1f5c80444a581de02241548121004e049c3d695cb163e27a4252881183ee368a406c3d11905202e0c882a8900714e4185810528ce40223eec53d21791f5e0be90bc8f87033cadd437fa9360dfa3d6d48100ca489a3d4c0e30ad10f7e27d83de8f373fc47dc81711f511e3e8d1904102fa3dc23c6c28311011d568c3817d1ecd1526078854903221d544b247899f4a05547514549832215244e683388ecb064419c45498f321e5c2a4475586ca104c6bc80cb0e4333a436ac6d502ee05cc79046d59e5e05f480346ad87aa0f4c1e583d116ba30d4a238bf08a93257c6df433faa2e1ab427d854904d21dc43ca80f10daa1c8435883e703220d5c5bb875506f60cfc48a957300ee5994b05433f8ec60cfc2ae4755940a367a390c6d50d5a03c411f879512be0534390823d03225ae483247219316152236ac6ad27aa03c427d823f0a9209a43b8879503221b5435883e706e20d5c5bb96090ec634ac6bf85c91bbe26ca36acd0f07d91ab698687950ee25b3c35684fb000603c411f854904d206443de86d50e42237c9d2875507da0a2cb5c96132c22197448a851b0f0e43ca3aac6b107ce0d5c5bb89148e431b54078823f0ee21ef40c887952d9e1ab427d854904d21d5435883e706e60d5c5bb8d2a8dab03c411f87710f7a152413486d50e421d561f6828b07791c86b6c86d589f6348c53b8063271e56f43b887bd03221b5435883e705f22ddc970960a8dab348c068938f2b7a03c411f87710f7a06442a4826907da0a2cb5c9613147a0cbc8328f3b02ee336a356c4fb0ec6369232ecc3107d915269c394fd17fe2d5a078c90501e113061738a06891717b42f48a9488af14bc29984fd0b9106160c281050bd210b43e1421187121ab423486d50fca197456092f90f4e2f6c54d86890d962abc3c78a330c260a943908a6707661304a1a845714b2084424585490ede1172390c2132dea21bc9784059aeda01645b346ad8fca2a12078c0f1154d19fe4738a911a8653fc3f38a8c8ccf142c01146258de62ae2210c4210435186e1d38d70837f52e40df460b8bbe5e72275d2fb2bba13ac3a880ab0f26182c654812d01fa1ccc586460babba02ac5ed8d08898f131c32845d9868a29641a2834f14891746b0d95ca8b7b11cc36f44899b6646da226c13f0cfd0f362ef8d82845f0f44082861b0e4218920c1c183089a0f34117866711e62f241a581050a7216f4a3385d92bf6122481e45bd8a721f9c619860f27de2f24082901d091317a49058c12845f060c1e68795090e122411786bd1986174447986f526da5a6430b860b0b7a4f52305c1910c16168a30bc6bd10b61c42305c1910a7253c49f795130e52298c2b385d5222517462e18488845f12242e18183045e16163f3823e89134c7c3c49593076e1d44b688487079a14e4479853103062f6c244818311e617442c287e50c1516162d485848ba32f042d48a528913174408284888ba3053480487e514ca04fc61245858fca3092244c7e51789060e22683cd11e6310c0c18c11178e14e424492f91fb2000c0c885d50c2d12265338bc7020a)) (q (ReplayFast.packedGroup 6 0x28c067821d0322063409a82ab2b5203a403b449d84f205148ce4077819e063409a87c30d665bc403b948f093a06fa2e9ca2b0bc62dd22dbc0a328de4f0c03b96f10e820b6c0a58beb032114be8ce88d904f106fe00381be891b3a0c78781611ec90ea68be903302fa3d92051c21d07525b8c05184d487530874b7180a314be2944a85969307521cd43b8876f070a137c246852f11ee4f72297d2c92a4e57742db84d3088619b4297866d0fca1f7c6209389190914be13c88f9233a0d2c500852e8b6f57740148a0f04f223e4221859b8696157e25c852f8fb632aa246c21d2dc65a4c05185c511ee14943078274875329443dc434dac1a1a6cb09434389ea45f217fc2ff060e0b2c292430989665832038c79500e108ee4da8c6883f3123400141af9be641c431f82548333064429781352b9616dc2cd857303322ed4949834c833316dc2cd8199002206bc26a41998a5e23c411d81f90a5e15cc09a95cb0b6e166c2f38309068605341b983430b0604ec2558629244e0ea419d855f1a2a1cfc6b98c671bce31f45c88c7b0df61d7c5e984f303310d0e1d4895a861300a43de93d51902587cb548857163d08ee0fc852f0af615cc09a95cb0b6e166c2f3823b252600a43dc86972bce4e341a1814d2de25aa45288ad52c3e23e46ce8db4847707e42978573026a572c2db85d304764e3cbb695b32416251cb788a5f0b060c2431a879f0c7a2bdc0be8f750e463a1231ec73f0bd2314a31ac55f1a2a46bc3818de68ba714bc2b981352b9616dc5da834da71a18d211dc52f0bce166c2db85730af607e41a181350476486c255423bade20ea42af823a868704d4ae583430f320e1434886991b8e282410e87b9164a0c240a94343826a572c31a9293122200a43dc8343170a0724af390a52146427c84e84b70be507e62978573026a572c2db859b0bce1d6429a80110e72174c0a6863d2526244401487b90d121a6434b86f528ca19bc1a69227019e098c0fc81528cdf04d4ae588f1077e021c13081b500a918f609a95cb0c69174e297859b0eb200442b981352b9616dc2e98635831a18a606780cb095613545da94c10ca2157c30ac7a50f5d174e3ac85350e7214bc2cd857b0ae604d42db85e7252600a43de96a9000e063413c95fd11f210541a683b10b620d2c58f45b78a5e02ac0c845af8eaa40d21e6c13f079913c61ff90dc89d7005c00e8779106911ee1f983f10dee58f419e82b908f511a66b2884912a611a4a7f8cba88d31f2465e43f98102183215cc28f2b090a9697d8a350fb628ca108c7c701e102f62e380bd157e170402f40bd8b8202f20e5c7cf000105a63ea80f080f705a403d419f8b6e1a120b4c0010fb61b4c52740158d7e005205ec7e101e101ee38b8a4a80bf1f9c078403180621b2c4f340338f0e0002018c0330b5e00c43a887a70d7a4abc34940318062064402f97310179017e5ed848700bd00ce019807b032202f6018959309d6320204fd4ff032101ee019848700625cc45ed805f832257740558d08806700c402f807b2b260e24b348033245a0ff4873403380be01ec01980892b260e24b3487510f4e1af40188a2507fa19bc97290e680f700c4019808900920aa45d1935280bf017c98f814c80bf00cc046906f2e1a067a019c487006200cc1b0805f1d8654246e18de280bf51a477d836100be02ac303405f933e4c7c4af814d1d6500ce2438031108e00cc02f807a813b00c407e801f0a0237aa03dcec32b6a1c0c885405f97b651a4ae680072bba3b5c37f86771e0d00ce24380310f2600cc02f807b1d862734a84809f013a56d4031801720de3d0c9a98175027e043487e83e513ad01ee01894692b9a3b5cb0f84071dd1017e243814500be3b0ca84809d00f6166202fd4691e0900ce24387510f4e1a3c019938d184900ce2c0813f029a0ae2018c7592dd652b43a983b30f4e1af4018821100662ba4605808d054a0724612814d08d100ce3ac87a70d7a236c0b480310eb21e9c35e94ad0ea608440e58af30b522ca40a085812dd60e241d98bdb029a0f2c02f906f2156207c00395dd2b9a174cb2b82790cee421405e90bf080e23e459180332129072e0b48581042200c43ac87a70d7a5bac1c483b30ea652b40a681cb09e21854479829907f22d243a78c4c8c2b23e4b6986150e7d13c60a0808d08d316a415cceb3013e033c83741cb828231dc2d481ca82d3084431e87590f4e1af4a5682dd057205a459492f9173d05a610880310c7a1d643d386bd2dd60e241d98753295a2f6c10982a518c207240a6808d2d3e21c44118169015603bc2348d092bba0aa2234c09f019e1842108c7d304210a9631e94d5015613f46f595dd0c210846a568bdb054a084401887590f4e1af4b7583b305ba11a40a687e51b0e0e5c2d4906f000e5774ae6867713f111a6b9f8a10854b084401887590f4e5bac1d98753054a1f94046838908d218a4b9f8c45027a13c2314c397184e13c61e582130fea18d2234c581027e16a40a68eb31726421215cc7591185084610887530eb21e9c35e88db1ad108463a994ad0e8e00c431e87590f4e1af4b75821105721f9497c8389076605345a5839718c630341ed874f20fe313c22ec29907d9084631e92f90ea600c4b7583b311e64e1c39f87e5179e318c30a8c0c806308443ac87a70d7a5bac1d9863d17b6) (q (ReplayFast.packedGroup 6 0x11342c640f3859a036c38989070a4a490206dc0f301b61474a16860d1ba6183407980db02620b341a8942d0c4e277468987d10dce5a4448582b681b70b3430780db0bfe03c407c95ff070a250c114953681f3183ca1687d10c1e036c2ff80f301e203ec07c82cd06a21d64b4888f5037e043c7038881049a0d3206dc60f01e60b341a8942d091e00f437388f50b92381c95384d905ee036c0c785f903f1063e1668351019a51cc69c925281e70b3492083510eb203cc373969111ea063c1ae94c52c36239436084350e164884339418f859a49041a895ff2c360d72079c2cd060e50b407983850446093446f876681e70b34183924106a250b43ac82112776494ca79961b056e1a8c46680f3049a0334317835d05de12344ee818f0a6a16d4a60865112ae1d9a108c48f04220b3492083510eb21e6427d830884230b3492083510eb21e64247821106121136286860c86130c742924211891e0b34920961103a20c1c1a88211089a1274184421192a6084224ec2cd248204dc3cc835d0a1a1632108c2cd060e50b42a189570421123ea16848d8c1e1f42226c83f17861a042a18956886b0b343ac890b022206d476894ca824b0b341c292532c22049435943678452008a1a9c34910a90d46104883286930d441a9804283b3076402a42df873e0e9c5d442c3ae3231c210cc5cf089a510c8f141f1856a541a0dfc4fb0fc506b634784e682d716d43cb857324ae07b41ef876b0c1105461f687be81eb1ac4271857681ab03543c387831dd9035677387851e05027e40780f4813b049c04f8127026601a406a8e9f1cfa3a9c0bc8ea301760272070c455035a17a498140d582e605c406a40bba64202eca3940d5826601a47758e891dee0384a3980d481c3354c03480bb01ab101c76c40bbaada0a143608ac2813f05bc0bb8ea6813b101c74e4033897612dc7be4031ab9657740c88007031a065c06a809d0066027c2e180308157347c38187d880634bec5ed8031195a0544393409f813e00ce04e80d5031a032caee8007032e10d4ae580ab0176038458a84d51b8a100c20380fd0432139cb9395390ac2454c16f803281fb03f43e487db12362daa07ec0fd0f9e2da40548cae81fb2db40548cb281c3572c21a818d2bba001c0cb80d5013a02ac26a8dc70e262ed4a968403080e06fc1e196e52a0e1b9429584e90c2902ee06580bb080e3a0205dc0cb07fa038405d84071eb50386070855d1e2103860b084071eb102ee06586d1080e0d22055c0cb01563c3c2468f571d0605541de8f2b06e60ffc7b340ab81563bac0bb81811d5a3b7c368855d1db902ae26a8bb513b202ec055952d01c203f47f284910c2903f658f816102c636d48a386d107fe4612070d19502c63f82055c1910bde2c5407080ab232e3f840bb818102c242448c186d122ed038616191491fa206040b091450da2450a055c0351b5602ac1e18ad522f23f7c8be8455024212ec98181eb03e254e489640ab9b8e1c4c11596e32dca541c372852b07fe02ac0bb84bb2622423c368918081573f9c8c381550da2425a04ed5dd0322027407e80e12e6203bc06a818d0196001c0cb84352b9602ac26a8bb50b3a0cec26a8bb501960d9c30d816b0b3e16ac2d4952d18f905ae0b5881f1176342c24787db1b8a32ca247cdc519610d9e2f29087080e425a155d003080e4002055cba3015605dc0b98f1d080e3c6a055c13f055605bc1b385270b6a17047448f9501563e321b3c13f06cd0aae5d182ab06cf13545da85990677153c6ab8cf28557149c2da85c120ae3a9c82880ab8a9e123c633409d8156027212bc6d502fe06040bc8f1682a71de4a3d833a81d34e3c6f840df9e6205f480440d5831a032caee8007032e064421a95cb263a382c2cd80e9162a054cb988ba301fa037c05583670fde0074290802904ae035425588f900ee367425c813f0be64252074c1910c0e170cae5818d2bba001c98e8e0b0cea10d429780cb032e0aac0749731174625240b989f28557572c0c695dd000e4c747058675086a14bc065859b032209e415583612d5212742af459ba63a4c34501455fa63a174c2af8d3b0fde10fc00f93d08abf09e4221855e85570ef46b7868a81d34c747058675150203a41de86d12d52545c08982aa82a7064405595dd031a572c003931d1c1619d40cb8b1502a209e40658191086a15cc0cc8a0304ae147c0a985ad0b3623e22d6d6a90ee600440a6415386ce054c58f895b289e174a04ec5c3013906fe0df91548abb2b540518d6e8947347c2038de0891312247f681631de510d6003835e88471a2458d4153877a35bc0a942ab91b227cc62089fa84bf3d643818f74837f3b3c0b18fd281d326ac2d68161184502560a6843100fa2dba048c7130a5d01de5ba84cf0972324c3ed8c9480bb087403b838505b60b4c3a0872d05f257fca6d85b70146001caee80e900ba1b3404a84350946097c01187fb2bc206fc21186451599017605180cf0b6e489c10e8077070a1cb439a818d026a03a49e788eb0e820b4c16d93d10aba57743cc89cd2bfe243c17c94db0132006c29984290d8e4a3412f87fb24b6508c02e852f0cae133c32885d3259212e46e4809122f2424c0ab8ca681230aac0488783169a449a155cf6f02fa40fa074c21d00ee0e1439680a30f3257fc39a890f019e063409a92d080ef) (ReplayFast.packedGroup 6 0x112a22fd31f25f6117a226c2d701f24c7c59e82d5047e254c00192fb2b7a113422fcd930299113659e80f903224c7c2d181af06724cec1da844b92be33e216bcb3d01f2064497d862705ae56f4a4e80990b46005cae742d781f24c7c59e82d5047e254c0c8849f029a0ed46998b6085ab5b7407c931f05aa58cc16b87e703910b5e98f814d167a064497d80f9222641c4313849f2b7a026400b95cf08950b5697d931f1b262cf40c880f9263e053464e931f072e06242b38b8085271bcc2b141c98baa173c65c4169967a05a207cd6dd039203e411dd31f029a2cf403d818901e2064454d8a670b9e4a1a07cc90d01f1072607c872d263e0724a1f814c839303e439694312dba03e439687350e82117c59e8293076a2cf40c8931f0476093c22682d5136a41c486e910d0e06072216ac23b0cca2cf40c8931f05ae5084297423b967a064411d82d712ca139c16a836288bf1e4c4c742d787e60fc416ad41d05aa0b5c033423ba63e2cf411d444d876a2cf40c887410e5a1b2c98f8793049e4d0c4da850b17a20c741f840f993fa03e2149c33f29fa219a07ccb3d08be5b7459e819101f2141c98f87930ea20d3c3a18775091a0a4c5ba8b772b6e16942f28c3707aa44540a690ff0b8e0ed4247844c85272cf41ab8191263e43a44da86e905260ed49e18519089a2ae4247c3f5242e1b82149c35707e2123c87140f9adba4c7c59e87930ea20d3c1ab8191091a03e4adb90e9136a2d540a585190a5a418a07cc7930ea20d3cb6e8469167a12340c88357263e03e487489b50bca2d540a5829281f32cf40c886cb263e1e4c5ba8b770bca169461b83d5222a526c87f87fb01f1142e59e8191263e26d4278850a8a33087428c452f86c61c5429687d512bd142e98f8b3d032226d487f43138b1e0c4a273c3d107aa20aa272c3f50dbe0fc2269cb1923ce31b2262c191037d12fe2cc85950a16135a0fac1f50435123e24783d507962e2a247c189091d00ce8de80331efe12fc8dc436782060d9c1c344b999de172c29c86250e1222fc4628861105e5104330965500011276bbd8d18891f0f541e58c44891b2cf46384469967a117e26080f0889b1b2c5b083b5043a171cabe434f8ef215120c4d31f03110b0e8749549245a323a0c4cb3d0fce03c459e87e7089a04fc0c882dd03121d443c982c3029a0d3c356869c85870b0c1da8b3d0fce113409f819105ba4bec0c4834f05ce1a4c6368c73163215b44a989b50b76325c1ab8eb8889b2cf40c487e705ce338a161c189167a0b0a0c4cb3d0fce062221ac35716ea43a2215d3292ec64d1a211c05b04f10e761d1839d00f50eae3288d16871714b43e78396870718345da83ab1a250db631d962123150d362f585e508d109de1c783a315d509ce106852484031d8464a85e5196507d600e801704e50086389845f0c9a08045f08df5004207d2139c04f00a509be3cc826f07ea0b4c1c286910d321a8c49884d284df0e0c1c586990d46134a135cbb51b8e1af40384203851608420e2c5ab027e49944c0418babba001c33a405b8fca016a0c4c23f01e1016e3f48003167a1f7c02d40978bbe1db43c5836d0f3a0d3202dc7e50df2135402d938711e6335404b8caf0bd249dc6028c4305465d7a04bc6f909aa016c4798c0504ea4e1c66a931d122209ac39992771886025c30c847d292a5774b138a12812f0b241e884f30bbe050c32a405b8df209d426a8b692712016c657930d263a0a64ad7826b19aa349421a8c0507da519c0e680970846177c817902901a6139204bc9110e6656bc37994950406549c343405b8df209d426a805b0bd2178c66a861904220a2cb6581a480b72da405483d30df24e2426a805b19aa4a9c3768d25012e22743f9827704e6310c0e696cb1809025e37c84d504ea4a9c3768d250152025c5df949f084647d437e88d10e3e3014b658c4280b72da405483d30df24e2426a853900b610d4602818b038a21444168188838b02a41378273085622840e2876f2831062e05483d3112e2274430882f0fe651040c5943904ee000409d8b2b2bfe310a02dcb6907a61b5c37c853909aa0a643b98caf0152016c37688a11a4a1da42268897113a234c3f9864304ee0714621944f07ce0b4c29b444d81521b5c262826f0dfa213446988fc80b71be402d84d4886b1f9461744238df235d430c43df819610c458e43d9980e1f2460243d7953e561c3074211a93e1e5c2b9920b0b6a08440f64351832217e21a6c2c907b213cc47d860b09e61a0a0e7c1cf0e420f5c79940ff81fe40ec81e853b206d0d2679c817721d10bbe0b981771e45098e7b6816f207908463b182108453574ca34801927d22882108c3df0a6107e6375870f113e380c21141bf8bf203c20c7c6990d1235ac1314139826e2772092c54d0c6d048e19089b6817b02f42e440f990f624bc35240f3a8b2230206dcbf50fce2fa45fa80db0b9a53fc5fb40db8fca2fca036c0f300da018c03580db1b8e049409c834924a61fec03680f301b601a4035942d1bea4c74246406d80da03cc247406d859a036c389806d11ea383a036c06d00ca03e448340f3859a036c3898bf901e604c407c80650a221e646e392530eb20c242e240f98086048c70a40f381b62fe41668dc724a61c4c3ac87992482241c09b804301e6569418440f381b6371c929879901e6))))) (q (q (q (ReplayFast.packedGroup 6 0x10aa1dec5dd077911863b892c30cc10e765a880a919110a7e34593a5070d08ae3b9876f0ee249dc330822b007a1cfc14f84930cfe118429687db199508ae3b9877104560a7e5ee87db0be508ae3b8877324ee08ac1e1839d03de0d5c1e8846b22860a7c249c5e70fb62d42235c3c30ba216e2226c799086d101616887a0830b073436e818486db16cc8f2410b9aae11aa00fc01f002e042c451431d8c5a147429080d3019e019418e91610d02147429084ab06d90c76316851d019e148425585110a46034c032831d06db016c30a931d1c2209e43ed844c863b13a434d83ff080a101c2498eef06da351418e95fc8d3713a42028b0681f303e428c468189d2101c1b6438185a60e02249c491092646922edc23f0b6a17042cf931d0d360c542ed866180b609e43ed86808bb7016c13c800f08d2117c2ed813f0bbe260426988c5053220bc33088f88d3709ac1ac469382fa3cf2345c2232779080616182010bc6352a344c24b078504de232813700851a1e2ff80f08d0b122c16484d48d0754741da466787e22b841fa4577998e43da25cc7970cce15da112c225010d017e02f84b8893b017c24e468180be351a1ecc05f07b102f602f80bc8403017c100467980be263230ac05f0c2901de02f80768ceb017c6f4455d80be157222bc05f08ad0b7e02f82de88cf017c233467380be2dea338c05f1a9919be02f92ea8cdb017c33c461b80be186a284c05f0a11199602f8d548cb3017c3b3439580be0e5232bc05f15a9195602f8d6e84eb017c13a464d80be2f2a322c05f1a5918fe02f96c08c7b017c4e1463b80be289a0d3c05f034d18e602f96b88b63017c2d8463580be1b3a314c05f0da10d6e02f835a8c4b017c5a7461980be59b230bc05f2c55182602f8b3a8bfb017c68e43bf80be0efa2f9c05f17bd179e02f8b528bab017c64545cf80be2afa2e6c05f1655172e02f8c788b93017c65745c780be33522e1c05f188516fe02f8d068b77017c67045b780be2a722d6c05f1469169602f8a5a8b43017c534458780be2ad22c2c05f150d15e602f8aba8adf017c65d456780be2fba2b1c05f1a01157e02f8c088a9f017c619454d80be34922a4c05f1809151602f8b688a87017c698453b80be31aa29bc05f193d14c602f8b5a8a5f017c5b6452d80be333228cc05f19b1145602f8c468a17017c69444f180be334226ac05f1801134e02f8caa8987017c5b244c180be32ca254c05f18f9123e02f8d2e891b017c597448b80be30fa235c05f19e511a602f8cea88bf017c69043c380be0f0a22cc05f1779113602f8c748897017c632443580be2c2a1dec05f16050ee602f8b16876f017c57643b580be17221d9c05f07790ebe16d8022872f0b9432c8a4286630cc40a441c780be104c51b87630672273446f81c70ecd0a5614a848b1511071ea5883392b5e1efc37a80b700c6071a1b7c05f258609d21acc05f1ba2172219dd33b29e23392135c77129fa13ec22c826b062b017c65342e798062df2105c6e72e92082cb4540799b8e01e4bcc419f833e130a16bcdaf02ba34f2017c903005d03f602f80fc85ab16ac0c342c380be0cea158c05f15be1f6c56e42a5868a2ada13bc6eb0d7e5e44ba484ab09520ac4ae3426b806215e4bca416ba93e482c0b5423f80be135211dc05f1aa108664be8cb483930cbc08641518dd20a64b9381508313017c3e8414193ea573a07cc05f020a302202fc0f908462cf402f80f90fce1a4a07cc141167a017c2c28b3d05ce072415281410312017c07c931f167a2eac6718b19074608644a9813f21ee28748384219967a03e40a0818917560a9435e805f0f2608f464689750766171c59084d283931f9c0a041c1819e0eba0a0cb3d000619c40e0805f263e50b40e48c4519e205040c8814d2f1107260e0942d03922cf4001805f263e06440a68397193a41b20e4c1c1258653f4a16826b167a2b3ca8c80f9263e0c54a3989c10c71070698f8b3d000607041ac94fd039107062df8b3d00be06440e083a3000643dc07c823b20e2376487f83d3263e523c1dc86bd258608fc1fe8cf116d643a416182191566312c4de87a318f604446c6423b80be03e459e81c10b7e0e8c0c890f707724c7c09f8cf111ea10d20e0c23b00be2cf40c880f9263e00040018b09073e173c09f978921ee37640e092c3165908eea168b3d000603e498f8b0900be03e42d287d5165a53f49618277078a4a4c3b9805f01f24c7c5808b0915d615bc56e414f8e362e9a02fc14f0476053c03d818900be2a442348b3d0ea203c41b792e710cd053e234805f0cfe2cf444180f080bf017c1e28b3d01e20b5c96184c080bf4c7c02f8b3d01e2172c0a790ff054b2cf40c84169854a28a20a7c169263e053c02fca9b167a017a0a7c2d5029e11a218ac0f9167a17f20a7c315167a03c40a1814e862b04ec59e83e70322515c16b86e70c2e17641ab834885af2cf42a442d585aa167c59e896f01e10b5616a84f3167a03c42e58587118a4b6c59e80f101f21f9c53393c914650b562798b3d01e2172c2c388c5105e0b541f38b3d01e219843f38a5885ab2cf418a423f89e243fa07cd6dd167a03e407892fb263e01ec0c48a9b0b4229d423596331156299a07cc0f9263e2cf43c982d5000608fc0c8875112a60b5c226845f18d21c0428a876308265c841db83b51312) (ReplayFast.packedGroup 6 0x1e5415e8271011608f409c42bda4b21c4a151c1050eda22c42a3429b8d2a1a8467d41c1886623ccb9382990dd65d2430a87110d1a07042da82c31082003e007848c838310cc14c86150c761bac3e787c90b9a02344208ecf058605ac0e08730853320ec28a87cf0b8509ee1028cfe84ef1e643cb8805071636ea126c0d301963712037ccfd268601bc625860e845f5c9c11f41d583aa2aca0d2c5c1123a118c30784b10955061e2599114830b1de45b1850701c613ac358880882d30e9c1d1848c801f003c3ed87c91659025e1df86b10785003e14d805902d202dc1e2800f0426025c3ed811b15ea2bac2ef82be812f025c0b4800f24ee1f6c57a8afb1592169c0c38a32812f003c98689110532005415887db0236025c5754169890e003c10987df06d21b9ca7e974900562e9449287490fb6046c0e2816880b315cc02c402b8b8200ac2138277049a12aa007c27b0fc20a8c007818507da02da0c2c00f0546084c0c2801508e1061600a833f032225cc0c2958b282a0dcc15e4185958e0cfc57e801505622be492e81850bd220a4588886115a61bb41178002801f5aa415181a5001d0a8e10982a303220b2447982b085930cfc93b8afd020a0c2c0788ae7077e365415ec4df20210a8e37a92a724ee23cc05382b10fb6046c57582a30bd2482c57d427b8fb62c22136c0151221084e1d386590742084c1d3807b074a005418a87db0dce15fc5194213874e029a0fec107019a0a0c0fe87ed2b09037e5fd82ef01bd06b68378f4302ee44520d2c0b7229e0fb2053c659062a53f433f80b7078a084c2e781ad034a0a640a885a50b5a0b2408280a726161d320d2c659042e0c54a7e867f016e1e5410985cf035a161413685e90b6e06948a78759263a138c2d28587088a0d2c082842d2326107c829426d88de02dc1e2860b0e3e22fc51d886107d61694164892883eb1b043ca81f500e108ae22e80b68427084c1159727062908ae32c80b707da1dcc949831484270c5432c8217016e1f6c0d683910dce53f433f8a33042608ac0cf820b2e922a6ca3984f326b65a6c542422b8fb629d494987db0ee6296499c88710fe24ba454d813d8b6a04f210bc22b01e107360a6861720c906b653387db0b41068e32c96e90629051651685ad0b4e05a209ec3832719046e54885c7028a000c08d805b04f206b405b86e7263a4a4c1e28ccb0eb600543b98c1f17ba0e6c1a0886f109e07345a8813d1912178c0d141cd842e1b740e6831b02fa09ea0d6c11b028a000c66b834d24160e3208dc423023606b405b9293002a1dcc1f641ad828a000c05b83c50dce171c93b83eb183e2f7416488a7034732e42da82f12e7e12fc2bd857d035905163f085c6827b04f493b811b8236335a09ec5c7183e046c66b88f317ba0d044388823027a02dc0a28b010cc25acc1b6873e828b0544007411b8f92171a07fc2d1059e075c2068416816f4db4a5892752a2e56bc961839d0cc102a613684f080b309ac307402f86e601b491840158ee61dc402f80590c1e4fbc014856501520d841fc860d0b3e005447c8579020a19ac234814520390056017805f0ee201641fc83e90f6e0f1405487730ede1d6c3ca80b708d6005451d85a50b5a173c18c8586802b1dbc3b9805f005e0fa43b8805907f21e543db80b708d600545a3860d0c1e4fbc05480ff00da0dcc9608073093e177c225808d086903fe1ab86730a3a0f0c48a40b7805e017c3b8805907f21dcc30793ef07d21dbc05b80ff06ae19ccb0540ff805e1dcc3b8805f00b2183c9f7806d06e6168a05bc9d1016e01947084059877a016203bcdc7057a233202cc11b005e1dcc3b883e90f6e017c054876f0e6a001caee83b927ba078ca338df501761744706821d2bfe110c1c280ff0d1217640d18059079a01da1dec11b005e0fa43db80a90ee61dbc3b883732a4e577470680072bba0ee49ee9467088603fc20185408773026c6fa411b805e1dcc1f480a90ede046ca93839d2bba166a08dc7730ee2519c01783e901521dcc3b7805b073a09e447c8fd9020a003c23484c308be177c0e6834b20524f9c81e402f805e046a1cec05b04f21f6c136c8f90986134c0c2845e805f1dc43b987352b5e49dc14f876f073a016c3998a77005e1f6c9618278805f0d5c9dd9615298a110c26f93e70c12489c0178f3d219a43ec1368624873b1dcc05492770ee2137c961839c85ab2ce452c8be305aa2f5a1cec05b04f223e43ed834b0c125cca02fc27500be4b0a1b7c7db0acd017e1b7800300be02a43b9876f0eb60f141f487db0772158c2b3853106330d2c08281cd079e53ec18c436f80be09d405487730ede0dbc1f487950fc21f9c2a4854d0b9a15140c283cf0b92212c21b88430b9659f4115405f80be0dba115c7e10fce173a02fc22b04ea02a43b9876f07d21f843f385490a9a15140c285c914f2017a115c27501521dcc3b7875b00060dbc1f487db0ac6159c082834b07a214c40c286dd039a14dc18c8a7910c621942dd88d5115e1b0c3c18640815308ac3b880a90cc25c9c1de40a984561dcc3b787710f2a11843db83bd0cc21b04485846b0d92477c274849301522f746658c89073a07347aa8f4f096e3d42054c7710cc21dcc3b787db0be614b42ea834b039a02a47aa8f4b0bc60d5c2b7803d09b113a690688872e0111ae36088e91262)) (q (ReplayFast.packedGroup 6 0x1aec4f686150bfa02343a2865f24160664acb842d075a0ca40e98ee30aca54fc06a40098f3202dc11f972708660f0c16e800f06d6142c11186eb0586523c0048ae124de205c088865b033218dc3628518801302dc16186590a86142c3ae813b0c2a00242b684c101eb061428440b58f3202dc11f87db16d60dacb9394470866349c007813b0cb20f0c05a82c301ea08f408d40f58b561adc05b823f0dd61f6c3c585df038a15b410787490c2a32c496a8d1a816b511c09d82230fb608fc0ea8b990d76185424e85b323ca452c3f540af87b21f6c2af40ad8a2a14bca23855e814b02943f387e10b860f1c2a440a580060dbc3ed83c70a9d0026237850b0db612a42d491e5011a15b435c8821103e58dc448884511aa22ec10a8497093208dc2c584b709f213dc321841b0c420022048ce050ca62302034c6e52e91010e4e685770086237a02fc05f118e35da02fc0430ec61c642bb4043918e0e244e6804312862cdc03e80dd0046052417381d1014618340c3863e8087231c021807d01ba147449081490c1e16442fc838905be03d4036805f18e1010e463804307122734034896b1d52268c83580c50a4e147422785f5134e047429e81c70ad605b445b84b511162ecc277899480d3231c3b189cd02b601ca021c8c70ec6273474d8763139a37040b3901b0a3a4064307807d01ba052c80e90170bee4e3c29385f104e100ee46f80a680734fbc3b98140803700e400d80b500760c9c43b403b8072006c08380b50076249ca32832f11ad00ee01c801b020e0a3c68b4039832a0c3c05a401f8aa24fba00dc039003e06ac01d8039003e4504265813920f2006c08480b5008644fc867806907b6050c4ae40698e7a032c058801707c64f448ee899c8087006c1f9801b0455007e05a801f051e067200fc01b0272042405a8069064e0cd4ac5801f29e2010c46080a503b60242052c0b529e202944f0897f015a2672052c037007200ec0578c2d1322264c36c84f3014902be1ee90ad1946050c4b840ad828625a2021c103015a07ec05a8139003601a4193801f015e235c09395dd0085040e05a81390036007ca788091aae60244065897b2a3502bea7880cd050625ecab9951b012331a4053401f816a040c2a884cb00d20c9c19a801f03fa1fb40dc84ed015e08b404841b9816a01a419381fd0385040e03481fd007646ec05a832723260fec8b34069803600ec03491bb020657242734103807602d4a33910680d302d40349513245204549f7801d13360242034c4c9016a4e4c2a88069003a266c664953b012101a62649393016a4f442b4810d00d2078c14188d6803704e405a801b288e02bc11181b9051e040c1c382db24fe008c21c84dc8373006c01c81ab815a433c67a80b4803702d400d819d061e06520cec32f033a02c400c801708fe079410f8114833b0cbc032806303ba00740e441958072433a00dc139016a00e400d8195219d006e06580b10036005c0ce8366832b02d409c810303e206540d581b911ad07c60ff832703b906e63cc80cd04825ad20d5c139016a00ec88380cb0162198c00b8387033b0b4c9e84195827202d40ca80cb04da09bca2393d105b64efa0cac139007206540dc95f6832b02d409c819528a20e041378323019a10020cac1c704da0fd209cc109027202d2084c19523de11f401d810919ce032c8834109816a06548f7819d0f1a06ac084807d01c6132c27681c3a9c6235a0cec109033a06548f7807d016a038c281847d0f2e00e401d91410996155c27686b105ce089c12283c2835704240ce819523de01f405a80e30a0611f43cb803900761ea49d8831f22820a2c265843909da10bc1738227141a091431881c2833b06548f7976f0169065605a81ab021202d40ca8335064e1e5c0ce89cd03e2160c3c688d683e31e5c1869495014e1cac4bb8c68832b042423e8039016a06542ce8583219d042605a8039021206ac197830f219d042605a803923de04241ba8a9f03730a3c8674109816a58440e881092ede53841b984008357137c3d99494833b1e5c3b1407780ee03346e341999a9608ec26041938bfa12340d58458831f1f3c08d4187833a061a09cc0e328b9022e0758bea80a323240288199027204d40c7823f0cea5e140f89477011606e43e6418f97f208fa028c8c900a2066433a405182721194208820d011609cc028813705e60ba40c788e9032619dc3bb87570d8e098435089ae8333066405b831d0f2a04e415e8209040a21f43dc87250e6a1ccc1838988857b02dc3ca8139026a232402e80a7006206343ac80cf14a21ee43998308833304d4ae58199000e02dc09c8135014e0f9c1d88354833302dc3ca8139026a00c43ac800724360c240c7963082730af4102813506be4f7413d81390c0a0b3c16486a9014e143c0cc42c9826a063406795cb05910b3e15e8205026a0d7c17993dd08661ed409c94ab04f6063406782c98c0a19d411f8659070612bc41b8198857b04e42b995fb063a0af4b5480072c3e0efc17f42bd847e0af4192831d027218144648675041a022c09b805105fe1d64008824d27aa1964328895a857b232405b82bd041a19d215ec139016e0af418e860505921c4c5da813700a24e341268651034634541ff82ea857b04d4af282bd059302dc11f42bd84e61c4a138c2130a7504e609a818904ea) (q (ReplayFast.packedGroup 6 0x8405383b301925dbc9cd96110106245400080bf01b60ccc10240bf87e60fc419783548003029c1d989150042020c0a68a430b262df4402845305b2188c52087850001013e010814d014e0ecc0648a430b261954b138805009e038c10d80bf00b607bc0388be4817f0084b13821b029a029c1d98a430b262df440282bd018e1092027c021029a029c1d980c91486164c32a962716fa2014b0981d104ba013c0f78261017e21fc1f9867b0ee607d2027c3b30042029c32a814d0192584c0e8825d14a230ec521859316fa2014070821907e60fb43b984250cf6013a070c2070fed03260538655076600845d180dd0661031e528825d0dc6245a05fc9cd055d02864e3901a80f3083c9d2405f830a060478c402180b6017c070802108ce19bc0638ddd0361017e01081d300be0ecc2e2405f80f2008407080bf0bf2028448283b30042017c23381cc817f4d7c09b80c90b460c8c19c40798042017c0708467014e0ecc05f80c700f21e540d84079816a016c1ac820104ee01e411540e18042029c07083b311bd03860108ba308ce03841d98cc681c30ecc063c02108ce43da05fc02108ce029c4a182e502be2e8c4e689968043119c0ca82c707660084ae58127009a3cb40b98f1e809b05dc0be90048043119c1d982c72c3e008401a817702fa422c83e900503ee02fc5d18fb1004e047c84f84bb0bf61c0c9818455054a4282010c46707660b1c0ca82b1014e587c7b28f591e5a07dc0b98f1f17463c44013811f02aa031c12f8f751d0a0b242fd80cf24c201347b98f7700421e1c6cd80e0858f119c1638195014e119c1d98f7b02de412c0e0c1270061065602d82b10196029cb0f846707660644003819519ea0d0c05d80db13ee0fcc20381c0858f0ecc85242b1814e06bc3038190854b029c0d7c1350061065623380a7076600c40938310814324142a7405f8f2e029c5b392d3282a56cc1d981c7035e02844e68bb300be06543e041af814e06bc15286390bae0e52152c959035d090e084851b186106c60538cc712b22e8c4e688de81ab07bc107806f0362076c06a4193802a13f4358403d80b600f20c1d4150a11036e33980db0fc22dda06dc0db16ea053e02d805881b7064c2c0805b0ce60ff41a287c90fb61f84057800116ee1e540c18bcf060200fc2e0865b0056036c30986af05aa0d7c163839305620ad412182a5029e28aa16ac3450ce649dc13682d486bf0d146c8413d80b607c202cc13d00b10d56b89805880ef01dc02c406f80de0162126c24d00b107060e08058805700ac02c406980d201621a9c44d00b10d361dc8058868f199c02c41f583ea0162017c02f00b10d0637c85da8677453c02c415182a201620cfc19f00b101e603c80588417082c02c43298df257c20c5c6f903150c7e215805883f307e402c40218042016218dcded00b10c661c18058862b1c4402c407180e2016214bc29700b101b60368058861315d402c403f807e0162180d68b00b100f601e805885ff114402c42fb8a7e0162179c67100b10bc6a608058830f061c02c42ef85f60162175d72700b10ba6257805885cf380402c42e39c16016216fc56100b10b66383805885a337d402c42cf9c120162164cdc500b10b166eb8058857f371c02c42bdadc6016215ad79100b10ace689805884b7096c02c42af999e0162121c24300b10ab65da80588547214c02c4299855e0162149c2b500b10a3e2c48058850718cc02c427b9212016213cc39900b109d63fd805884e72b8402c4271a68e0162130d23d00b10906ba48058836306c402c423f9566016211dc43700b108de41f8058845b29fc02c422b902e0162113c8e900b1087ea538058842b4fd402c4213a6ce0162107d34300b108369cc805884134b0c02c4205a52601620ffc66900b107f6375805883f71ba402c41f18dce01620f7c6c100b1079635f805883c71aec02c41dd855a01620edc2b300b10756385805883a71c4c02c41ab802a4a4c0d541838b02060c0d5826d29fa174c0f781930ce621743c0874b0001060e0c981ab29fa060c0f74193842619ca0c1c0b7078a19cc1f685df057e060a07cc357023607bc3e787db01f2064c81041c985b20eba0e2c3e705a618d20e1c63508b61ac20dcd02f210e05bc7b041ab80b601620a8c26d02a103a6a6a80e8833b0b2c1a94195871215720c3c6e9077500e63ca8038830b05fc349416d86761eaa097c12f04f5059e3ca82928293140420241478f620d320a1c6570cf104de10681368273131c4a941098a360a2202cc2790fb60162054c69f00ae192418b4059821202a402c823e815302a426a84f111b6123c3b996a9016e122c1f589110986134c2f48579071e51c2084c41d0b7d02a618588db0152123a083c5eb29121124413867d058902a613a88f909e2041405b83c5015209b4245868504f2482c23484f30bbe217a054c0b7078a23e4278810509a617a4054876f002a09e422f8685085a1b6c1a5874d0546218c3c188d52c8d02a63dc931d0dea02a2081d0ed1e76060487b40d581c603ac65f8337068e192205ac0810a1102b61718f48814b0b34180400b8012062413a87bb002a1dcc052400987fe0ff405b83cb07aa0f4c1e88299015e02d429780ad016e08fcb93800f06d6142c21982230dd6150c32c83c30eb20024552814703aa002c5cc95090a32) (ReplayFast.packedGroup 6 0x43c6348dcd12a626d435689990b7a0fd44b2410f802200f43b1809901b200b4262810d8256154c08492510c4e511c4bd40d98e4a52fc47f85530c01034639682d3051102663a0873303860044073872b007a00b44e681910ec6000c27d811502820f9c4a98c6901e202f42ff402d83220ce4016804787ce0622016c003008e02f4023803d0322095419c8011005a044c3d9806301320dc46ea80d8813300f4001801102120ed40c88763013100b601e8003008e004408483b503220ce43b184fb005a026604a80992a3a31a2016c03d008e0044084819106721d8c1b88379277e00b419f4099807a000c0088109076a06443b180950a6654746c684a10d4a373409e84e52d750256396875900af02a41c2404783220ce4008803d0ec6000c0d681a7042e125417282a906e2011c27d805d0786025c04194be808f254c9f7813d008d005e02b87590ec6254c4da80830c6e133c9ef8533021a15541da801701fd015e3ac86a903e500f63ca87990022000c133895f1b9e26d425384471b5d004601e80010292000c0c884130b4600440c48795139a016c0f881e51272015c1df863b0aed015e04a8057036a285204ac4ad08421a9201ec003032200440c4944f007a036c1ab960880230ed40084023828615da008c1a70201000e587819108fa1e5c00180950022008c095811301060002001c47d0006025620985a31766016c15640038bf203c423b84830d2e1a3c3cb87630006237c04c8b2500b6089a001c00300460394008879708fa11dc24183bf00021d8c068809525da092c4f1833929020c12068c0992bfa18f204ac5f9055a30f4078402381a2064c0c440118022034400040118006039c3cb801d08fa120c34b86a309021d6425c8c31066a565c05c876480071e5c3b184830902008c001801100020a2c08795cf00d604a404a401180060c3419980d10eb20c4c00840d185f202a602e83c280071e5c3b193b1021a4c5c9e880631a460d4407887290005025623b84830eb2075c18288e108ad00fe02e8096805707942e08795007e07c40cf802b00ba0ad404a8a6f0c220fb4000814d2b9604b40998759048e11b43228ce48057082c180803f016e1e54a39935b023e0adc06880d30c1e00ac2e0891d05d212ac3b7850f0a3e26bc18b81a10151047e01f820b016e51cc9ad83010f2a079413e84752942047c01581a4823f1dbc14040bfa8ce546c07387590b06049cae580bf0f3257fc618861900b60afa05fc127031a0c3cae594672a36039c354858329e2029c05f80c78d521d64181832f053502fe06780bf00b60934156859d0ca102fe64c805b04b60d8a045c6990d4613349de405f80be0614809406f84ae073a02ec08b018e01bc1ab80db00ba08740918137023e032c05f4137843a01bc02e80c701b60d5c0458123061e04dc0bc906306ea49dc1174137843a01bc02e80c701b60d5c0458123061e438a091c123026e438c0c08f38826f2a7cba893d0824716bc0c0817f1e39047e45e90e281d334ac4e6834920c5022e03781ab07ea016c175405d80ba031c045806f0f32036c1ab80e9006204b40938fe7207a048c7b6817b023e461c8be816502c2466c77588eb04a606ac1604123800e273405d81231bc10176063808b00de1e6406d835701d200c4096812700ba40f408f8f6d139a37843148123aa4e02dc117411f82de05ec84b8629230d02fe02d80be81d3031c037835701b643a2045c1ab0cb101be074806f2d52080406396a901160f9403780e9023e0dcc9d28659024a048c1cf81ca82475aa404583e500de047c1b993a50245049630d8201024703f47bd411fad521964074806f01160f94b5480c70f32047c0918031024a10ec3284125858604fc07e8f3282471e6406396a901160f9403780e9023e048c07e8f44824703a4b54806f0401047e4e694651bee080463440e9ad52196408f80c7006203540d785b5025a5774074411f81aa16d430680d48207042c2d585a9095101be06a808b07ca0b4c063805b03f607bc107821303aa01bc0ed8939099e0254403860f024e10ec18f8b8d081d0356b5481888117022c1348103043a54041c482d3070e5aa4063818901aa066414f861f001209a407e82d3053e062408f8f8502d6080208fc19901fa0b4c14f8f3d2c3e577400381af0b063d9c0ef8f81066e54d435587871efa349c216811a81175aa408f822f01150356b548799045e062402d82d3043a0e1c06380d50546563a08fd6a9023e2554297411fad5208ba081d6a90cb1031e1d880c700ba038646495cb025a1aca064c1ef0635031e1d8805b00d9030e3cc94810ec61aca05fc1ef0f320bac18440958af615f4149408b8f921992041c759024a0a22010c9cd18d100060008191004200040418095014e5cc40a683b30caa00c409380bf2de2022c46e40bf891202fc061817d1f46058c75040c39e22058c74240bf9ef205f4824408395260082027c00b0f1d000600083b30042029c32a8805020630ecbb789cd01ba1c32000c3b3004220140538655000228f44e696128003016c000400581060a349cd96128003013c1d980a7004219545be80012c2602fc0e8865521a63aec0618d03024608c486390cb03d20014aa4835707d62f52002c3f307e209a418582a7107a001205fc021014e19541d980012c2607442e24001809e)))) (q (q (ReplayFast.packedGroup 6 0x19b400f90a4801f0044001802b001e008c05b81ab04d6519c02d83ed05d6007c31d803e8047003c01580110006008c09394672b960844016c05b05920802011c011000e00ac9ee800f002e000c037802307e20fd406d8759059a016c0168045042208042a5824d0c5a011a022c04b0089011e16693dd060a1d6402e855b1b1e181c9b186f104521704378840b2e2206dc03084ec801f004400395dd002e000c065830f031a04d4023805b001e2d9c02482010ab65c2c0fd823b09920b4420581e304fd003e008830f118e000c0d48011000e00ac00b89cd07de000c02380492a4a196430a804b001e02ba025c5eb031d003e1e8896707e202ec02e8d7d001e101c0468eac8093051c284810b0bbe1f6c08d40478022231c00b89cd000e577405b931d008602ec171818b150100f600880cb12c6012c023804880570044015830f006e00040e081c50cb100ae01e802b006f000c165875900b60cec0168037033208042f68203008b046c3ed8518806f016c19d802d002e08dc16185e5069e353c0c1402d80b617a42f585df033208dc085402b807a0044001802b0c0a0b2c16e802d0616001c00b85ef139a032c46383ef017627dc0c68305022e016c0e980370a7217a42f585df0332042ca4a828f0e66011419e4037855600dc02689611d163eb47d78fb31f6a0094408404d81ae26e404f8818805700f40168011000e577401580cb13ee258c026804b12a206743f682b8809b0044065818d12c627dc02484a5008f14240a385ab021500ae01e82cb0eb2005c00180df008e00ac5b3834f263a051c09c8102808f0b2c3ac8017008e000a025c5e12c9a0a52023cb67069e1784021c1ab014d00ae06f803d05961d6401680170022000c5b3834f028e00ac081877311e608140c58329129100ae09c935b00b600aa01ec03b007a0f0c0a1803f809a3cb201ec05d000100ee00082d3288e004406580b100fe015a016c011000e01bc1f78337005a000431a953523d500b6008806f07de032c0c6813502a60cdc46380b7002e0b2c67288c10122493c0cd944705221ccc1df802901da09140338650805352541ef4023ad0a3caa00bc0171b9e008c3cb87950e761cbc3cc80112bba001c0148063128a049c099847b0ca100a63ca879907e2000439c95cb031a032c0638d5902fa362200bc04b002d008e00880231c8e373c0ba81711ada0c3c6d340238022008c0bc817702e636641878d62804700446df817f030236241878d58802f1e640534011800600445658695146e1a3449c801700b6090200bc6950d1a005c1a08314802f2b2cade87991bde0b5c05340118006183c00883390b46005c000825501de06ac011800100ba0f0c1728658804700442d183390a1a090a00bc12b0eb2020c14483331669004600180110ae600a2008c02300221d8c014851100ba005c358801500221d8c0018029139a19645b3851d093e0b0c08085ab0a1100a630780028047000c30780110ec6008c0538043077e000420989cd00520fcc02d82f2805300a40f8815105de07bc36440239ba2000a008c0030c1e00442b9800280430d641a98200802f0f0c0114011939a000c00880010042104c039801705f215dc021802d2c32028c11985ad028a0204080402d97660a14066826d04dd00860088001139a005c17c94db038e237c196933b00f60e143488699051a08749de8931028609b403285e10376246200bc0a900010046008860d000500464e680030b6a000c1fc860f0022104c00b81ab005200ec1028773003f0efc17583ec802f142463486588023000c1fc860f0eb20a240a080390666142463481a28007000c008803d0ec6064400f80010eb2008400b89f5005a00fc1da804700aa273446f83bf0116285c5db88f309fe233c10d81668117373419f4055800600fc1da80170042007c00087590322004401e87630672015427d936313fe1a0c32e847901fd0156000875913ea06cc3b18bb702da0efc322824700a9011e01f802d003e00043ac803d0022005c4fa802103221d8c0018047067206cc045832d02da254c31e8c6881170ed4000875909f64d8c4ff823d0d06363407f822507ed011e001803f076a00b400b8021003e00043ac8191002200f43b189cd18d2254c4da84fb26c627fc2ac84a101fe01fc506403f805a007c0008759007a004400b89f5004206443b183970552273419c81b325a218f2016c01f014d005e0108191002200f43b194bf037e00b43998021003e00043ac8191002200f43b180030d06193c6348017147e04a40f380e8805b004401683330042007c0c8803d0ec6000c4e680a705520f241da849b094221fa016c01f014e00f40c88339139a00b439987350042007c000875900221d8c00182a907920ed46e683e1067e488415080b2805b007c0c88011007a1d8c00187790ee6029c4a98c688043007c00087590322004401e8763000604ac1448083014e2cd401c833312a6008419c401f807a004401680d9008e00fc0688289003e070c04a828d011500fe008803d0ec600b44e68191007e0aa4343403f802200f406c8047021200fa023c2d3008e070a01fc03d00221d8c0168003139a064401f8dcd017900fe06c8099007a00b44e6819100221d8c078803f11bd036604c803d005a27340c880110ec6000c392801501b20ed408683c90942) (ReplayFast.packedGroup 6 0xdac0fe83c305a21d64464829902a6493c19b812d08821ccc3c680f304e2078c11f8d8d090900260a796a92a4e174416482bf005a03f4a8080091f0900c616988050382160c3ac834e80530174001805d003100963cc8777130a07643824019804a0032001c18900b6000c00c402781065642011d74102fe0282000c1910046009c000802905a62a7c16d804f0057053ca2e402980024e9c9e185d0804f06440708025829e0532011c0d3244e18b401186b32482339439a89e505c1008e00080d319ea489c0e883a900ba036c21985d0803f07940fd84731002083200ec12d2b9500261c480088027278c48381d28017002c02d801d002a07f400683d70586004c402814d05d6007c01182010a12179411d8b630c2a040c06e91e51042224424c84190351008e02d8015003e088c16181fd004615b42cf8615004a08ac0cc402587a2005447688c50fe221e448993190a8612340b4834b0ada1024254829d0481008e02d80150586008c012848d0ada12a418c8272804b1f3c08381ed0235002e006814d08660e24111836b07ca23cc0c4865900b60b0c00581fd004a009c07a8200804f0174479848d03fa0dac1f2800d027615b487f84a9000e57741a693b4804b002c02d800d029a017494a880502761f3c2f287370b9a15b4aee864d03ca09041158259087e00cc2e4402380b60b0c13c86150ada007e24687cf0b99007600b805b002900660c88011829a004200bc0af0f9e0f6200ac1ab00060534006400580be54a2001c059040a08243b880150ee61c9427e81f10f2a005c00281130006165c9c68d970d1e037426b400387da000427180030322164c11685b10c76584c61d828510fe0b9c3234005802e081400a877304120fb402c938f0e4a13f43ca806b003200042718003032203ec2c98533045a10a42d8863b03c600140384019840a005439284fd0442165a00bc059040a08243b78771002a1dcc39a872509fa07c43ca95190072189c26d801702620064a738597271a14d456d82b30a56582c18280da803300040019241060a164c12285b0802f13f44ee82b30b2a1474000801f2481003e8be917302fe40ca006c05b0007006400880072bba0034007817302ee000c00b95cb055a00942cc8012802f049c09680df1e12056400d40038032008c006800f02e605dc00b80110006572c093812d00de3c2401b8275046a02740aa801a8007000c00c80230022001caee800d004a009c037801d017d009e00895dd000e00940e982bf055a0064006802700d207fc0649469010e00a41fa80f700a6004a014c019004600dc00740278022577400380190046003c168803704e9009698e82e28033004400395dd003202dc98e80bb05c5006600680230006006400ec203002500660088017139a0034065818d013a0fbc463830f0046001caee800f02e6007401e826500521344182858f00320bec17f8691077e186405d8659011e05542038f9e803327340bc8173052a5194b70878903fa08b400c80bb059e06f2011c001001a003c0b98177002e0044b0f805d00460f0c0a1830f0076036c27a40238002001cb0f805d0786050c78f94db1eca1d8c0e081bb1e2202b403d401d8bc2051c09f810a8027196409f82c2801f008c0098011001e049cae580170ec65774003830f032e006c9aa80ab03560b2400e944701f900761878007024e572ca3393d107ea007407280e704460d5402e838503c21dd404b4023814e004400780170ec6004caee8127000e065c3d695cb0945004e008800f061e008c008800f024e005c3b1800d002605d490d8c988027008c00b800f0ec60044093921b26a9003e009800f004702dc32c4013801a003c00b806f139a004c0088155118e1e6a009cea702e23bda007c00d002e00440078013139a032c0c6809d02b6006a009c00f001a004400d815702b6004a007c00f0035004e00983c10049003e0118011000e57740068017001e004c06783c1032e489c012826302b2037c475802b209609240138407037100ae47580cf02de3dec12484071ec2009e143824f2c35003e0118011000e003400b808902aa003c012812d2b9600c40dc8759080e098c17b82f505da14a4a4340259e2a05bc7d440238022001c00b89cd118e0fbc05d84a30037010c32c400f801a005c4ad815d0ec6037a006c01100065774003800f0046003485d8605082a42f485a8eb50922016c30a831905d1003600780170036003485a80c1018a3ccc4e68eb48037003c22a90b4801b009c2b28011001e009400d80072bba005c00185ef005604b43b188c7031a00d4805806f0ff24c243fe800d0a7204148578cdf2c3e0d740978ac505ba1d64294832520ea41e49528839012500ae0138011001e009400d80030bde3ee401593090ae222cc4078035024e04cc8059097023207dc12882dd12d2421c34490a4806b003c00880072b96063484380cb03ee07ac84b907906ba0c84193806e8057003c7dc85650022008c00395dd00062d9c01595cb031a065c85a80cb1d6a3ccc67c86070cb2016c3bf877d05860d742e08161049a18540cc80fd0c3a023425e825b05d60f941db871d091900ae2b2813319f1009e0078017024204747dc87632015009601380251f720f0475a401b806a006c7994023816e06ac007931d0022001caee805b067607c41a693dd19f2)) (q (ReplayFast.packedGroup 5 0x38400081dd0285002e0c88003001a002c00b805d00321acc1bb805b059a004c182800f01a6253c3ac95cb026a053c02d81fd000601743cc800d2b1e06f40f182150d4a075429581110a650066007800d0786050c000400f8012003454f800300ba003c001805d004a016c0e98017001600341668305003208e400ec14f291d0066005801700060b3418287590032016c00a82bf0012078c0db8215041e1dec15d83aa8033001c02d802503a6005c0058009001a2a7c001814f2b1e017400782cd060a06f431781a8802f002c004800300b6587c166801327b9004600495fa8017003409694e101ba002454f805b003a064400395dd002a053c9ee814b252a0214178801f0755000e00c8002800b0624006805b0012002c307814f0a3a00441eb948f252a01740118005002e01f40a581c901d6003c3ac806d00261ac4292835b037a078c10a92a10ef60084020400f80120f0c1ab80db0286003a011c00b029e0034402860f0a3a016c00493d5004627340e88aff055a02d41a383588047053c008805b00da002402e800d07ae050cb09400b801a002c06e802b0046002c00483650009008e00483f10016003402d802f0262183a005c019001a002402e800b2bfa0bf427093b30045002e00c802709c20034005807d00460034071814f0295009e00c805d004e1acc00685b100124b7417e806325c20012013c00906ae036c1e1814321c1009602d82090311007e2b984fb1201002600f8009005203541df401f8012062400494ab00050026004800c8017180c521400980b6053ca47929500325aa41698805005200241b983e50016007c00395dd0656549c2e882c9004a1d64061802d0a4e0d3c2e0843d004d00b63ac80290ba2074c16482ad162a5774003858d24820c1c3999227037a18ac2898283058a4fac28280278ca2066407e861500ea34dc7ca402580b60064b54800907ca007ca9380290ba20b240038373029e523cb0f9731028606ec092802d1232072a00fc00b003200241f2837300b6053cb5488050052183c036851d028600949d292dd003e255c1ac80b4804b016c0a780192d52584c0718a1f29be255c13882008017183400c800906e6181c0d78051063a3392004c05b029e523c00c80090c1a001caee800b0c0e04d404d805129c2096c0ef400b900a070401386068013053c00c82d3100a00a4004860f0016009c07183c306fd002e004860f0032016c014800500fa002c05c888117aa01dc03c81fb030e0194a8082df004a0b42005c14f0012001403e814b01d600a400c880508660f0c31b80810015002600c805b005200c458a95dd000e053c94a80090866) (q (ReplayFast.packedGroup 2 0x2402d801505d60fd2003c143000e00340058003001200441b98a9f01b60ea2003c00d0016000c0c8800100b6002413a800f02865cc400a80112bba001c1b98a9f0862053c15684e5252a074c167821f0352036c16180f90bbe45f2007c00d0322001c00e81ba8003000c006800b0012016c00a83f506e6) (ReplayFast.packedGroup 1 0x6c02d8001002a0012000c0030f32003402d800900160dcc1bd837d002200541fa8001001e001c3ac86b3014a231c0fc82970c96145c13d400f8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34320 : (runProg 6 (evenMask 217) (s34320,get4 s34320 0) p34320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34320 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7176,(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),(R Z4698 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1617 32),Z5504,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2468 64),Z6370,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,Z7335,(R u65 Z214 65)⟩,⟨Z1160,(R Z4854 u78 78),Z1160,Z1160⟩,⟨(R u117 Z1914 117),Z5718,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3873,(R Z7459 u16 16),(R u15 Z500 15)⟩,⟨Z1336,(R Z5162 u124 124),Z1336,Z1336⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5845,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2878,Z6874,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z725 15),Z4314,Z7697,(R u15 Z725 15)⟩,⟨Z1496,Z5331,Z1496,Z1496⟩,⟨Z2295,(R Z6146 u104 104),Z2295,Z2295⟩,⟨(R u64 Z3065 64),Z7004,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3455,Z7204,(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4731,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z1743 106),Z5557,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2576,Z6466,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3690,Z7357,Z281⟩,⟨Z1186,(R Z4884 u78 78),Z1186,Z1186⟩,⟨Z1967,Z5737,Z1967,Z1967⟩,⟨(R u117 Z2750 117),Z6754,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3994 u78 78),Z7512,(R u4 Z561 4)⟩,⟨Z1372,Z5182,Z1372,Z1372⟩,⟨(R u106 Z2177 106),Z5864,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),Z6908,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4498,(R Z7735 u104 104),(R u65 Z851 65)⟩,⟨(R u32 Z1513 32),(R Z5394 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2350,Z6214,Z2350,Z2350⟩,⟨Z3183,Z7042,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z7248,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R Z4782 u78 78),Z1104,Z1104⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨Z2635,Z6562,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3738,(R Z7398 u16 16),(R u4 Z341 4)⟩,⟨(R Z1234 u96 96),(R (R Z4902 u78 78) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1998,(R Z5799 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2783 117),(R Z6788 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z609,(R Z4048 u78 78),(R Z7615 u111 111),Z609⟩,⟨Z1393,Z5231,Z1393,Z1393⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R Z6941 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z915,(R Z4544 u124 124),(R Z7797 u104 104),Z915⟩,⟨(R Z1551 u78 78),Z5423,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u106 Z2385 106),Z6262,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3263 u111 111),(R Z7072 u16 16),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3575,(R Z7295 u16 16),(R u68 Z167 68)⟩,⟨Z1125,(R Z4817 u78 78),Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5683,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z6647,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R Z7434 u16 16),(R u65 Z422 65)⟩,⟨Z1300,Z5101,Z1300,Z1300⟩,⟨Z2039,Z5821,Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z6831,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z669,Z4238,Z7662,Z669⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R Z2240 u111 111),Z6066,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3003 57),(R Z6979 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z967,Z4647,Z967,Z967⟩,⟨(R u15 Z1572 15),Z5484,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2415,(R Z6316 u16 16),Z2415,Z2415⟩,⟨(R u64 (R u32 Z3280 32) 64),(R Z7122 u104 104),(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7184,(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4710 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5508,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6406,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨Z228,Z3645,Z7341,Z228⟩,⟨Z1165,(R Z4858 u78 78),Z1165,Z1165⟩,⟨Z1925,(R Z5722 u124 124),Z1925,Z1925⟩,⟨(R u117 Z2737 117),(R Z6728 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z529,Z3878,(R (R Z7474 u16 16) u104 104),Z529⟩,⟨Z1340,(R Z5169 u124 124),Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z5849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2898,Z6884,Z2898,Z2898⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4358 u124 124),(R Z7706 u104 104),(R (R u15 Z730 15) u16 16)⟩,⟨Z1500,Z5338,Z1500,Z1500⟩,⟨Z2319,Z6172,Z2319,Z2319⟩,⟨Z3076,(R Z7010 u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3463,(R Z7224 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4756 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1761,Z5564,Z1761,Z1761⟩,⟨Z2598,Z6494,Z2598,Z2598⟩⟩,⟨⟨(R u15 Z301 15),Z3696,(R Z7364 u104 104),(R u15 Z301 15)⟩,⟨Z1209,(R Z4888 u78 78),Z1209,Z1209⟩,⟨(R Z1971 u104 104),(R Z5747 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2754 53),(R Z6764 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4018 u78 78),Z7568,(R u68 Z580 68)⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨(R u106 Z2181 106),Z5868,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2932 121),Z6920,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z879,(R Z4504 u124 124),Z7749,Z879⟩,⟨Z1517,Z5401,Z1517,Z1517⟩,⟨Z2357,Z6226,Z2357,Z2357⟩,⟨(R Z3206 u128 128),(R Z7050 u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3536,Z7253,(R u4 Z154 4)⟩,⟨Z1110,(R Z4792 u78 78),Z1110,Z1110⟩,⟨(R u4 Z1822 4),Z5655,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,Z6594,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z361 68),Z3763,(R Z7411 u16 16),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5070 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2016,Z5805,Z2016,Z2016⟩,⟨(R u117 Z2787 117),Z6795,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4162,(R Z7640 u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1398,Z5254,Z1398,Z1398⟩,⟨Z2215,Z5998,Z2215,Z2215⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z926,Z4552,(R Z7812 u111 111),Z926⟩,⟨(R u32 Z1555 32),Z5429,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2398 u78 78),Z6278,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z7078 u16 16),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3589,(R Z7299 u16 16),(R u68 Z171 68)⟩,⟨Z1129,(R Z4824 u78 78),Z1129,Z1129⟩,⟨(R u53 Z1874 53),(R Z5690 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,(R (R Z6664 u104 104) u111 111),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R (R Z7441 u16 16) u111 111),(R u65 Z430 65)⟩,⟨Z1315,Z5111,Z1315,Z1315⟩,⟨Z2053,(R Z5832 u124 124),Z2053,Z2053⟩,⟨(R u117 Z2835 117),Z6835,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z673 u16 16),Z4252,(R Z7674 u104 104),(R Z673 u16 16)⟩,⟨Z1471,(R Z5310 u124 124),Z1471,Z1471⟩,⟨Z2249,Z6082,Z2249,Z2249⟩,⟨(R u57 Z3013 57),Z6985,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4664 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1594,Z5488,Z1594,Z1594⟩,⟨(R u15 Z2419 15),(R (R Z6328 u16 16) u104 104),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7126,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7192 u16 16),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4718,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1698 65),(R Z5539 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6422,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z250,Z3675,(R Z7347 u104 104),Z250⟩,⟨Z1174,(R (R Z4873 u78 78) u124 124),Z1174,Z1174⟩,⟨Z1939,Z5728,Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6736,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z543,Z3884,(R Z7479 u16 16),Z543⟩,⟨Z1349,Z5173,Z1349,Z1349⟩,⟨(R u106 Z2166 106),Z5855,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6891,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4387,Z7714,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1504 32),Z5362,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2328,Z6186,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7019 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,Z7236,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z4764 u78 78),Z1088,Z1088⟩,⟨Z1788,(R Z5569 u124 124),Z1788,Z1788⟩,⟨Z2604,(R Z6510 u104 104),Z2604,Z2604⟩⟩,⟨⟨(R Z328 u79 79),Z3724,Z7381,(R Z328 u79 79)⟩,⟨Z1218,(R Z4894 u78 78),Z1218,Z1218⟩,⟨Z1975,(R Z5751 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6770,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4035 u78 78),(R Z7582 u104 104),(R u68 Z587 68)⟩,⟨Z1385,Z5193,Z1385,Z1385⟩,⟨(R u106 Z2185 106),(R Z5872 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2936 121),Z6928,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z888,Z4512,(R Z7757 u104 104),Z888⟩,⟨Z1531,Z5410,Z1531,Z1531⟩,⟨Z2364,Z6238,Z2364,Z2364⟩,⟨Z3211,Z7058,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3542,(R Z7269 u111 111),(R u4 Z158 4)⟩,⟨Z1117,(R Z4798 u78 78),Z1117,Z1117⟩,⟨(R u4 Z1833 4),Z5661,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6614,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3786,(R Z7423 u16 16),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5084,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2026 u104 104),Z5812,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2807 53),Z6820,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4178 u124 124),(R Z7646 u104 104),(R Z650 u78 78)⟩,⟨Z1422,(R Z5282 u124 124),Z1422,Z1422⟩,⟨Z2224,(R Z6018 u111 111),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6965 u104 104),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z941,(R Z4612 u124 124),(R (R Z7837 u104 104) u111 111),Z941⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5452,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2406,Z6286,Z2406,Z2406⟩,⟨(R u64 Z3272 64),Z7107,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3595,(R (R Z7304 u16 16) u111 111),(R u1 Z176 1)⟩,⟨Z1146,(R Z4842 u78 78),Z1146,Z1146⟩,⟨(R u53 Z1887 53),Z5700,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2715,(R Z6680 u111 111),Z2715,Z2715⟩⟩,⟨⟨Z461,Z3840,(R (R Z7447 u16 16) u104 104),Z461⟩,⟨Z1320,Z5131,Z1320,Z1320⟩,⟨Z2083,(R Z5836 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2845 117),Z6844,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4283,(R Z7685 u111 111),(R u15 Z717 15)⟩,⟨Z1475,Z5316,Z1475,Z1475⟩,⟨(R Z2268 u42 42),Z6106,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3037 121),Z6992,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4678,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5493,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2455,(R (R Z6338 u16 16) u111 111),Z2455,Z2455⟩,⟨Z3337,(R Z7142 u111 111),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3424,(R Z7197 u16 16),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R Z4726 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3684,Z7351,(R Z276 u78 78)⟩,⟨Z1179,(R Z4879 u78 78),Z1179,Z1179⟩,⟨Z1949,Z5733,Z1949,Z1949⟩,⟨(R u117 Z2745 117),(R Z6745 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3984 u78 78),(R (R Z7486 u16 16) u111 111),(R u4 Z548 4)⟩,⟨Z1366,Z5177,Z1366,Z1366⟩,⟨(R u106 Z2173 106),(R Z5860 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2918 57),(R Z6902 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R Z7724 u111 111),(R u1 Z814 1)⟩,⟨Z1509,Z5382,Z1509,Z1509⟩,⟨(R Z2345 u111 111),Z6200,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7031 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R Z7242 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R Z4773 u78 78),Z1098,Z1098⟩,⟨Z1802,(R Z5578 u124 124),Z1802,Z1802⟩,⟨Z2611,Z6538,Z2611,Z2611⟩⟩,⟨⟨(R Z333 u79 79),Z3732,Z7388,(R Z333 u79 79)⟩,⟨(R Z1230 u96 96),(R (R Z4898 u78 78) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1984,(R Z5793 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2763 53),(R Z6782 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z595,(R (R Z4039 u78 78) u124 124),(R Z7594 u111 111),Z595⟩,⟨Z1389,(R Z5219 u124 124),Z1389,Z1389⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z6935 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z908,Z4526,(R Z7776 u104 104),Z908⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5415 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2377,Z6254,Z2377,Z2377⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7065 u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3566,(R Z7281 u104 104),(R u68 Z163 68)⟩,⟨Z1121,(R (R Z4810 u78 78) u124 124),Z1121,Z1121⟩,⟨(R u4 Z1838 4),(R Z5677 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z6634,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z3792,(R (R Z7428 u16 16) u104 104),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5095,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R Z6826 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z659,Z4206,Z7650,Z659⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5295 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2236 u111 111),Z6040,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6972,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z958,Z4620,(R Z7849 u111 111),Z958⟩,⟨(R u15 Z1565 15),Z5462,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2411 15),(R Z6306 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3276 64),Z7114,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3619,(R Z7329 u111 111),(R u65 Z207 65)⟩,⟨Z1154,(R Z4850 u78 78),Z1154,Z1154⟩,⟨(R u117 Z1907 117),(R Z5705 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6694,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3860,(R Z7451 u16 16),(R u106 Z476 106)⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨(R u57 Z2102 57),(R Z5840 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,(R Z6860 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z721 15),(R Z4304 u124 124),Z7692,(R u15 Z721 15)⟩,⟨Z1484,(R Z5324 u124 124),Z1484,Z1484⟩,⟨Z2275,Z6130,Z2275,Z2275⟩,⟨(R u121 Z3041 121),Z6997,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5498,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2460 64),Z6354,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7177,(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z4702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5505,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2471 64),(R Z6390 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3639,(R Z7337 u104 104),(R u65 Z218 65)⟩,⟨Z1161,(R Z4855 u78 78),Z1161,Z1161⟩,⟨(R u117 Z1917 117),Z5719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6720,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z506 15),Z3875,(R (R Z7462 u16 16) u104 104),(R u15 Z506 15)⟩,⟨Z1337,Z5163,Z1337,Z1337⟩,⟨(R u121 Z2121 121),Z5846,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2879 64),Z6876,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4342,(R Z7699 u104 104),(R (R u15 Z726 15) u16 16)⟩,⟨Z1497,Z5333,Z1497,Z1497⟩,⟨Z2299,Z6150,Z2299,Z2299⟩,⟨(R u64 Z3069 64),Z7005,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7212 u111 111),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1744,Z5559,Z1744,Z1744⟩,⟨Z2581,(R Z6470 u104 104),Z2581,Z2581⟩⟩,⟨⟨(R u15 Z289 15),Z3691,Z7358,(R u15 Z289 15)⟩,⟨(R u32 Z1191 32),(R Z4885 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6755,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3996 u78 78),(R Z7528 u111 111),(R u4 Z566 4)⟩,⟨Z1373,Z5183,Z1373,Z1373⟩,⟨(R u106 Z2178 106),Z5865,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6913,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z859,Z4499,(R Z7738 u111 111),Z859⟩,⟨(R u32 Z1514 32),Z5397,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2351,Z6218,Z2351,Z2351⟩,⟨Z3203,Z7043,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3528,Z7250,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z4783 u78 78),Z1105,Z1105⟩,⟨Z1816,(R Z5584 u124 124),Z1816,Z1816⟩,⟨Z2639,Z6570,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3739,(R Z7399 u16 16),(R u4 Z346 4)⟩,⟨Z1235,(R Z4903 u78 78),Z1235,Z1235⟩,⟨Z2001,Z5800,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R Z6789 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4122,Z7633,(R u15 Z615 15)⟩,⟨Z1394,(R Z5232 u124 124),Z1394,Z1394⟩,⟨Z2210,Z5990,Z2210,Z2210⟩,⟨(R u121 Z2945 121),(R Z6942 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z916,Z4546,(R Z7800 u111 111),Z916⟩,⟨(R (R Z1552 u78 78) u96 96),Z5424,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u106 Z2386 106),Z6266,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u64 Z3265 64),(R Z7073 u16 16),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3577,(R Z7296 u16 16),(R u68 Z168 68)⟩,⟨Z1126,(R Z4819 u78 78),Z1126,Z1126⟩,⟨(R u68 Z1860 68),(R Z5684 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,(R Z6654 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R Z7435 u16 16),(R u65 Z424 65)⟩,⟨Z1302,Z5106,Z1302,Z1302⟩,⟨Z2044,Z5822,Z2044,Z2044⟩,⟨(R u53 Z2822 53),Z6832,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z670,(R Z4242 u124 124),Z7663,Z670⟩,⟨Z1450,(R Z5307 u124 124),Z1450,Z1450⟩,⟨(R Z2241 u111 111),Z6068,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),Z6980,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z968,Z4648,Z968,Z968⟩,⟨(R u15 Z1573 15),(R Z5485 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2416 15),(R Z6318 u16 16),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3281 64),Z7123,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7185 u111 111),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z4711 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u1 Z1663 1),Z5528,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6410,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z242,Z3647,Z7343,Z242⟩,⟨Z1167,(R Z4868 u78 78),Z1167,Z1167⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z6732,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z535,Z3879,(R (R Z7475 u16 16) u104 104),Z535⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z5850 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6886 u16 16),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4362,Z7708,(R u15 Z731 15)⟩,⟨(R u32 Z1501 32),Z5339,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2320,(R Z6174 u16 16),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7012,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3464,Z7228,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z4757 u78 78),Z1076,Z1076⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨Z2599,Z6498,Z2599,Z2599⟩⟩,⟨⟨Z304,Z3719,Z7366,Z304⟩,⟨Z1211,(R Z4889 u78 78),Z1211,Z1211⟩,⟨(R Z1972 u104 104),Z5748,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2756 53),Z6767,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4028 u78 78),Z7574,(R u68 Z581 68)⟩,⟨Z1377,(R Z5190 u124 124),Z1377,Z1377⟩,⟨(R u106 Z2182 106),(R Z5869 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2933 121),Z6921,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z882,Z4506,(R Z7751 u111 111),Z882⟩,⟨Z1518,Z5402,Z1518,Z1518⟩,⟨Z2358,(R Z6233 u16 16),Z2358,Z2358⟩,⟨(R Z3207 u128 128),(R Z7053 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3538,(R Z7254 u111 111),(R u4 Z155 4)⟩,⟨Z1113,(R Z4795 u78 78),Z1113,Z1113⟩,⟨(R u4 Z1825 4),Z5656,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z6602,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z365 68),Z3775,(R Z7413 u16 16),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),Z5071,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2022,(R Z5808 u124 124),Z2022,Z2022⟩,⟨(R u117 Z2788 117),Z6802,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4166,Z7643,(R (R Z647 u78 78) u79 79)⟩,⟨(R u32 Z1401 32),(R Z5255 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z6960,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z930,Z4596,(R Z7819 u104 104),Z930⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5430,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2402,Z6280,Z2402,Z2402⟩,⟨(R u64 Z3269 64),(R (R Z7079 u16 16) u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3591,(R (R Z7301 u16 16) u104 104),(R u68 Z172 68)⟩,⟨Z1134,(R Z4825 u78 78),Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z5691,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,(R Z6666 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R Z7442 u16 16),(R u65 Z431 65)⟩,⟨Z1316,(R Z5112 u124 124),Z1316,Z1316⟩,⟨Z2054,Z5833,Z2054,Z2054⟩,⟨(R u117 Z2836 117),(R Z6836 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z675 u16 16),Z4254,(R (R Z7675 u104 104) u111 111),(R Z675 u16 16)⟩,⟨Z1472,(R Z5311 u124 124),Z1472,Z1472⟩,⟨(R Z2264 u42 42),(R Z6090 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3014 57),(R Z6986 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4666,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1597,Z5490,Z1597,Z1597⟩,⟨(R u15 Z2420 15),(R Z6330 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7193 u16 16),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z4720,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6426 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3677,Z7348,Z251⟩,⟨Z1175,(R Z4874 u78 78),Z1175,Z1175⟩,⟨Z1942,(R Z5729 u124 124),Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z6737,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3885,(R (R Z7480 u16 16) u111 111),(R Z544 u79 79)⟩,⟨Z1358,Z5174,Z1358,Z1358⟩,⟨(R u106 Z2167 106),Z5856,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6897,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4391,(R Z7715 u111 111),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1505,Z5369,Z1505,Z1505⟩,⟨Z2330,Z6190,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7023 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7238,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z4765 u78 78) u124 124),Z1090,Z1090⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨Z2607,Z6514,Z2607,Z2607⟩⟩,⟨⟨(R Z329 u79 79),Z3726,(R Z7384 u104 104),(R Z329 u79 79)⟩,⟨Z1221,(R (R Z4895 u78 78) u124 124),Z1221,Z1221⟩,⟨(R Z1976 u104 104),Z5752,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2760 53),Z6775,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4036 u78 78),Z7583,(R u68 Z589 68)⟩,⟨Z1386,(R Z5205 u124 124),Z1386,Z1386⟩,⟨(R u106 Z2186 106),Z5954,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2937 121),(R Z6929 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z890,Z4518,(R Z7760 u111 111),Z890⟩,⟨Z1533,(R Z5412 u124 124),Z1533,Z1533⟩,⟨Z2368,Z6242,Z2368,Z2368⟩,⟨(R u64 Z3221 64),(R Z7062 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3543,(R Z7275 u111 111),(R u68 Z160 68)⟩,⟨Z1118,(R Z4799 u78 78),Z1118,Z1118⟩,⟨(R u4 Z1834 4),Z5662,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z6618 u111 111),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z377 68),Z3787,(R Z7424 u16 16),(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R Z5085 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5813,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2808 53),Z6821,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4182,Z7647,(R Z651 u79 79)⟩,⟨Z1423,Z5283,Z1423,Z1423⟩,⟨Z2225,(R Z6020 u111 111),Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6967,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z948,Z4614,(R Z7838 u104 104),Z948⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5453,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2407,(R Z6294 u16 16),Z2407,Z2407⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7108,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3596,Z7316,(R u1 Z180 1)⟩,⟨Z1150,(R Z4845 u78 78),Z1150,Z1150⟩,⟨(R u117 Z1900 117),(R Z5702 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2716 u124 124),Z6682,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z462 u42 42),Z3841,(R Z7448 u16 16),(R Z462 u42 42)⟩,⟨Z1325,Z5134,Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z5837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),(R Z6845 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4286,Z7688,(R u15 Z718 15)⟩,⟨Z1476,Z5318,Z1476,Z1476⟩,⟨(R u106 Z2269 106),(R Z6110 u16 16),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3038 121),Z6994,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4679,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5495,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2456,(R (R Z6340 u16 16) u111 111),Z2456,Z2456⟩,⟨Z3339,(R Z7159 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3427,(R Z7198 u16 16),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4728 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1734 u42 42),Z5553,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6456,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3686,Z7353,Z277⟩,⟨Z1181,(R (R Z4880 u78 78) u124 124),Z1181,Z1181⟩,⟨Z1955,Z5734,Z1955,Z1955⟩,⟨(R u117 Z2747 117),(R Z6749 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3986 u78 78),Z7490,(R u4 Z554 4)⟩,⟨Z1367,Z5179,Z1367,Z1367⟩,⟨(R u106 Z2174 106),(R Z5861 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2921 57),Z6905,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4418,(R Z7727 u111 111),(R u65 Z840 65)⟩,⟨Z1510,(R Z5387 u124 124),Z1510,Z1510⟩,⟨Z2346,Z6202,Z2346,Z2346⟩,⟨Z3158,(R Z7034 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,Z7243,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z4777 u78 78),Z1100,Z1100⟩,⟨Z1808,Z5579,Z1808,Z1808⟩,⟨Z2613,(R Z6546 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z334,Z3733,(R Z7389 u111 111),Z334⟩,⟨Z1231,(R Z4899 u78 78),Z1231,Z1231⟩,⟨Z1986,Z5794,Z1986,Z1986⟩,⟨(R u117 Z2780 117),(R Z6783 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z599,(R (R Z4040 u78 78) u124 124),(R Z7599 u104 104),Z599⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨Z2194,(R Z5970 u16 16),Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z6936 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z911,Z4528,(R Z7779 u111 111),Z911⟩,⟨(R Z1548 u96 96),(R Z5416 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u106 Z2379 106),Z6256,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3259 u128 128),(R Z7068 u16 16),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3568,(R Z7287 u111 111),(R u68 Z164 68)⟩,⟨Z1122,(R Z4811 u78 78),Z1122,Z1122⟩,⟨(R u68 Z1848 68),Z5678,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6638,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3801,(R Z7430 u16 16),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5098,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,Z5818,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6827,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z660,Z4222,Z7656,Z660⟩,⟨(R Z1444 u124 124),Z5296,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2237 u111 111),(R Z6042 u16 16),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,Z6973,Z2999,Z2999⟩⟩,⟨⟨Z961,(R Z4638 u124 124),Z961,Z961⟩,⟨(R u15 Z1567 15),Z5477,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2412,(R Z6310 u16 16),Z2412,Z2412⟩,⟨(R u64 (R u32 Z3277 32) 64),(R Z7115 u111 111),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3620,Z7332,(R u65 Z208 65)⟩,⟨Z1155,(R Z4851 u78 78),Z1155,Z1155⟩,⟨(R u117 Z1909 117),(R Z5706 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R Z6702 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3861,(R Z7454 u16 16),(R u106 Z482 106)⟩,⟨Z1331,(R Z5145 u124 124),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5842,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u64 Z2874 64),(R Z6870 u104 104),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4306,Z7693,(R u15 Z722 15)⟩,⟨Z1485,Z5325,Z1485,Z1485⟩,⟨(R u106 Z2279 106),Z6134,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3050 u124 124),(R Z6998 u111 111),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1611 32),Z5499,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2462 64),Z6358,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z7178,(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z4706,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5506 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2493,Z6394,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z219 65),Z3641,Z7339,(R u65 Z219 65)⟩,⟨Z1163,(R (R Z4856 u78 78) u124 124),Z1163,Z1163⟩,⟨Z1919,Z5720,Z1919,Z1919⟩,⟨(R u53 Z2735 53),Z6721,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3876,(R Z7463 u16 16),(R u15 Z512 15)⟩,⟨Z1338,Z5165,Z1338,Z1338⟩,⟨(R u121 Z2123 121),(R Z5847 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2882,(R Z6878 u111 111),Z2882,Z2882⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4346,Z7701,(R (R u15 Z728 15) u16 16)⟩,⟨Z1498,Z5336,Z1498,Z1498⟩,⟨Z2316,(R Z6158 u111 111),Z2316,Z2316⟩,⟨(R u64 Z3070 64),(R Z7006 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3458,Z7220,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4752 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z1749 106),Z5562,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,(R Z6482 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u15 Z290 15),Z3692,(R Z7359 u111 111),(R u15 Z290 15)⟩,⟨(R u32 Z1197 32),(R (R Z4886 u78 78) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1969,Z5743,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z6760,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4005 u78 78),(R Z7536 u111 111),(R u68 Z574 68)⟩,⟨Z1374,(R Z5187 u124 124),Z1374,Z1374⟩,⟨(R u106 Z2179 106),(R Z5866 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2930 121),(R Z6914 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z864,Z4500,(R Z7742 u104 104),Z864⟩,⟨(R u32 Z1515 32),Z5398,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2352,(R Z6222 u111 111),Z2352,Z2352⟩,⟨Z3204,Z7044,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R Z7251 u104 104),(R u4 Z152 4)⟩,⟨Z1107,(R Z4784 u78 78),Z1107,Z1107⟩,⟨Z1817,(R Z5585 u124 124),Z1817,Z1817⟩,⟨Z2645,(R Z6578 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3741,(R Z7400 u16 16),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5065,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2002,Z5801,Z2002,Z2002⟩,⟨(R u117 Z2785 117),(R (R Z6790 u16 16) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z644,Z4134,Z7634,Z644⟩,⟨(R u32 Z1395 32),Z5233,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2212,Z5992,Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R (R Z6943 u16 16) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z917,Z4548,(R (R Z7805 u104 104) u111 111),Z917⟩,⟨Z1553,Z5427,Z1553,Z1553⟩,⟨Z2388,(R Z6270 u104 104),Z2388,Z2388⟩,⟨(R u64 Z3266 64),(R (R Z7076 u16 16) u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3578,(R Z7297 u16 16),(R u68 Z169 68)⟩,⟨Z1127,(R Z4822 u78 78),Z1127,Z1127⟩,⟨(R u68 Z1864 68),Z5685,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R Z6656 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R Z7436 u16 16),(R u65 Z427 65)⟩,⟨Z1305,Z5107,Z1305,Z1305⟩,⟨Z2051,Z5827,Z2051,Z2051⟩,⟨(R u117 Z2833 117),(R Z6833 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z671,Z4246,Z7665,Z671⟩,⟨Z1469,Z5308,Z1469,Z1469⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6982,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z969,Z4654,Z969,Z969⟩,⟨Z1590,Z5486,Z1590,Z1590⟩,⟨(R u15 Z2417 15),(R Z6322 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7124,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7190 u16 16),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4712 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),(R Z5529 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6414,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z248,Z3651,Z7344,Z248⟩,⟨Z1169,(R Z4869 u78 78),Z1169,Z1169⟩,⟨Z1935,Z5724,Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R Z6733 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3881,(R (R (R Z7476 u16 16) u104 104) u111 111),(R Z540 u79 79)⟩,⟨Z1346,Z5171,Z1346,Z1346⟩,⟨(R u106 Z2163 106),(R Z5851 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2907 u128 128),Z6889,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4366,(R Z7712 u104 104),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),Z5359,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2321,Z6178,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7013 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,(R Z7232 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z4760 u78 78),Z1082,Z1082⟩,⟨Z1782,Z5567,Z1782,Z1782⟩,⟨Z2601,Z6502,Z2601,Z2601⟩⟩,⟨⟨Z317,Z3721,(R Z7367 u111 111),Z317⟩,⟨Z1212,(R Z4890 u78 78),Z1212,Z1212⟩,⟨(R Z1973 u104 104),Z5749,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2757 53),Z6768,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4032 u78 78),Z7578,(R u68 Z583 68)⟩,⟨Z1379,(R Z5191 u124 124),Z1379,Z1379⟩,⟨(R u106 Z2183 106),(R Z5870 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2934 121),Z6922,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z885,Z4508,(R Z7755 u104 104),Z885⟩,⟨Z1519,(R Z5405 u124 124),Z1519,Z1519⟩,⟨Z2362,(R Z6234 u16 16),Z2362,Z2362⟩,⟨(R Z3208 u128 128),Z7056,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3539,(R Z7259 u104 104),(R u4 Z156 4)⟩,⟨Z1114,(R (R Z4796 u78 78) u124 124),Z1114,Z1114⟩,⟨(R u4 Z1827 4),Z5659,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z6606 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3780,(R Z7414 u16 16),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5072,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5809,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2789 117),Z6818,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4174,Z7644,(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1406 32),(R Z5265 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2219,(R Z6006 u104 104),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6961,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z935,Z4604,(R Z7827 u111 111),Z935⟩,⟨(R u32 Z1557 32),Z5450,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,(R Z6282 u111 111),Z2403,Z2403⟩,⟨(R u64 Z3270 64),(R Z7080 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3593,(R Z7302 u16 16),(R u68 Z173 68)⟩,⟨Z1135,(R Z4838 u78 78),Z1135,Z1135⟩,⟨(R u53 Z1883 53),Z5692,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2713 u124 124),Z6674,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z436,Z3835,(R Z7444 u16 16),Z436⟩,⟨Z1317,Z5113,Z1317,Z1317⟩,⟨Z2055,Z5834,Z2055,Z2055⟩,⟨(R u117 Z2843 117),Z6837,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z676 u16 16),Z4258,(R Z7682 u111 111),(R Z676 u16 16)⟩,⟨Z1473,Z5312,Z1473,Z1473⟩,⟨(R Z2266 u42 42),(R Z6092 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3015 57),(R Z6989 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5491 u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u15 Z2421 15),(R Z6334 u16 16),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3325,(R Z7134 u111 111),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7194 u16 16),(R u65 Z26 65)⟩,⟨(R u53 Z1033 53),(R Z4722 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u65 Z1703 65),Z5541,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6442,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z264,Z3682,Z7349,Z264⟩,⟨Z1177,(R Z4875 u78 78),Z1177,Z1177⟩,⟨Z1945,Z5730,Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3886,(R (R Z7483 u16 16) u111 111),(R Z545 u79 79)⟩,⟨Z1363,(R Z5175 u124 124),Z1363,Z1363⟩,⟨(R u106 Z2169 106),Z5858,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6898 u111 111),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4398,(R Z7719 u104 104),(R (R Z809 u79 79) u96 96)⟩,⟨Z1506,(R Z5370 u124 124),Z1506,Z1506⟩,⟨(R Z2342 u111 111),Z6194,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7024 u104 104) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,Z7239,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R Z4766 u78 78),Z1093,Z1093⟩,⟨Z1790,Z5571,Z1790,Z1790⟩,⟨Z2608,(R Z6522 u111 111),Z2608,Z2608⟩⟩,⟨⟨Z330,Z3727,(R (R Z7385 u104 104) u111 111),Z330⟩,⟨Z1224,(R Z4896 u78 78),Z1224,Z1224⟩,⟨Z1977,Z5789,Z1977,Z1977⟩,⟨(R u53 Z2761 53),(R Z6776 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4037 u78 78) u124 124),Z7584,(R u68 Z590 68)⟩,⟨Z1387,Z5213,Z1387,Z1387⟩,⟨(R u106 Z2187 106),Z5958,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2938 121),Z6930,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z895,Z4520,Z7761,Z895⟩,⟨Z1535,Z5413,Z1535,Z1535⟩,⟨(R u106 Z2375 106),Z6246,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3237,Z7063,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,(R Z7279 u104 104),(R u68 Z161 68)⟩,⟨Z1119,(R Z4806 u78 78),Z1119,Z1119⟩,⟨(R u4 Z1836 4),Z5673,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6622,Z2661,Z2661⟩⟩,⟨⟨Z387,Z3789,(R Z7425 u16 16),Z387⟩,⟨(R u121 Z1276 121),Z5086,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5814 u124 124),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2809 53),(R Z6823 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z657,Z4186,Z7648,Z657⟩,⟨(R Z1441 u96 96),Z5288,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6968 u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z954,Z4616,(R (R Z7840 u104 104) u111 111),Z954⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5460,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2408 15),(R Z6298 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7109,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3613,(R Z7317 u111 111),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z4846 u78 78) u124 124),Z1151,Z1151⟩,⟨(R u117 Z1903 117),Z5703,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u124 124),(R Z6690 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z464 u42 42),Z3854,(R Z7449 u16 16),(R Z464 u42 42)⟩,⟨Z1326,(R Z5135 u124 124),Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z5838,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2847 117),Z6852,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4298,Z7690,(R u15 Z719 15)⟩,⟨Z1479,Z5319,Z1479,Z1479⟩,⟨(R u106 Z2270 106),Z6114,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),(R Z6995 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4680,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5496 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u64 Z2457 64),(R Z6342 u16 16),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3341,(R (R Z7160 u104 104) u111 111),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R (R Z7199 u16 16) u111 111),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4729,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1736 u42 42),Z5555,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3688,Z7355,(R Z279 u78 78)⟩,⟨Z1182,(R Z4881 u78 78),Z1182,Z1182⟩,⟨Z1957,(R Z5735 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3988 u78 78),Z7501,(R u4 Z555 4)⟩,⟨Z1368,(R Z5180 u124 124),Z1368,Z1368⟩,⟨(R u106 Z2175 106),Z5862,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),Z6906,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4419,(R Z7730 u111 111),(R u65 Z843 65)⟩,⟨(R u32 Z1511 32),Z5388,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2347 u111 111),Z6206,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3170 64),(R Z7038 u16 16),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,(R Z7245 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R Z4780 u78 78),Z1102,Z1102⟩,⟨Z1813,(R Z5581 u124 124),Z1813,Z1813⟩,⟨Z2623,Z6550,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3735,(R Z7392 u111 111),(R u4 Z335 4)⟩,⟨(R Z1232 u96 96),(R Z4900 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1987,Z5795,Z1987,Z1987⟩,⟨(R u117 Z2781 117),(R Z6784 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4044 u78 78),Z7601,(R u15 Z602 15)⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨Z2196,(R Z5972 u16 16),Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R Z6937 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z913,Z4538,(R (R Z7784 u104 104) u111 111),Z913⟩,⟨(R (R Z1549 u78 78) u96 96),Z5417,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u106 Z2380 106),Z6258,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7070 u16 16),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R Z7290 u111 111),(R u68 Z165 68)⟩,⟨Z1123,(R Z4812 u78 78),Z1123,Z1123⟩,⟨(R u68 Z1853 68),Z5680,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z6642 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R (R Z7431 u16 16) u111 111),(R u65 Z418 65)⟩,⟨Z1288,(R Z5099 u124 124),Z1288,Z1288⟩,⟨Z2035,Z5819,Z2035,Z2035⟩,⟨(R u53 Z2819 53),Z6829,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z661,Z4223,(R Z7657 u111 111),Z661⟩,⟨(R (R Z1445 u96 96) u124 124),Z5297,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R Z6044 u16 16),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),(R Z6976 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z964,Z4642,Z964,Z964⟩,⟨(R u15 Z1569 15),(R Z5478 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2413,(R Z6312 u16 16),Z2413,Z2413⟩,⟨(R u64 Z3278 64),Z7116,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3632,Z7333,(R u65 Z212 65)⟩,⟨Z1157,(R Z4852 u78 78),Z1157,Z1157⟩,⟨(R u117 Z1911 117),Z5707,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6714,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3866,(R Z7457 u16 16),(R Z487 u78 78)⟩,⟨Z1334,Z5158,Z1334,Z1334⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5843,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u64 Z2876 64),(R (R Z6871 u104 104) u111 111),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4310,(R Z7694 u111 111),(R u15 Z723 15)⟩,⟨Z1487,Z5326,Z1487,Z1487⟩,⟨(R u106 Z2281 106),Z6138,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u64 Z3058 64),Z7002,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z4694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5501,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2465,Z6362,Z2465,Z2465⟩,⟨Z3355,(R Z7167 u111 111),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3376,Z7179,(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R Z4709 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5507 u124 124),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6402,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z225,Z3642,(R Z7340 u111 111),Z225⟩,⟨Z1164,(R Z4857 u78 78),Z1164,Z1164⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6727,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z517,Z3877,(R (R Z7471 u16 16) u111 111),Z517⟩,⟨Z1339,Z5168,Z1339,Z1339⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2892,Z6879,Z2892,Z2892⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4356,(R Z7702 u111 111),(R (R u15 Z729 15) u16 16)⟩,⟨Z1499,(R Z5337 u124 124),Z1499,Z1499⟩,⟨Z2318,Z6170,Z2318,Z2318⟩,⟨(R u64 Z3071 64),Z7009,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,(R Z7221 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4754 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z1755 106),(R Z5563 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2597,Z6486,Z2597,Z2597⟩⟩,⟨⟨(R u15 Z295 15),Z3694,Z7362,(R u15 Z295 15)⟩,⟨Z1205,(R Z4887 u78 78),Z1205,Z1205⟩,⟨Z1970,(R Z5744 u124 124),Z1970,Z1970⟩,⟨Z2753,(R Z6761 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z577 68),(R Z4008 u78 78),Z7567,(R u68 Z577 68)⟩,⟨Z1375,Z5188,Z1375,Z1375⟩,⟨(R u106 Z2180 106),(R Z5867 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2931 121),(R Z6917 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z877,(R Z4502 u124 124),Z7744,Z877⟩,⟨(R u32 Z1516 32),(R Z5400 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2356,(R Z6224 u111 111),Z2356,Z2356⟩,⟨(R Z3205 u128 128),Z7049,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3533,Z7252,(R u4 Z153 4)⟩,⟨Z1108,(R Z4785 u78 78),Z1108,Z1108⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2646,(R Z6592 u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R Z7401 u16 16),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5066,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2003,(R Z5804 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2786 117),(R Z6791 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z645,Z4143,Z7639,Z645⟩,⟨Z1396,Z5234,Z1396,Z1396⟩,⟨Z2214,Z5994,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R Z6944 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z924,Z4550,(R Z7806 u104 104),Z924⟩,⟨(R u32 Z1554 32),(R Z5428 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2391 106),Z6274,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 Z3267 64),(R Z7077 u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3579,(R Z7298 u16 16),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z4823 u78 78) u124 124),Z1128,Z1128⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨Z2677,(R (R Z6662 u104 104) u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z428 65),Z3829,(R Z7440 u16 16),(R u65 Z428 65)⟩,⟨Z1310,Z5108,Z1310,Z1310⟩,⟨Z2052,Z5831,Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z6834,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z672,Z4250,(R Z7670 u111 111),Z672⟩,⟨Z1470,Z5309,Z1470,Z1470⟩,⟨Z2248,(R Z6078 u104 104),Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z6983,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z970,(R Z4662 u124 124),Z970,Z970⟩,⟨Z1592,Z5487,Z1592,Z1592⟩,⟨Z2418,(R (R Z6326 u16 16) u104 104),Z2418,Z2418⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z7125 u111 111),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7191 u16 16),(R u65 Z22 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u65 Z1692 65),Z5538,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6418,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z249,Z3672,Z7345,Z249⟩,⟨Z1172,(R Z4872 u78 78),Z1172,Z1172⟩,⟨Z1937,Z5725,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6734,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3882,(R (R Z7477 u16 16) u104 104),(R Z541 u79 79)⟩,⟨Z1347,Z5172,Z1347,Z1347⟩,⟨(R u106 Z2164 106),Z5852,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2908 u104 104),Z6890,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4374,Z7713,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1503 32),(R Z5360 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2326,Z6182,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7018,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,(R Z7235 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z4761 u78 78),Z1087,Z1087⟩,⟨Z1787,Z5568,Z1787,Z1787⟩,⟨Z2602,Z6506,Z2602,Z2602⟩⟩,⟨⟨Z323,Z3722,(R Z7380 u111 111),Z323⟩,⟨Z1215,(R (R Z4891 u78 78) u124 124),Z1215,Z1215⟩,⟨(R Z1974 u104 104),(R Z5750 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4034 u78 78),Z7580,(R u68 Z586 68)⟩,⟨Z1384,Z5192,Z1384,Z1384⟩,⟨(R u106 Z2184 106),Z5871,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2935 121),Z6923,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z887,Z4510,(R (R Z7756 u104 104) u111 111),Z887⟩,⟨Z1520,(R Z5409 u124 124),Z1520,Z1520⟩,⟨Z2363,(R Z6236 u16 16),Z2363,Z2363⟩,⟨Z3209,Z7057,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R Z7262 u111 111),(R u4 Z157 4)⟩,⟨Z1116,(R Z4797 u78 78),Z1116,Z1116⟩,⟨(R u4 Z1831 4),(R Z5660 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z6610,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z371 68),Z3784,(R (R Z7420 u16 16) u111 111),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5074,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5811 u124 124),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4175,Z7645,(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1407 32),Z5266,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨(R u121 Z2977 121),Z6964,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z938,Z4608,(R Z7830 u111 111),Z938⟩,⟨(R u32 Z1558 32),(R Z5451 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u15 Z2405 15),(R Z6284 u111 111),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7083,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3594,(R Z7303 u16 16),(R u68 Z174 68)⟩,⟨Z1137,(R Z4841 u78 78),Z1137,Z1137⟩,⟨(R u53 Z1885 53),Z5694,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2714 u124 124),(R Z6678 u111 111),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z440,Z3837,(R Z7445 u16 16),Z440⟩,⟨Z1319,Z5114,Z1319,Z1319⟩,⟨Z2056,(R Z5835 u124 124),Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z6839,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4282,Z7683,(R u15 Z716 15)⟩,⟨Z1474,Z5313,Z1474,Z1474⟩,⟨Z2267,Z6094,Z2267,Z2267⟩,⟨(R u121 Z3036 121),Z6990,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4672,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1601 u96 96),Z5492,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2454,(R Z6336 u16 16),Z2454,Z2454⟩,⟨Z3331,Z7141,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,(R (R Z7196 u16 16) u104 104),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z4724 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1706,Z5551,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3683,(R Z7350 u111 111),(R Z275 u78 78)⟩,⟨Z1178,(R Z4876 u78 78),Z1178,Z1178⟩,⟨Z1948,Z5731,Z1948,Z1948⟩,⟨(R u117 Z2744 117),(R Z6742 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,(R Z3982 u78 78),(R Z7484 u16 16),Z546⟩,⟨Z1364,Z5176,Z1364,Z1364⟩,⟨(R u106 Z2171 106),Z5859,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2917 57),Z6901,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4410 u124 124),(R (R Z7720 u104 104) u111 111),(R (R Z810 u78 78) u96 96)⟩,⟨Z1508,Z5371,Z1508,Z1508⟩,⟨(R Z2344 u111 111),Z6198,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7025 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,Z7241,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,(R Z4767 u78 78),Z1097,Z1097⟩,⟨Z1796,Z5577,Z1796,Z1796⟩,⟨Z2609,Z6526,Z2609,Z2609⟩⟩,⟨⟨(R Z332 u79 79),Z3729,(R Z7386 u104 104),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),(R Z4897 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1982,Z5792,Z1982,Z1982⟩,⟨(R u53 Z2762 53),(R Z6781 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4038 u78 78) u124 124),Z7586,(R u68 Z592 68)⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨(R u106 Z2188 106),Z5962,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2939 121),(R Z6934 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z899,Z4524,(R Z7763 u111 111),Z899⟩,⟨Z1544,Z5414,Z1544,Z1544⟩,⟨Z2376,Z6250,Z2376,Z2376⟩,⟨Z3255,Z7064,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3550,(R (R Z7280 u104 104) u111 111),(R u68 Z162 68)⟩,⟨Z1120,(R Z4809 u78 78),Z1120,Z1120⟩,⟨(R u4 Z1837 4),Z5676,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z6630 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z389 1),Z3791,(R Z7426 u16 16),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5087,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2029 u111 111),(R Z5815 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2810 53),Z6825,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z658,Z4198,(R Z7649 u111 111),Z658⟩,⟨(R (R Z1442 u96 96) u124 124),Z5294,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z6971,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z956,Z4618,(R Z7846 u111 111),Z956⟩,⟨Z1564,(R Z5461 u124 124),Z1564,Z1564⟩,⟨(R u15 Z2410 15),(R Z6302 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3275 64),(R Z7112 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3614,Z7328,(R u65 Z206 65)⟩,⟨Z1153,(R Z4847 u78 78),Z1153,Z1153⟩,⟨(R u117 Z1905 117),Z5704,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u124 124),(R Z6692 u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z469,Z3858,(R (R Z7450 u16 16) u111 111),Z469⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z5839,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2848 117),(R Z6853 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4302 u124 124),(R Z7691 u104 104),(R u15 Z720 15)⟩,⟨Z1481,Z5320,Z1481,Z1481⟩,⟨(R u106 Z2272 106),Z6126,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3040 121),Z6996,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4682 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1605 u79 79),Z5497,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,⟨Z3351,(R Z7161 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,(R Z7200 u16 16),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z4730,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1738 u42 42),(R Z5556 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,Z6462,Z2560,Z2560⟩⟩,⟨⟨(R Z280 u78 78),Z3689,(R Z7356 u104 104),(R Z280 u78 78)⟩,⟨(R u32 Z1184 32),(R Z4882 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z6753,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3992 u78 78),Z7502,(R u4 Z560 4)⟩,⟨Z1370,Z5181,Z1370,Z1370⟩,⟨(R u106 Z2176 106),(R Z5863 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),Z6907,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4491,Z7733,(R u65 Z845 65)⟩,⟨(R u32 Z1512 32),Z5393,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2348,(R Z6210 u104 104),Z2348,Z2348⟩,⟨(R u64 Z3171 64),Z7041,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3505,Z7246,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R Z4781 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1814,Z5582,Z1814,Z1814⟩,⟨Z2634,(R Z6558 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3737,Z7393,(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),(R (R Z4901 u78 78) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1995,Z5798,Z1995,Z1995⟩,⟨(R u117 Z2782 117),(R (R Z6787 u16 16) u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4046 u78 78),(R Z7602 u111 111),(R u15 Z603 15)⟩,⟨Z1392,Z5228,Z1392,Z1392⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R (R Z6940 u16 16) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z914,Z4540,(R Z7791 u111 111),Z914⟩,⟨(R (R Z1550 u78 78) u96 96),Z5422,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7071 u16 16),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3574,(R Z7294 u16 16),(R u68 Z166 68)⟩,⟨Z1124,(R Z4815 u78 78),Z1124,Z1124⟩,⟨(R u68 Z1854 68),Z5682,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z6646,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R Z7432 u16 16),(R u65 Z421 65)⟩,⟨Z1299,Z5100,Z1299,Z1299⟩,⟨Z2038,(R Z5820 u124 124),Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6830,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z662,Z4226,(R Z7661 u104 104),Z662⟩,⟨(R (R Z1446 u96 96) u124 124),Z5302,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z6978,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z966,Z4646,Z966,Z966⟩,⟨(R u15 Z1570 15),Z5479,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2414 15),(R Z6314 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7118,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3633,Z7334,(R u65 Z213 65)⟩,⟨Z1158,(R Z4853 u78 78),Z1158,Z1158⟩,⟨(R u117 Z1913 117),Z5717,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),(R Z6716 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3868,(R (R Z7458 u16 16) u111 111),Z493⟩,⟨Z1335,Z5161,Z1335,Z1335⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5844 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u64 Z2877 64),(R Z6872 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4311,Z7695,(R u15 Z724 15)⟩,⟨Z1495,Z5329,Z1495,Z1495⟩,⟨(R Z2293 u124 124),Z6142,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3064 64),(R Z7003 u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z1004 68),Z4696,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5503 u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2466 64),Z6366,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3357,(R Z7173 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34320 ok34320)
