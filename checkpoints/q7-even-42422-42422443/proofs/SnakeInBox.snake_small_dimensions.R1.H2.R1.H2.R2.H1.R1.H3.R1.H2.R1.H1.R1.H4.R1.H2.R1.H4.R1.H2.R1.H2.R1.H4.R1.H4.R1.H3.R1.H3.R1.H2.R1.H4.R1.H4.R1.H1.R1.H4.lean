import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s38317 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 8560280124589605617686) (lf 155653)) (node (lf 1062944631225090188) (lf 9297996777246626889772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794259) (lf 8412724206189379584058) (lf 1794259) (lf 1794259)) (node (lf 1663147) (lf 140752723509296) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 3375485) (lf 8117504229121800667168) (lf 112711552835723)) (node (lf 3691307031) (lf 1116988373153005614) (lf 3691307031) (lf 3691307031)) (node (lf 52233044189211) (lf 8855446079352376918102) (lf 52233044189211) (lf 52233044189211)) (node (lf 8892402629997261095088) (lf 140753059471464) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1810593) (lf 112159246352438) (lf 8560226095687728234544) (lf 1810593)) (node (lf 1630279) (lf 918836583665713204) (lf 1630279) (lf 1630279)) (node (lf 53332690051105) (lf 9372063008604333998182) (lf 53332690051105) (lf 53332690051105)) (node (lf 13872496543862660726840) (lf 8191029986742780477454) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88859811120682653817520134) (lf 1035951066443415559) (lf 8560289168072744091736) (lf 88859811120682653817520134)) (node (lf 121510062301325) (lf 1035940071326974006) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143297191) (lf 84669039607834) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 8117261029244364079126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3359067) (lf 1153018271965249562) (lf 565253)) (node (lf 792729753094504590) (lf 9371909854331165917228) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854691524) (lf 9298239979323086733370) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175177901) (lf 118753900298300) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 94561490010119) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 137451504222362) (lf 8412634127599762243630) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725987057755) (lf 8412724223781565628506) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007219) (lf 7231844329804901122060) (lf 2007219) (lf 2007219))) (node (node (lf 6375563287) (lf 139647037456438) (lf 8560226100085774745656) (lf 6375563287)) (node (lf 4899528773) (lf 1117004865827602484) (lf 4899528773) (lf 4899528773)) (node (lf 141302345490649) (lf 1022424876948422668) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445854496202495295672) (lf 6789122473134578204686) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3825606697) (lf 1117024658043895920) (lf 3825606697) (lf 3825606697)) (node (lf 14966988943) (lf 1080983764853276726) (lf 14966988943) (lf 14966988943)) (node (lf 62129454227529) (lf 1022424878290599968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211535) (lf 1153009475603660822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598041) (lf 3457381) (lf 7674584212968361459744) (lf 598041)) (node (lf 11216124826914795094032) (lf 9150611975841031946284) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 9150566957436944203852) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114734831) (lf 140752723673156) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 1116987274648551468) (lf 1153043561404153892) (lf 14027071633)) (node (lf 1040431) (lf 9150566940944269787182) (lf 1040431) (lf 1040431)) (node (lf 1843421) (lf 9372026973210245202010) (lf 1843421) (lf 1843421)) (node (lf 8389566517) (lf 7231952416195958210572) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813457) (lf 1144016568994218042) (lf 999917870841004092) (lf 15100813457)) (node (lf 15638012101) (lf 1080987063388209204) (lf 15638012101) (lf 15638012101)) (node (lf 9445746397716005191840) (lf 124804099702798) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345131228) (lf 7674638246268285353998) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959791659) (lf 9150368781461153497132) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418185) (lf 1117019159478976566) (lf 62127843418185) (lf 62127843418185)) (node (lf 136904835899593) (lf 1022424878559035428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440941) (lf 7969786155846221561878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 1153018272367902752) (lf 10403029131)) (node (lf 3557187619) (lf 981880382318608430) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210438467608) (lf 9298194953222417596492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13577312605488242360368) (lf 1022439175700070488) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5973155865) (lf 1135002771930857479) (lf 1153035864956862502) (lf 5973155865)) (node (lf 14161600707) (lf 9150666020136072118318) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 9298276029010826690656) (lf 6376087639) (lf 6376087639)) (node (lf 7986798679) (lf 1153040261258608652) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 1153042464174211142) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1144050653250650164) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 82470016352278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358969585) (lf 8117540248023215046670) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26941055082509) (lf 963864884029079596) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 9298077849736501100602) (lf 15101206729) (lf 15101206729)) (node (lf 811083) (lf 1022438072832983078) (lf 811083) (lf 811083)) (node (lf 3506491) (lf 1044917583901851670) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 1153049058022850582) (lf 548871)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9298167921729048674362) (lf 14698569923) (lf 14698569923)) (node (lf 8389533805) (lf 1022431476971077688) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 3473789) (lf 8117540257918819696672) (lf 13758734477)) (node (lf 66524279119913) (lf 7896044228741662457902) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584816600607743361050) (lf 8486529212276024311894) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 974965) (lf 6051171644292049518604) (lf 974965) (lf 974965))) (node (node (lf 2214813719) (lf 125351036895237) (lf 1153040263674527792) (lf 2214813719)) (node (lf 12027736542807803314182) (lf 1026922976333217844) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332555800657) (lf 9372081028500401651824) (lf 53332555800657) (lf 53332555800657)) (node (lf 136905775456441) (lf 6493947546356924235790) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486285992611741450374) (lf 1117015861950873696) (lf 1153043565162250332) (lf 8486285992611741450374)) (node (lf 130306960629901) (lf 1144026463994478646) (lf 130306960629901) (lf 130306960629901)) (node (lf 8781695141208057757862) (lf 1022431474957811738) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178761) (lf 6051252714582900473878) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3490139) (lf 972862187813437466) (lf 319495)) (node (lf 1071953480082833550) (lf 8855419034664868462636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232775720983) (lf 9372080998813587701818) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484301) (lf 122052435230780) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 918828891043889196) (lf 8117396144929766834212) (lf 5435957261)) (node (lf 68723570860077) (lf 9371864819434403758126) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 9298167939321234718810) (lf 15101305051) (lf 15101305051)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 188431) (lf 963872583899070522) (lf 1153042463234687032) (lf 188431)) (node (lf 5436416069) (lf 1008923970718318644) (lf 5436416069) (lf 5436416069)) (node (lf 141302345490593) (lf 1022438071088152588) (lf 141302345490593) (lf 141302345490593)) (node (lf 1007675) (lf 7674566188674247294990) (lf 1007675) (lf 1007675))) (node (node (lf 11879653543) (lf 1135043454599921784) (lf 11879653543) (lf 11879653543)) (node (lf 14966939791) (lf 1026943867054456886) (lf 14966939791) (lf 14966939791)) (node (lf 108807751456828358694338600) (lf 1022435873407041568) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277079) (lf 8191093041535610290198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3424615) (lf 6494001599448057430048) (lf 1384583)) (node (lf 11879702697) (lf 9150620983040286703660) (lf 11879702697) (lf 11879702697)) (node (lf 8191327264458147414166) (lf 8486511192379956658252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958119) (lf 1022439174492110918) (lf 1958119) (lf 1958119))) (node (node (lf 3422740499) (lf 1144008872412823596) (lf 8560081975002093977638) (lf 3422740499)) (node (lf 17248493729) (lf 9150593962542034059310) (lf 17248493729) (lf 17248493729)) (node (lf 16980353229) (lf 8486529217773582450784) (lf 16980353229) (lf 16980353229)) (node (lf 2040053) (lf 972854491232043020) (lf 2040053) (lf 2040053))) (node (node (lf 11208532131) (lf 1008918475777507404) (lf 1044957166320730172) (lf 11208532131)) (node (lf 8560262142083443769540) (lf 1035953265466703924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 827491) (lf 1022435872199081998) (lf 827491) (lf 827491)) (node (lf 1139548161054703836) (lf 8117396132835138928654) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745468587) (lf 918828887084269612) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 1135039055815114806) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063176) (lf 1022438072698765348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260721) (lf 1153018271696814102) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11476787339) (lf 3391859) (lf 972865486348320800) (lf 11476787339)) (node (lf 33538930286643) (lf 1080959575597154350) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272279) (lf 9372026965513663807564) (lf 15101272279) (lf 15101272279)) (node (lf 141303419347177) (lf 140754334449752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107389979) (lf 9060139060) (lf 1153043561538371622) (lf 6107389979)) (node (lf 11953832472922519257092) (lf 9372062977818008420398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321435) (lf 9298194966416557129828) (lf 15101321435) (lf 15101321435)) (node (lf 16712130791) (lf 1153049057351761932) (lf 16712130791) (lf 16712130791))) (node (node (lf 94569275629730) (lf 1144031962157006934) (lf 8191327260602071187536) (lf 94569275629730)) (node (lf 44535388872717) (lf 981886979388424246) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497435301) (lf 1022431474689376278) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249067249) (lf 8191345238716696985614) (lf 17249067249) (lf 17249067249))) (node (node (lf 90673421184014633310388236) (lf 1035922479140749356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16174948497) (lf 8486466146488078221370) (lf 16174948497) (lf 16174948497)) (node (lf 1941731) (lf 140754334040102) (lf 1941731) (lf 1941731)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 720660606801412122) (lf 1138823)) (node (lf 3288719375) (lf 9371864818334892130348) (lf 3288719375) (lf 3288719375)) (node (lf 14832836805) (lf 9150611983537613340730) (lf 14832836805) (lf 14832836805)) (node (lf 7315693645) (lf 1044959920468590648) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154239499) (lf 3383707) (lf 8191345248612301635616) (lf 3154239499)) (node (lf 16711622825) (lf 8486340039101441851438) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 9298194958719975735382) (lf 122610245001371) (lf 122610245001371)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 2214780943) (lf 131948911968263) (lf 1153049059767681072) (lf 2214780943)) (node (lf 14430052551) (lf 1135009369000722484) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738600517712) (lf 1022401787203895308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956185273) (lf 7969687072256372719630) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1384489) (lf 1080989262411497479) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 1035945568885194806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243941) (lf 1130525562596212762) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293449) (lf 720658407778156566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3375457) (lf 8560226083593100328986) (lf 1368199)) (node (lf 26941189365777) (lf 8412724198492798189612) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038939215151174) (lf 8486466156383682871372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1957999) (lf 127558583386172) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 1008900880973791239) (lf 999889283538452516) (lf 9731956877)) (node (lf 483383) (lf 8855401021365870575662) (lf 483383) (lf 483383)) (node (lf 14832853197) (lf 9298185953719744233562) (lf 14832853197) (lf 14832853197)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763))) (node (node (lf 10551960966120767406094) (lf 1035930175722176517) (lf 999906875724562492) (lf 10551960966120767406094)) (node (lf 7047094345) (lf 1144031961552699444) (lf 7047094345) (lf 7047094345)) (node (lf 123709890896033) (lf 1022399588314824718) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056379) (lf 8560009904213916385294) (lf 2056379) (lf 2056379))) (node (node (lf 12416524453) (lf 783720896786710572) (lf 12416524453) (lf 12416524453)) (node (lf 1071978771065159878) (lf 1135030259721961526) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905372803303) (lf 1130525562998865952) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277089) (lf 747680005542428694) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3359083) (lf 6789194540624220913696) (lf 1646761)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 9371954907919625748556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958063) (lf 1130522267685158992) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546404981246148614) (lf 963865986829303854) (lf 7674674288259443916838) (lf 84023517546404981246148614)) (node (lf 17181376672) (lf 8855464071760653877294) (lf 17181376672) (lf 17181376672)) (node (lf 1826911) (lf 9371972933313251541088) (lf 1826911) (lf 1826911)) (node (lf 2023543) (lf 8191237151226128269324) (lf 2023543) (lf 2023543))) (node (node (lf 12013854883) (lf 1080976068271767559) (lf 8191327254005001420868) (lf 12013854883)) (node (lf 13758980291) (lf 1144039658134208564) (lf 13758980291) (lf 13758980291)) (node (lf 1876195) (lf 140752723230734) (lf 1876195) (lf 1876195)) (node (lf 141304358887647) (lf 999877188910546958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745452195) (lf 1026915279751774252) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226405969936) (lf 1144052852273938486) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9150666052579047833768) (lf 1022413883576811558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473717) (lf 8117396137233185439766) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7453250302387237781643) (lf 3375481) (lf 140748226265120) (lf 7453250302387237781643)) (node (lf 11363716799950966136882) (lf 837765192095285294) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 136904298930391) (lf 8265123247394833252438) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303419347121) (lf 140752253116508) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119859250946186) (lf 119855827861556) (lf 8560118009296671146032) (lf 119859250946186)) (node (lf 13758931139) (lf 117653515976756) (lf 13758931139) (lf 13758931139)) (node (lf 14967070935) (lf 9372026978707803340900) (lf 14967070935) (lf 14967070935)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975))) (node (node (lf 125355869667493) (lf 1080983766396960858) (lf 8560280156475442823248) (lf 125355869667493)) (node (lf 100344237589254090412032012) (lf 1080966172666970166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003056068993060733092) (lf 1022439171270885398) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224686305) (lf 1153049057485979662) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 97318390292621) (lf 1144008871808253996) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 9371909862027747311674) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958115) (lf 1022424879364341808) (lf 1958115) (lf 1958115)) (node (lf 3227973) (lf 8191291199919214952470) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 8117288053041151606810) (lf 1597603)) (node (lf 97318524510351) (lf 8486466138791496826924) (lf 97318524510351) (lf 97318524510351)) (node (lf 2007257) (lf 9150620990736868098106) (lf 2007257) (lf 2007257)) (node (lf 7315497005) (lf 108858295500860) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 3506559) (lf 1153049058693939232) (lf 783705509597364358)) (node (lf 94905178115550791936065562) (lf 9371783754641110941742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023669) (lf 5903651734897633214476) (lf 2023669) (lf 2023669))) (node (node (lf 6375612431) (lf 136348502523958) (lf 8117450199120411656248) (lf 6375612431)) (node (lf 127008023044291) (lf 1008918473160097844) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212121) (lf 1022413881831981068) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445854497302812360888) (lf 1153006176531857422) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7046766631) (lf 1117019159478976519) (lf 7046766631) (lf 7046766631)) (node (lf 14027415695) (lf 1144031961552699446) (lf 14027415695) (lf 14027415695)) (node (lf 62129454243881) (lf 1022413883174158368) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3514795) (lf 1153042461221421082) (lf 204817)) (node (lf 62125695672361) (lf 9298167914032467279916) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 9371909871923351961676) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735143) (lf 1022431477776384068) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 1035922481355735084) (lf 8191327236412815376420) (lf 10805715085)) (node (lf 1040443) (lf 8265123225404600696878) (lf 1040443) (lf 1040443)) (node (lf 14832853197) (lf 9298194960918998990938) (lf 14832853197) (lf 14832853197)) (node (lf 8389599349) (lf 7674638245168773726220) (lf 8389599349) (lf 8389599349))) (node (node (lf 1297089471455625232) (lf 1116994971229945914) (lf 999913472794427452) (lf 1297089471455625232)) (node (lf 14564270279) (lf 1135026961187029044) (lf 14564270279) (lf 14564270279)) (node (lf 141302345441441) (lf 1022408384407977998) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675216444) (lf 747675607495917582) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637881001) (lf 8043564137036567134252) (lf 15637881001) (lf 15637881001)) (node (lf 1071978771065127054) (lf 1117018059967332406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136904835915945) (lf 1022413883442593828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 8560036930209727168534) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 7969786161343779700768) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 95661135921198) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348761) (lf 9298185946023162839116) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129454063665) (lf 1130525566220091472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 1035923580867362862) (lf 990883183661121574) (lf 3825410071)) (node (lf 4765294659) (lf 8855473078959908634670) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 9371981940512506298464) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121147447) (lf 8560226075896518934540) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078370853) (lf 1144026464598868044) (lf 8117504250012521594950) (lf 29140078370853)) (node (lf 1794251) (lf 1117024657037197364) (lf 1794251) (lf 1794251)) (node (lf 1876069) (lf 1022407285433204758) (lf 1876069) (lf 1876069)) (node (lf 1153061709118554334) (lf 7969930266636251168782) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 6862972516324592599178) (lf 1135001672419278892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432137) (lf 8412634134196832010298) (lf 14027432137) (lf 14027432137)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971)) (node (lf 3309881) (lf 936831191234347030) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9887797121270128132100) (lf 3473785) (lf 8560172043696106668064) (lf 9887797121270128132100)) (node (lf 3825655847) (lf 1008901980485500974) (lf 3825655847) (lf 3825655847)) (node (lf 16711885001) (lf 9150566962934502342742) (lf 16711885001) (lf 16711885001)) (node (lf 132506789224625) (lf 1130531064717836382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269901) (lf 136348502523956) (lf 999895880608219184) (lf 1269901)) (node (lf 125907840344261) (lf 131948911968308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621479638) (lf 9150666050922397696102) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628003266595) (lf 1144034160575987719) (lf 1153049061915164752) (lf 56628003266595)) (node (lf 114912724082829) (lf 963882476215304246) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798918) (lf 1022405086678351898) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249018081) (lf 7231817313704694988822) (lf 17249018081) (lf 17249018081))) (node (node (lf 792728653582860428) (lf 8264979109117012951084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 1022438073504071728) (lf 1859787) (lf 1859787)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 1153042460952985622) (lf 548869)) (node (lf 1062946280693858444) (lf 9371783753541599313964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 8486511182484352008250) (lf 1728707) (lf 1728707)) (node (lf 9224444023323630321834) (lf 140754334122032) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 3391869) (lf 8191291205416773091360) (lf 11611021453)) (node (lf 93696104703966975552176150) (lf 1135002771930923054) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357961290) (lf 9150593984532266614870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445818464107209818288) (lf 140754334580840) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832377997) (lf 117656804573238) (lf 1153035865627951152) (lf 14832377997)) (node (lf 56630687899719) (lf 963872580610506804) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 9372081023002843512934) (lf 53332690018385) (lf 53332690018385)) (node (lf 141303956299993) (lf 8559964868217642598414) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 127005338443943) (lf 1035951068658057312) (lf 1153043564893814872) (lf 127005338443943)) (node (lf 130306155323533) (lf 1080976068271767606) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805189808295) (lf 124804905009178) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3391835) (lf 828746997858500634) (lf 1105927)) (node (lf 1071953480082866342) (lf 8265123224305089069100) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 16980484325) (lf 124809065988156) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 94567060111404) (lf 1153018272636338212) (lf 5435957263)) (node (lf 1126002723126591642) (lf 8855355985369596788782) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605901) (lf 8486511200076538052698) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 7674566187574735667212) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 918836587625283642) (lf 1153035866164822072) (lf 221199)) (node (lf 5436416071) (lf 1135019264605519924) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179297) (lf 1022425976460066828) (lf 123710025179297) (lf 123710025179297)) (node (lf 1024123) (lf 720654009731645454) (lf 1024123) (lf 1024123))) (node (node (lf 7046832169) (lf 1135039056553410672) (lf 7046832169) (lf 7046832169)) (node (lf 16040730767) (lf 1117012562409111606) (lf 16040730767) (lf 16040730767)) (node (lf 62129454227497) (lf 1022425977802244128) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244303) (lf 7674584207470803320854) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3506533) (lf 8117306070738196004896) (lf 598057)) (node (lf 11216124826914660876304) (lf 9298185928430976794668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 9298140910026889052236) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974511) (lf 1022431477910601798) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 1135001672419213319) (lf 6789194543922755797030) (lf 14027202705)) (node (lf 1432213954629124142) (lf 9298140893534214635566) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 139103322218701) (lf 9298276025712291807322) (lf 139103322218701) (lf 139103322218701)) (node (lf 7852564533) (lf 7674674273965792755724) (lf 7852564533) (lf 7852564533))) (node (node (lf 1335331) (lf 963882479503720524) (lf 140751984590908) (lf 1335331)) (node (lf 14564335817) (lf 1117015860944044084) (lf 14564335817) (lf 14564335817)) (node (lf 9445746397716005126304) (lf 1022424877082640398) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153060609606975724) (lf 8117360104038119899150) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3154468899) (lf 9297942734051098345516) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192781) (lf 1135033558256894006) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835899561) (lf 1022425978070679588) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 8117360108436166410262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 7674674284960909033504) (lf 11476770955)) (node (lf 3959873587) (lf 1008901980485484590) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 9371981929517390020684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13577312604388730732592) (lf 1130525566756962392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 1135002772669693998) (lf 1153040263003439142) (lf 1269787)) (node (lf 8338874188302428700867) (lf 9298239972726016966702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523604059) (lf 9372063005305799114848) (lf 8523604059) (lf 8523604059)) (node (lf 7986798647) (lf 8191345237617185357836) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 1080981567373705302) (lf 1153043563685855302) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 1144052852273938484) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307766132933) (lf 124804636573718) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969569) (lf 8191327224318187470862) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 33538393350157) (lf 981879282806997036) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948553) (lf 9371864826031473524794) (lf 16174948553) (lf 16174948553)) (node (lf 614443) (lf 1130525563401519142) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 140747555176470) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 6125039693076896153626) (lf 548875)) (node (lf 26941189349391) (lf 8855355984270085161004) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777875) (lf 9371954898024021098554) (lf 1777875) (lf 1777875)) (node (lf 7584194637) (lf 1022435875017654328) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891648401546) (lf 3506557) (lf 8191327234213792120864) (lf 918828891648401546)) (node (lf 66524279119897) (lf 8043618181331607306286) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825607806998102042) (lf 8855464093750886432854) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 958547) (lf 639588116927201292) (lf 958547) (lf 958547))) (node (node (lf 2214813711) (lf 125351036895239) (lf 8191345257408394657840) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 1035930175722176564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555800609) (lf 9372081032898448162936) (lf 53332555800609) (lf 53332555800609)) (node (lf 141303956283577) (lf 693632411967373326) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1035920284480454790) (lf 1135030260460388448) (lf 1153049062720471132) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 981902372551442486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076843046387410583718) (lf 1022435873004388378) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3539291) (lf 999883785980313626) (lf 581639)) (node (lf 1071952929991475342) (lf 9150566939844758159404) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484269) (lf 124809468690492) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 963864887317676076) (lf 8560118002699601379364) (lf 3288604689)) (node (lf 68723570810925) (lf 8043744282121173909550) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977997) (lf 9371954915616207143002) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056419) (lf 8560009903114404757516) (lf 2056419) (lf 2056419))) (node (node (lf 6375530511) (lf 981886982408585274) (lf 1153043562746331192) (lf 6375530511)) (node (lf 5973286981) (lf 1080981565829988404) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 1022439170599796748) (lf 123709890961617) (lf 123709890961617)) (node (lf 2072827) (lf 7969714093854136991758) (lf 2072827) (lf 2072827))) (node (node (lf 12416524455) (lf 1144050653854679160) (lf 12416524455) (lf 12416524455)) (node (lf 14966907023) (lf 1035951066443415606) (lf 14966907023) (lf 14966907023)) (node (lf 108807751488355205353373736) (lf 1130522264463933472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646727) (lf 3457383) (lf 6789149504627947126816) (lf 1646727)) (node (lf 11879702673) (lf 9371981911925203976236) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571222) (lf 8855446073854818779212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040911023) (lf 1044959921408114758) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 95666571755566) (lf 1153018272770555942) (lf 5838675991)) (node (lf 17248428193) (lf 9298167915131978907694) (lf 17248428193) (lf 17248428193)) (node (lf 1810637) (lf 8855464099248444571744) (lf 1810637) (lf 1810637)) (node (lf 16980549861) (lf 999876089398919180) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476967587) (lf 1026932871938015239) (lf 1153030369411907652) (lf 11476967587)) (node (lf 1663051) (lf 1080989262411497524) (lf 1663051) (lf 1663051)) (node (lf 843875) (lf 1022438071222370318) (lf 843875) (lf 843875)) (node (lf 2089087) (lf 8560117990604973473806) (lf 2089087) (lf 2089087))) (node (node (lf 11611234467) (lf 963864884029063212) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 1144046255204073526) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150666052579048063144) (lf 1022439172210409508) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 828744798835245078) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13624270987) (lf 3424627) (lf 990879885126238240) (lf 13624270987)) (node (lf 33538661834789) (lf 1116988373152989230) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 9298276018015710412876) (lf 14564384969) (lf 14564384969)) (node (lf 132507057856721) (lf 1022439175968505948) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 112159246352436) (lf 1153049059096592422) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 9372080992216517935150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321431) (lf 9371981942711529554020) (lf 15101321431) (lf 15101321431)) (node (lf 16712130775) (lf 5682272792713718054926) (lf 16712130775) (lf 16712130775))) (node (node (lf 1026915284316102818) (lf 1008926172358901850) (lf 8560262142076933308496) (lf 1026915284316102818)) (node (lf 51132727140365) (lf 1008908577555300406) (lf 51132727140365) (lf 51132727140365)) (node (lf 9003074085041039229124) (lf 1130517865746268182) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067233) (lf 1153042460416114702) (lf 17249067233) (lf 17249067233))) (node (node (lf 90673421238059478307651596) (lf 1080958476085542956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 8855401027962940342330) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 1022418282294476848) (lf 2056429) (lf 2056429)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 7231844337501482516506) (lf 1335431)) (node (lf 25841409253391) (lf 8043744281021662281772) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482329) (lf 9298185936127558189114) (lf 16443482329) (lf 16443482329)) (node (lf 7315693613) (lf 140752723574840) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 8560280130087163756576) (lf 9961448974183116652550)) (node (lf 16644513960) (lf 8855274920576303972398) (lf 16644513960) (lf 16644513960)) (node (lf 9224371956933029675210) (lf 9371981935014948159574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 811091) (lf 5903633720499123699724) (lf 811091) (lf 811091))) (node (node (lf 270359) (lf 131950455947318) (lf 936849882932019256) (lf 270359)) (node (lf 15503794375) (lf 1144016568389681204) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600517664) (lf 1022405085738827788) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141303956054201) (lf 8117261024846317568014) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2751782949) (lf 1117018060974129252) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 1080981565829988406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326217) (lf 7231844335302459260950) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1153035864151556122) (lf 1630343)) (node (lf 62125695688749) (lf 8486511174787770613804) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 8855401037858544992332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211047) (lf 17180680252) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 1008900883591462956) (lf 1044925280483246116) (lf 10805715087)) (node (lf 8523309111) (lf 9150548926545760272430) (lf 8523309111) (lf 8523309111)) (node (lf 16980353243) (lf 9371972930014716657754) (lf 16980353243) (lf 16980353243)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1035930175722176519) (lf 1044942872669356092) (lf 1318945)) (node (lf 7047159881) (lf 1008926169741606964) (lf 7047159881) (lf 7047159881)) (node (lf 141302345474209) (lf 1022401787338113038) (lf 141302345474209) (lf 141302345474209)) (node (lf 2072701) (lf 1153009475066789902) (lf 2072701) (lf 2072701))) (node (node (lf 15637749925) (lf 6862972516317008347180) (lf 15637749925) (lf 15637749925)) (node (lf 999913480043151502) (lf 1144037459110920246) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132506789404873) (lf 1044959918857977888) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 7674593214670058078230) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109962438246534) (lf 3391851) (lf 792721499374354464) (lf 109962438246534)) (node (lf 16174686381) (lf 9298276000423524368428) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 8486529206778466173004) (lf 1777753) (lf 1777753)) (node (lf 1974385) (lf 1022438075651555408) (lf 1974385) (lf 1974385))) (node (node (lf 1237126) (lf 981880385338818606) (lf 8117396146029278461990) (lf 1237126)) (node (lf 17181311136) (lf 9150611976940543574062) (lf 17181311136) (lf 17181311136)) (node (lf 53332690034775) (lf 8855473106447699329120) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523817079) (lf 1153029266142167052) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013887651) (lf 1080976069815566412) (lf 8191345268403510935620) (lf 12013887651)) (node (lf 14698520779) (lf 1080990361923141684) (lf 14698520779) (lf 14698520779)) (node (lf 1892579) (lf 1022401787874983958) (lf 1892579) (lf 1892579)) (node (lf 9445881521099734106334) (lf 1044913185855340558) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550791339) (lf 1035922479140732972) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078755344) (lf 7896125300132025040954) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9150666052578913616040) (lf 1022418281623388198) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 8191183113528157863958) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3408249) (lf 7674728328156437577760) (lf 1155085)) (node (lf 11363716797751741530148) (lf 918829986595913774) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043081) (lf 8412697199984778100822) (lf 136903762043081) (lf 136903762043081)) (node (lf 132507057660081) (lf 140752723869788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1319067) (lf 123151745187847) (lf 1153022671488221232) (lf 1319067)) (node (lf 125907840311491) (lf 119852807667764) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612375) (lf 9298276031209849946212) (lf 140202699612375) (lf 140202699612375)) (node (lf 1144050661371723990) (lf 6493929531958414721038) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1368103) (lf 1117012563415990362) (lf 1153042464845299792) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1116994970222805046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003074083391570215076) (lf 1130525562327777302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050865) (lf 5903651740395191353366) (lf 17249050865) (lf 17249050865))) (node (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 8265123232001670463546) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 1022425978875985968) (lf 2056431) (lf 2056431)) (node (lf 3260741) (lf 8560226081394077073430) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 106663500660870) (lf 3178841) (lf 8191075029336124031002) (lf 106663500660870)) (node (lf 97318524477583) (lf 8855401020266358947884) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482309) (lf 9298194943326812946490) (lf 16443482309) (lf 16443482309)) (node (lf 16175177957) (lf 124807857881148) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 112159246352389) (lf 6789194542823244169252) (lf 1187857)) (node (lf 102816351084699) (lf 7896125293534955274286) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 9298276023513268551766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056437) (lf 6051252709085342334988) (lf 2056437) (lf 2056437))) (node (node (lf 778273) (lf 138546787041285) (lf 8560172056890246201400) (lf 778273)) (node (lf 15503909063) (lf 1026932871938015284) (lf 15503909063) (lf 15503909063)) (node (lf 141302345490653) (lf 1022418279878557708) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445854497302812229816) (lf 6051252710184853962766) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288670245) (lf 1117019160485757030) (lf 3288670245) (lf 3288670245)) (node (lf 14966988999) (lf 1008926169741606966) (lf 14966988999) (lf 14966988999)) (node (lf 66527500755017) (lf 1022418281220735008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293453) (lf 8117288050842128351254) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3375461) (lf 1153043560733065242) (lf 335889)) (node (lf 62125695672337) (lf 9371954890327439704108) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 8412697194487219961932) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449927727) (lf 1022438074846249028) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 1080958476085460999) (lf 8191345250811324891172) (lf 11879456909)) (node (lf 450607) (lf 8412697177994545545262) (lf 450607) (lf 450607)) (node (lf 16980353243) (lf 9371981937213971415130) (lf 16980353243) (lf 16980353243)) (node (lf 8121131109) (lf 7969786150348663422988) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319057) (lf 1135009369739460666) (lf 1044949469739221052) (lf 1319057)) (node (lf 15638012103) (lf 1144034160575987764) (lf 15638012103) (lf 15638012103)) (node (lf 141302345375905) (lf 1022413881966198798) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050138345532) (lf 8117315068041846112270) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8560118009301034123428) (lf 8264925065921484406828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770662473870) (lf 1135032458745249846) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905372803301) (lf 1022418281489170468) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 1153012774138593302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 8117360113933724549152) (lf 5033271307)) (node (lf 1466419) (lf 837765192095268910) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 9371972922318135263308) (lf 66526426882073) (lf 66526426882073)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893719) (lf 1080959577141149742) (lf 1153030367398641702) (lf 5972893719)) (node (lf 13356277955) (lf 9150620984139798331438) (lf 13356277955) (lf 13356277955)) (node (lf 6510338135) (lf 9150666047623862812768) (lf 6510338135) (lf 6510338135)) (node (lf 8523800679) (lf 1153035863212032012) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 981902375571374166) (lf 8560226107782356140102) (lf 55528894308389)) (node (lf 1663115) (lf 1135039055815114804) (lf 1663115) (lf 1663115)) (node (lf 57731139018789) (lf 1022408384944848918) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678942) (lf 8117504219226196017166) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1417261) (lf 1144008871808237612) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 8486421110491804434490) (lf 15101206733) (lf 15101206733)) (node (lf 909411) (lf 1022425978204897318) (lf 909411) (lf 909411)) (node (lf 3359035) (lf 972859988790181910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887797121270329483268) (lf 3506553) (lf 8191246169420499304480) (lf 9887797121270329483268)) (node (lf 3825655831) (lf 1026916379263418414) (lf 3825655831) (lf 3825655831)) (node (lf 136904298930377) (lf 9298140915524447191126) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303419117745) (lf 140752723886174) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1810587) (lf 138547525812276) (lf 140749300006960) (lf 1810587)) (node (lf 15369576645) (lf 136347495350324) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 9298240003512342544486) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164312) (lf 7674521152677973508110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 56628540203047) (lf 1144034161180262490) (lf 8191345279398627213400) (lf 56628540203047)) (node (lf 121510062301381) (lf 981896874993221686) (lf 121510062301381) (lf 121510062301381)) (node (lf 108203214782563847118798886) (lf 1022407285701640218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17248952545) (lf 7305604289999667413014) (lf 17248952545) (lf 17248952545))) (node (node (lf 1062946280693907620) (lf 8486340038001930223660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 9150566947541339553850) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 1022439173015715888) (lf 1859755) (lf 1859755)) (node (lf 3211591) (lf 8560262110191096102934) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 8560289131788860375062) (lf 90119)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 8855446063959214129210) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 101161714024504) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 3416479) (lf 8560226086891635212320) (lf 13758505101)) (node (lf 1515577) (lf 1144009971319881774) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445818464106941382832) (lf 5534662810227242549260) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1810573) (lf 119855827861558) (lf 8117540266714912718896) (lf 1810573)) (node (lf 56630687883331) (lf 981886979388424244) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 9298276037806919712880) (lf 53332690018337) (lf 53332690018337)) (node (lf 141303956299961) (lf 1153003977508569102) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 127005338427555) (lf 1080987063388209159) (lf 1153049062452035672) (lf 127005338427555)) (node (lf 130306960629957) (lf 1117004865827602486) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8559982887014198624278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3440987) (lf 8560117997202043240474) (lf 122887)) (node (lf 8781442908838841073806) (lf 8412697176895033917484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 9298276008120105762874) (lf 48934106587207) (lf 48934106587207)) (node (lf 15906676941) (lf 120952923586620) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 837764092583575559) (lf 828752495416639524) (lf 2214731789)) (node (lf 33539064504365) (lf 9150503890549486485550) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 8855446081551400173658) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651))) (node (node (lf 6375563279) (lf 963872580610506757) (lf 8191345261806441168952) (lf 6375563279)) (node (lf 5973286983) (lf 1144026463994478644) (lf 5973286983) (lf 5973286983)) (node (lf 141302345490641) (lf 1022431474018287628) (lf 141302345490641) (lf 141302345490641)) (node (lf 1040507) (lf 7231844330904412749838) (lf 1040507) (lf 1040507))) (node (node (lf 7046897705) (lf 1144046255204073479) (lf 7046897705) (lf 7046897705)) (node (lf 14966939847) (lf 1135026961187029046) (lf 14966939847) (lf 14966939847)) (node (lf 66528037642313) (lf 1022431475360464928) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293455) (lf 7969732112650693017622) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 8191093047033168429088) (lf 79791760605869320014184452)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194287) (lf 1022435875957178438) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252850316) (lf 1135001673158066220) (lf 792724797909237798) (lf 7674638256168252850316)) (node (lf 12416589985) (lf 9371927869829187059758) (lf 12416589985) (lf 12416589985)) (node (lf 15101305037) (lf 9372063002007264231514) (lf 15101305037) (lf 15101305037)) (node (lf 16980582645) (lf 8117396131735627300876) (lf 16980582645) (lf 16980582645))) (node (node (lf 2617548835) (lf 981896878013235276) (lf 999920069864292412) (lf 2617548835)) (node (lf 15638077641) (lf 1135030259721961524) (lf 15638077641) (lf 15638077641)) (node (lf 9445746397715736690848) (lf 1022425976594284558) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1153060609606975708) (lf 1153018271159943182) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959808043) (lf 9371729710346070769708) (lf 3959808043) (lf 3959808043)) (node (lf 53331750395921) (lf 1144040757645852726) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905372803273) (lf 1022431475628900388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522861) (lf 8191147084731138834454) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13624254603) (lf 3539313) (lf 8560118000500578123808) (lf 13624254603)) (node (lf 12550824099) (lf 1026916379263402030) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 9150666036628746534988) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 132507192074449) (lf 1044959922616074328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107127827) (lf 1144009971319816197) (lf 8191345251910836518950) (lf 6107127827)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9372081019704308629600) (lf 8523604055) (lf 8523604055)) (node (lf 7986667575) (lf 1153042460281896972) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692565667) (lf 1117010364392734806) (lf 1153049061244076102) (lf 125905692565667)) (node (lf 42336231399437) (lf 918836583665713206) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307766132901) (lf 1022424877619511318) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067257) (lf 8560262105793049591822) (lf 17249067257) (lf 17249067257))) (node (node (lf 33538124849165) (lf 1008900880973873196) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 8043744288718243676218) (lf 16175079633) (lf 16175079633)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309885) (lf 8117450180428713984022) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 6493974574551758274586) (lf 548883)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 1810643) (lf 8486529196882861523002) (lf 1810643) (lf 1810643)) (node (lf 7584194605) (lf 1022438074040942648) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3539325) (lf 8560262115688654241824) (lf 1171471)) (node (lf 11511025036863824265240) (lf 8264979110216524578862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 9371972927815693402198) (lf 122610379350171) (lf 122610379350171)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 270363) (lf 126452897726518) (lf 1153042462697816112) (lf 270363)) (node (lf 13490512067) (lf 1080966172666970164) (lf 13490512067) (lf 13490512067)) (node (lf 53332555735073) (lf 1022395190134030348) (lf 53332555735073) (lf 53332555735073)) (node (lf 136905641238713) (lf 7305604285601620901902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035923583082487942) (lf 1144037459715145824) (lf 1153049062854688862) (lf 1035923583082487942)) (node (lf 8117504253868195217548) (lf 1008923970718318646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 1022438072027676698) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3195229) (lf 1044919782925107226) (lf 1171591)) (node (lf 1450033) (lf 9298140892434703007788) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8265105227498765598796) (lf 47834326425623) (lf 47834326425623)) (node (lf 15906480301) (lf 138003608223804) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 981879282806915079) (lf 936838887815741476) (lf 5436088337)) (node (lf 1423205656064114732) (lf 8265105211006091182126) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 139103322218715) (lf 8486529214475047567450) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056371) (lf 1153009474932572172) (lf 2056371) (lf 2056371))) (node (node (lf 778263) (lf 1008908580172857402) (lf 1153049060304551992) (lf 778263)) (node (lf 7047028805) (lf 1117010363385823284) (lf 7047028805) (lf 7047028805)) (node (lf 141302345474265) (lf 1044959917515800588) (lf 141302345474265) (lf 141302345474265)) (node (lf 2089211) (lf 8117288046444081840142) (lf 2089211) (lf 2089211))) (node (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 16040648847) (lf 1080987063388209206) (lf 16040648847) (lf 16040648847)) (node (lf 132506789404901) (lf 1022438072430329888) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211553) (lf 6494001593950499291158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384593) (lf 3228009) (lf 8560036935707285307424) (lf 1384593)) (node (lf 16174686383) (lf 9150666019036560490540) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 9150593979034708475980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089199) (lf 140752723689542) (lf 2089199) (lf 2089199))) (node (node (lf 5838659603) (lf 837765197262700590) (lf 828753594928267302) (lf 5838659603)) (node (lf 12349472928) (lf 9371954891426951331886) (lf 12349472928) (lf 12349472928)) (node (lf 2072797) (lf 9150612004428334268512) (lf 2072797) (lf 2072797)) (node (lf 2072821) (lf 1044912086343712780) (lf 2072821) (lf 2072821))) (node (node (lf 12013838499) (lf 1026932874287022156) (lf 8191291225207982391364) (lf 12013838499)) (node (lf 6107537483) (lf 1117018059967332404) (lf 6107537483) (lf 6107537483)) (node (lf 811075) (lf 1022439170734014478) (lf 811075) (lf 811075)) (node (lf 14093884496544902529118) (lf 972855590743670798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550774955) (lf 981879282806980652) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078755400) (lf 1135043453861691446) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855486620552901755048) (lf 1044959919126413348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375413) (lf 7674674279463350894614) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476885643) (lf 3506547) (lf 999887084515196960) (lf 11476885643)) (node (lf 33538930286629) (lf 1135002771930906670) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 9372062994310682837068) (lf 16711885015) (lf 16711885015)) (node (lf 132507057856689) (lf 1130525567025397852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111115) (lf 117656804573236) (lf 828759092486406192) (lf 14698111115)) (node (lf 11953940561512800755716) (lf 102258474139700) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202833862871) (lf 9150666049822886068324) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783975) (lf 5903633721598635327502) (lf 17114783975) (lf 17114783975))) (node (node (lf 125355601207458) (lf 1026940570868416602) (lf 1153040265822011472) (lf 125355601207458)) (node (lf 51132458639373) (lf 1026922976333217846) (lf 51132458639373) (lf 51132458639373)) (node (lf 9003074085041039229092) (lf 1022435872735952918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224751857) (lf 8560289127390813863950) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 90673421238057828838834188) (lf 1116987273641377836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353741) (lf 9150548933142830039098) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 96763667513392) (lf 1941707) (lf 1941707)) (node (lf 3178821) (lf 1153030366324899862) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 7305631313796454940698) (lf 1335435)) (node (lf 3154436111) (lf 8265105209906579554348) (lf 3154436111) (lf 3154436111)) (node (lf 1810649) (lf 9371972912422530613306) (lf 1810649) (lf 1810649)) (node (lf 8389501005) (lf 107758783856700) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 3441023) (lf 1153042461624074272) (lf 11745239183)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 9150666042126304673878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 679987) (lf 8191029985643268849676) (lf 679987) (lf 679987))) (node (node (lf 6375612439) (lf 136347495350277) (lf 999900278654730296) (lf 6375612439)) (node (lf 14430036163) (lf 963882476215304244) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600452128) (lf 1022407284762116108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 136904835801273) (lf 8191048001141289992206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288670247) (lf 1135032459483644004) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 1117010363385823286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642343) (lf 1022407286104293408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139271) (lf 3473761) (lf 8191327230915257237530) (lf 139271)) (node (lf 62125695688745) (lf 8855446056262632734764) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 9150548943038434689100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523751535) (lf 17181728828) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 1026915279751708679) (lf 140748494700580) (lf 11879456911)) (node (lf 483375) (lf 9298122879135705120814) (lf 483375) (lf 483375)) (node (lf 1810651) (lf 8855473103149164445786) (lf 1810651) (lf 1810651)) (node (lf 9224480056518695862450) (lf 8191093036038052151308) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830169) (lf 1035930177937129530) (lf 972891874627551292) (lf 6509830169)) (node (lf 13490512069) (lf 1080983764853276724) (lf 13490512069) (lf 13490512069)) (node (lf 141302345441489) (lf 1022405085873045518) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020088513050675347548) (lf 738668408241160206) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416589993) (lf 7527055302971760164908) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074081079438) (lf 1035953265466703926) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132506789404841) (lf 140752723378208) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 8117315072439892623382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3457387) (lf 7231916398394055458848) (lf 1138699)) (node (lf 16174686377) (lf 9372062976718496792620) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348809) (lf 8855464088253328293964) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856913457) (lf 1130524466708447312) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14362534022) (lf 1008901983103090734) (lf 8560118003799113007142) (lf 14362534022)) (node (lf 140749837828256) (lf 9298185929530488422446) (lf 140749837828256) (lf 140749837828256)) (node (lf 69825498701915) (lf 9150621011627589025888) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121147495) (lf 1153030365653811212) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 1117004866834595916) (lf 1153042464039993412) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 1117019159478976564) (lf 13758980235) (lf 13758980235)) (node (lf 1859779) (lf 1022405086409916438) (lf 1859779) (lf 1859779)) (node (lf 1153061709118619886) (lf 140747018305550) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12550758563) (lf 1080958476085526572) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473473078722576) (lf 8043699252721969889338) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 909421) (lf 91266109374502) (lf 909421) (lf 909421)) (node (lf 3227961) (lf 8560117995003019984918) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9887652990688889487364) (lf 3424633) (lf 8117450185926272122912) (lf 9887652990688889487364)) (node (lf 11363716799950764785700) (lf 963865983540707374) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272265) (lf 8486484176279750525014) (lf 15101272265) (lf 15101272265)) (node (lf 141303419314385) (lf 140754334482524) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805797005) (lf 123154362794036) (lf 936845484885508144) (lf 10805797005)) (node (lf 15369543875) (lf 123151745204276) (lf 15369543875) (lf 15369543875)) (node (lf 17114587355) (lf 9372063007504822370404) (lf 17114587355) (lf 17114587355)) (node (lf 2039929) (lf 6789077437138304417806) (lf 2039929) (lf 2039929))) (node (node (lf 56628003282983) (lf 1135026961925505114) (lf 8560289163674697580624) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 1135009369000722486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 6493947550754970746902) (lf 17249050849) (lf 17249050849))) (node (node (lf 130304007577765) (lf 7896044227642150830124) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 8412697184591615311930) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091)) (node (lf 3293509) (lf 1153035863883120662) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 106501) (lf 3227993) (lf 8560009910810986151962) (lf 106501)) (node (lf 131403519221903) (lf 9150548925446248644652) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810629) (lf 9371981919621785370682) (lf 1810629) (lf 1810629)) (node (lf 16980517101) (lf 114355853721660) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 117656804573189) (lf 7969786163542802956324) (lf 1140973581)) (node (lf 137451504287914) (lf 8043699246124900122670) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 9372062999808240975958) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 1812127759) (lf 138546787041287) (lf 1153030368606601272) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1035940071326974004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212065) (lf 76972458213388) (lf 123710025212065) (lf 123710025212065)) (node (lf 9187586568371679461560) (lf 6125039686479826386958) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3825541157) (lf 1135033558995271782) (lf 3825541157) (lf 3825541157)) (node (lf 14027382927) (lf 1026940568519524406) (lf 14027382927) (lf 14027382927)) (node (lf 66527500754985) (lf 87967574491168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326221) (lf 8191075027137100775446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3391845) (lf 1153049058291286042) (lf 598033)) (node (lf 11215841098488869093392) (lf 8486529189186280128556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 8486484170782192386124) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523735087) (lf 1022439174357893188) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 1080958477629521964) (lf 8560280132286187012132) (lf 14026940557)) (node (lf 8523276335) (lf 8486484154289517969454) (lf 8523276335) (lf 8523276335)) (node (lf 15101305037) (lf 9150666044325327929434) (lf 15101305037) (lf 15101305037)) (node (lf 8121131061) (lf 8191147079233580695564) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813457) (lf 1144016568389681157) (lf 140751447654460) (lf 15100813457)) (node (lf 14027399365) (lf 1026943867054456884) (lf 14027399365) (lf 14027399365)) (node (lf 9445746397716005191888) (lf 1022418280012775438) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 114852565098911132447113276) (lf 1153012773601722382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400875) (lf 8412499018511429255212) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1144039658134208566) (lf 1712209) (lf 1712209)) (node (lf 132506789388489) (lf 90166597746724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 792716001816215574) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1812062219) (lf 3408241) (lf 8191147090228696973344) (lf 1812062219)) (node (lf 3691421747) (lf 918829986595897390) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 8855473095452583051340) (lf 66526963769417) (lf 66526963769417)) (node (lf 13577312605488510992432) (lf 140752723771472) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825475609) (lf 1116988374160179246) (lf 8117504232420335550502) (lf 3825475609)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 8523620447) (lf 9298240000213807661152) (lf 8523620447) (lf 8523620447)) (node (lf 8523800663) (lf 8117540246923703418892) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 1008923973335646294) (lf 1153040265150922822) (lf 55528894341157)) (node (lf 14698504387) (lf 1144046255204073524) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076773038304280644) (lf 1022413882503069718) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002337) (lf 8191291195521168441358) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 26941055131661) (lf 837764092583657516) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 8855355991966666555450) (lf 16174948557) (lf 16174948557)) (node (lf 909387) (lf 1022431475763118118) (lf 909387) (lf 909387)) (node (lf 3440955) (lf 990874387568099350) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11610988683) (lf 3187075) (lf 1153030366995988512) (lf 11610988683)) (node (lf 31339772698647) (lf 1035923578652377134) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 9371927891819419615318) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445818464107210014928) (lf 140754334498910) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832328845) (lf 139647037456436) (lf 1153030368069730352) (lf 14832328845)) (node (lf 15369609413) (lf 138546787041332) (lf 15369609413) (lf 15369609413)) (node (lf 53332690051161) (lf 9372026979807314968678) (lf 53332690051161) (lf 53332690051161)) (node (lf 13872496543863466164280) (lf 7969669057857863204878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88858040197222780681601030) (lf 1026943867054456839) (lf 8560280160873489334360) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 1008918473160097846) (lf 130306155323589) (lf 130306155323589)) (node (lf 108203214782563297027211302) (lf 1022408385213284378) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9482770506747171700960) (lf 7674539171474529533974) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8707655931444491223180) (lf 8855274919476792344620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 9298140900131284402234) (lf 6107586579) (lf 6107586579)) (node (lf 2056395) (lf 1130525564072607792) (lf 2056395) (lf 2056395)) (node (lf 3260743) (lf 1153040261929697302) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286727) (lf 3490125) (lf 1153043560464629782) (lf 286727)) (node (lf 26941189349415) (lf 8265060173910305767468) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134467) (lf 9150593969139103825978) (lf 14430134467) (lf 14430134467)) (node (lf 7584194661) (lf 1022424879901212728) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 3441021) (lf 1153035864554209312) (lf 112711552868493)) (node (lf 66524279136309) (lf 7527109347266800336942) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 9371954913417183887446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445818463007429755056) (lf 5903597691702104670220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120957017735308) (lf 123154362794038) (lf 8191327243009885143088) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 1008908577555300404) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332689952801) (lf 9372063014101892137072) (lf 53332689952801) (lf 53332689952801)) (node (lf 136905775456473) (lf 5903651735997144842254) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 783718705347707014) (lf 1080987064931844192) (lf 8560289170271767347292) (lf 783718705347707014)) (node (lf 130305886822541) (lf 1135019264605519926) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3383707) (lf 1153006177068728342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3473755) (lf 936833390257602586) (lf 188423)) (node (lf 1071953480082866318) (lf 8486484153190006341676) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 52232775721031) (lf 9372062984415078187066) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906676909) (lf 124809334456380) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 918828887084204039) (lf 7674674287159932289060) (lf 3288473613)) (node (lf 68723570860085) (lf 9298077843139431333934) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489067596) (lf 9150593986731289870426) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 778267) (lf 963872580610506759) (lf 8560280143281303289912) (lf 778267)) (node (lf 7047028807) (lf 981902372551442484) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 1022435872064864268) (lf 123710025113761) (lf 123710025113761)) (node (lf 1007707) (lf 7305631307199385174030) (lf 1007707) (lf 1007707))) (node (node (lf 11342766245) (lf 1144046255808168048) (lf 11342766245) (lf 11342766245)) (node (lf 13624729743) (lf 1144034160575987766) (lf 13624729743) (lf 13624729743)) (node (lf 66528037642281) (lf 1130517866417356832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162391) (lf 8117306065240637866006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187975) (lf 3408231) (lf 8560027928508030550048) (lf 1187975)) (node (lf 132503030849709) (lf 8855473077860397006892) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 8412724216084984234060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114718439) (lf 1022438074980466758) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 1144008871808172039) (lf 8117360117232259432486) (lf 1812127763)) (node (lf 17248493745) (lf 8486511175887282241582) (lf 17248493745) (lf 17248493745)) (node (lf 16980386013) (lf 9372081016405773746266) (lf 16980386013) (lf 16980386013)) (node (lf 16712114405) (lf 936825693676208140) (lf 16712114405) (lf 16712114405))) (node (node (lf 2886000675) (lf 1008918473160097799) (lf 1044956066809086012) (lf 2886000675)) (node (lf 15638143177) (lf 1144037459110920244) (lf 15638143177) (lf 15638143177)) (node (lf 9445746396616225063072) (lf 1022431474152505358) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 1153060609606910172) (lf 828740400788733966) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3154468875) (lf 94561624293420) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418129) (lf 1117024657037197366) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905372803241) (lf 1022435873675477028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211569) (lf 8560081966206000955414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10403045515) (lf 3359091) (lf 936836688792485920) (lf 10403045515)) (node (lf 12483715234) (lf 1035923578652360750) (lf 12483715234) (lf 12483715234)) (node (lf 12691900407449987383320) (lf 9298239989218691383372) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303419363537) (lf 140752723837016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6107127819) (lf 1144009971924451374) (lf 1153042462026727462) (lf 6107127819)) (node (lf 55530505183301) (lf 9298276001523035996206) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195735) (lf 9150621013826612281444) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114800375) (lf 1153043559793541132) (lf 17114800375) (lf 17114800375))) (node (node (lf 125905692598437) (lf 1135024762902249558) (lf 8117540284307098763344) (lf 125905692598437)) (node (lf 51132727140421) (lf 963872580610506806) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108474179749) (lf 1022425977131155478) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358904033) (lf 1153040261392826382) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 90673421238059478307651620) (lf 1026915279751790636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 8265105217603160948794) (lf 15101206673) (lf 15101206673)) (node (lf 1958125) (lf 140752723427366) (lf 1958125) (lf 1958125)) (node (lf 3244351) (lf 8191237156723686408214) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 6789122479731647971354) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 9298077842039919706156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728709) (lf 8855464078357723643962) (lf 1728709) (lf 1728709)) (node (lf 8389501029) (lf 1130525564609478712) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154255887) (lf 3359103) (lf 1153040262600785952) (lf 3154255887)) (node (lf 11511308765289750265880) (lf 8412553062806469427246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245066907) (lf 8855473100950141190230) (lf 122610245066907) (lf 122610245066907)) (node (lf 974931) (lf 1152999579327774732) (lf 974931) (lf 974931))) (node (node (lf 6375612443) (lf 131948911968261) (lf 1153043562209460272) (lf 6375612443)) (node (lf 118210990497987) (lf 1116994970222805044) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332287299617) (lf 1022399588180606988) (lf 53332287299617) (lf 53332287299617)) (node (lf 141303956185305) (lf 7674539167076483022862) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1035923583015338118) (lf 1035953267681312868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 1026938369496236086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1022439171539320858) (lf 1908841) (lf 1908841)) (node (lf 3260681) (lf 6789122477532624715798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3318163) (lf 140747823611930) (lf 1237127)) (node (lf 26941189365801) (lf 9371927868729675431980) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 8412679180088710447180) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298240007367613317292) (lf 127550328954940) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219409) (lf 981879285827190828) (lf 972867685371576356) (lf 5436219409)) (node (lf 3959873583) (lf 8486466139891008454702) (lf 3959873583) (lf 3959873583)) (node (lf 15101305051) (lf 8855464095949909688410) (lf 15101305051) (lf 15101305051)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795))) (node (node (lf 778255) (lf 1026922978682372154) (lf 936856480001851452) (lf 778255)) (node (lf 5973352521) (lf 1135024762163740724) (lf 5973352521) (lf 5973352521)) (node (lf 141302345474257) (lf 140752723214348) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056411) (lf 8191075022739054264334) (lf 2056411) (lf 2056411))) (node (node (lf 11879653541) (lf 783720896652492844) (lf 11879653541) (lf 11879653541)) (node (lf 16040845455) (lf 1117015860944044086) (lf 16040845455) (lf 16040845455)) (node (lf 136904835916005) (lf 1022439171941974048) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244321) (lf 6789149499130388987926) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646737) (lf 3309929) (lf 1153012774809681952) (lf 1646737)) (node (lf 11879686313) (lf 9298239971626505338924) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061472918) (lf 9298167931624653324364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114718383) (lf 1022435876628267088) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838921751) (lf 918829990555516974) (lf 7305739406784581795878) (lf 5838921751)) (node (lf 17181376688) (lf 8486529190285791756334) (lf 17181376688) (lf 17181376688)) (node (lf 16980353229) (lf 9298185957018279116896) (lf 16980353229) (lf 16980353229)) (node (lf 2007269) (lf 140746884087820) (lf 2007269) (lf 2007269))) (node (node (lf 11476983971) (lf 1035940073541779532) (lf 1153035866970128452) (lf 11476983971)) (node (lf 1679563) (lf 1135032458745249844) (lf 1679563) (lf 1679563)) (node (lf 811043) (lf 1044959917650018318) (lf 811043) (lf 811043)) (node (lf 141304358953183) (lf 990869989521588238) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11611234443) (lf 1008900880973856812) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632368042000) (lf 1144050653250650166) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9150634525732254580904) (lf 140752723410980) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 7969822184643240591382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624369291) (lf 3252619) (lf 1044923081459990560) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1144009971319865390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 9372081008709192351820) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303419347153) (lf 1044959922884509788) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698373275) (lf 119852807651333) (lf 7674674293757002055728) (lf 14698373275)) (node (lf 13490495683) (lf 112155286749236) (lf 13490495683) (lf 13490495683)) (node (lf 17114603743) (lf 9298240002412830916708) (lf 17114603743) (lf 17114603743)) (node (lf 17114783959) (lf 6051207674188580175886) (lf 17114783959) (lf 17114783959))) (node (node (lf 125355869642914) (lf 1035947770123173978) (lf 8191345275000580702288) (lf 125355869642914)) (node (lf 100344827939109294114947140) (lf 1035930175722176566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8707908163813707907236) (lf 1022438071759241238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249050873) (lf 1153043559927758862) (lf 17249050873) (lf 17249050873))) (node (node (lf 97318390292645) (lf 1135001672419295276) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 9298122885732774887482) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 124806381404208) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 8117504223624242528278) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 7674566195271317061658) (lf 1597579)) (node (lf 97318524510375) (lf 8412679162496524402732) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777861) (lf 8855473085556978401338) (lf 1777861) (lf 1777861)) (node (lf 8389500973) (lf 124807723647036) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 3473791) (lf 1153043561135718432) (lf 11745222795)) (node (lf 4094124059) (lf 9297996778346138517550) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956933029609626) (lf 9298239994716249522262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 111830139851395718072385586) (lf 1153003977374351372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270351) (lf 136347495350279) (lf 7674728341350577111096) (lf 270351)) (node (lf 15503777987) (lf 981896874993221684) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738332016672) (lf 1022408384273760268) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9445854497302812360920) (lf 8559982882616152113166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825541159) (lf 1144039658738401380) (lf 3825541159) (lf 3825541159)) (node (lf 14966989003) (lf 1135024762163740726) (lf 14966989003) (lf 14966989003)) (node (lf 62129454243913) (lf 1022408385615937568) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335879) (lf 3490145) (lf 8191345245313766752282) (lf 335879)) (node (lf 62125695688721) (lf 9150593961442522431532) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110882003) (lf 9298122895628379537484) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584210991) (lf 1022425980218163268) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 1035922479140667399) (lf 8560226089090658467876) (lf 14026940559)) (node (lf 8523309103) (lf 9371909855430677545006) (lf 8523309103) (lf 8523309103)) (node (lf 139103053766861) (lf 9150621008329054142554) (lf 139103053766861) (lf 139103053766861)) (node (lf 2007157) (lf 1153011673955860492) (lf 2007157) (lf 2007157))) (node (node (lf 6509830161) (lf 1080966174210916410) (lf 990906273405468732) (lf 6509830161)) (node (lf 14027399367) (lf 1117012562409111604) (lf 14027399367) (lf 14027399367)) (node (lf 123709622460577) (lf 1022407284896333838) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347516) (lf 8560027918612425900046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15637815465) (lf 7895990184446622285868) (lf 15637815465) (lf 15637815465)) (node (lf 1071978771065159822) (lf 1080989262411497526) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136904835915977) (lf 1022408385884373028) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 8191102048734865047574) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3506539) (lf 7674638256163890004000) (lf 1006739467)) (node (lf 16174686353) (lf 9372080991117006307372) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 9150611993433217990732) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856716849) (lf 1022439175163199568) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 1026916381612605486) (lf 1153022670817132582) (lf 2214797335)) (node (lf 140749837828256) (lf 9371972905825460846638) (lf 140749837828256) (lf 140749837828256)) (node (lf 6510338139) (lf 9298194964217533874272) (lf 6510338139) (lf 6510338139)) (node (lf 8121147479) (lf 8191291194421656813580) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 1135019265344110668) (lf 1153043563551637572) (lf 1351717)) (node (lf 1663171) (lf 1144040757645852724) (lf 1663171) (lf 1663171)) (node (lf 1859747) (lf 1130491477466808342) (lf 1859747) (lf 1859747)) (node (lf 1153061709118619870) (lf 7674728318260832927758) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12550758539) (lf 1116987273641361452) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 8265060181606887161914) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 893003) (lf 124805710315558) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 1153022669743390742) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9887797105876965343236) (lf 3449251) (lf 8191237162221244547104) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 981880382318624814) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 8855419057754612645974) (lf 16711950553) (lf 16711950553)) (node (lf 141303419314353) (lf 1044959923018727518) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832378011) (lf 131950455947316) (lf 972874282441343024) (lf 14832378011)) (node (lf 13758963909) (lf 125351036895284) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 9372081021903331885156) (lf 17114587351) (lf 17114587351)) (node (lf 66528305946681) (lf 675618013457858574) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 56628540153895) (lf 1144034160575987717) (lf 1153043564356943952) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 1144016568389681206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273252903) (lf 140752723296278) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249018097) (lf 693636810013884438) (lf 17249018097) (lf 17249018097))) (node (node (lf 130304007577741) (lf 8043618180232095678508) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609772716176) (lf 8486484160886587736122) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958059) (lf 1022435874480783408) (lf 1958059) (lf 1958059)) (node (lf 3342661) (lf 8117540252421261557782) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 303109) (lf 3277145) (lf 1153009475872096282) (lf 303109)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007237) (lf 9150666026733141884986) (lf 2007237) (lf 2007237)) (node (lf 16175177933) (lf 124808529051708) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 139647037456389) (lf 8191147092427720228900) (lf 2214731791)) (node (lf 137451504287898) (lf 8265060175009817395246) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332555817037) (lf 9372081014206750490710) (lf 53332555817037) (lf 53332555817037)) (node (lf 2007251) (lf 720652910220017676) (lf 2007251) (lf 2007251))) (node (node (lf 221207) (lf 138547525812278) (lf 8117504242315940200504) (lf 221207)) (node (lf 1646665) (lf 1080976068271767604) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 124803965485068) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445854497302006923448) (lf 6493974567954688507918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 16040845521) (lf 1035947767908483126) (lf 16040845521) (lf 16040845521)) (node (lf 66528037642341) (lf 124805307662368) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162383) (lf 8560009908611962896406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3424613) (lf 738678303845810208) (lf 335897)) (node (lf 91882494582086001678942224) (lf 8855464070661142249516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 8855419052257054507084) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 1116987273641295879) (lf 1153042461892509732) (lf 11879587985)) (node (lf 1040439) (lf 8855419035764380090414) (lf 1040439) (lf 1040439)) (node (lf 16980386013) (lf 9298239996915272777818) (lf 16980386013) (lf 16980386013)) (node (lf 8389566565) (lf 1153018271025725452) (lf 8389566565) (lf 8389566565))) (node (node (lf 1843361) (lf 1144016568389681159) (lf 990910671452045372) (lf 1843361)) (node (lf 14564270277) (lf 1035951066443415604) (lf 14564270277) (lf 14564270277)) (node (lf 8302034753247350751392) (lf 78071969841166) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224719085) (lf 792711603769704462) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 1080990361923141686) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789388457) (lf 124805576097828) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 8560081971703559094304) (lf 9597722763)) (node (lf 3959857203) (lf 963865983540690990) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 9150621000632472748108) (lf 66526963769369) (lf 66526963769369)) (node (lf 13577312605488510795824) (lf 1022438076188426328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 1135002771930857477) (lf 8560226090190170095654) (lf 5972959257)) (node (lf 13624729795) (lf 9371981913024715604014) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 9372026976508780085344) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523800631) (lf 8191327223218675843084) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 1026938371845161046) (lf 8191345269503022563398) (lf 88253503491431971867082756)) (node (lf 14698504331) (lf 1135043453861691444) (lf 14698504331) (lf 14698504331)) (node (lf 107598678076773038304280612) (lf 1022418280549646358) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067261) (lf 1153035863346249742) (lf 17249067261) (lf 17249067261))) (node (node (lf 33538393350181) (lf 918828887084285996) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432081) (lf 9150503897146556252218) (lf 14027432081) (lf 14027432081)) (node (lf 909355) (lf 1022435873809694758) (lf 909355) (lf 909355)) (node (lf 3473723) (lf 999881586957058070) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13758472331) (lf 3219847) (lf 7969930276531855818784) (lf 13758472331)) (node (lf 3691405351) (lf 1080959575597170734) (lf 3691405351) (lf 3691405351)) (node (lf 1794139) (lf 8412724221582542372950) (lf 1794139) (lf 1794139)) (node (lf 9445818464107210014896) (lf 140753058463843) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1319053) (lf 102263641554998) (lf 8117504237917893689392) (lf 1319053)) (node (lf 1026932878649893058) (lf 139646432886836) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332690051153) (lf 9298276032309361573990) (lf 53332690051153) (lf 53332690051153)) (node (lf 13872496543863466033208) (lf 8117243010447808053262) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88859811084653856798556166) (lf 1026943869403299936) (lf 1153042465382170712) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1026932871938015286) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 1022413882771505178) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162371) (lf 7969687076654419230742) (lf 3162371) (lf 3162371))) (node (node (lf 1062946280693907596) (lf 9150422824656682041388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761491) (lf 9371927876426256826426) (lf 1761491) (lf 1761491)) (node (lf 2056363) (lf 1044959919931719728) (lf 2056363) (lf 2056363)) (node (lf 3293511) (lf 8191345243114743496726) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p38317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d4966c0c300a54b2e3f587e2a593091411152c785722d82962c245044d4ae6431884aa4db0ac457d521f8dba13943a6429d853a200e91b8b60889f0ae4587429d853a2cdc27a829d166e17b42f58401096a124a14ec44f053a2c3c401875f16be487c44088911042221c43b886b0e5249b45908625169a152435f92b909a213dc59680e907f6121295cc7290bd6179c3ad86d10dde2bec596826307f61a5a936c29d161e200c3af8b5f243e22044488821069a208a90fc7290c0a1cd439d86bf05522d3431389d6a42b0fec269848290471ca407484d7090d200e3b58b430942127c5af862916410a7696292b916be2cdc14e84a1089d0a762f785eb053a038c150429d8bde4ae459b926d09ee2cb41fd84ef168617b49628b5f0e46487c30285eb0bd223e424288231042221444888131006220439a86890d7e2d34150829d0ed21894359826516b22c8457d834d0786033c1b7843505ca03ac1809214a58b48dc5b092c38ebe49ca960c8310a294afe4428832a57b03bc94452bb81de467a95cd26d246e13d45b052b78db618e43a652b581f20e32959c5f90d5e1262958c3590c05491e41b9246a55f1a8413292ad88424aae178801aa553194430152a78c3a1dcc3a152a587ba0ed2951c34f07154a861a08052a49f0d4c20084b10931463e398918f05464644132924ea53f1e3c022518f8e6218040ea81d7231d1f563d7886f0fa94a760d985d08fb320bc3ec529b87f610ca940c46925014a6609f929788d2150294ac61f0cf949e631a9278a5271aa414e52918c6a1d32947c6450d05215642a85e4a51b19043a952678c420d64933528b8dde1d4a1aec7310d6609941ae849a8f071e0c44152398e4e0d3430a92388f0f1e1c4408736a5131cc40e982a0a50f074c301528585fa0e2a93cc727106e49e4923528387b614fa940c3ff089549fe39881d30c9e0a74354875aa4f718b493d527d839a49ee04481fea4f320843a687870d12220439a526991222082923c727090e12142ee924690471c9c411888324d149de4198514a4eb13348e052738e6246f636691bca3831cc48e052718c821d6241bc723111e224c3c387831102208c93447858f0a20da936d26d14d649be15d8afaa4db1cc40e9829d0d522bec15f8b610c9e1d6a934c487090a175c3458734a4cb100c00d521fa43e49941ac8b36a4cb49a42708b2ca43f49a4596921f09c22cda90fc4d10e6249b490f926516c2134439886a70eb5487e932921ea4db03bc24d526b8e621d6a934d26516c21bbc26887310c9a1d6a227c76b1685112622786a70891499e3218602a4cb138c26e8b3709522d0a2bec54b0af9498e2a9864906361bc42c6526188d214fa92fc34f23e549760d681a70ad9496e2a985570311466e8cd874ca4a7494c2f252599042214424186930bc9495e3c388510bc949562a886a1233247840d6856ca4a7215c24188298f0a20a2928c8851045493e1af835d86ba006a926c35506a2006a1adc35b06ae006a8e3d1c71045492e2c8857aa493212444a52478d1e1d32922c5550aae006a921c889100b218c4025241898618a43a3523f8cba220c442885ca47b465c42d523b9122216a8f9c62d23e548e644987831046223c3c3888109461cd43458482a46f0afc57d52358c4a180a919c2c114d548c60e98226a45f02341da522d8aa2189c8f9522ba422223a424c877109148a62fb85f30539214e42985e4a44f212c4318816a44b0ef432f52238bca209c4318854a4430224100521f8c9a2d8290ec40509251d36392874ca43712fc90cc6cd0e81485e241837310422244401521585c6006a909c82124232244440520f830e192c0c5520d8062061c32591e0a4170a3c02287d70f1f21643c75209834e05240b6520790fe1eb2902c405092910de21b843d0d69480e9019051034a417a901c1a103464192900c57f067647a28ffc14902d547f601881c9039606228fdc5510aaa0bfa8fcc1a9034e07ea8fbd1f720f20ca484251f786620cb483951f5866a0cdc1c551f38e62073430151f18c920d3c30151e9806247a28f7c03123db06ac02951eb90fe1f1a8f4c18b00320c728f3c0330676014a8f2d0990cb2421a8f1c3450e2219d42e847b390fe1eca8f0c1a7006205240c551df806206a40c647f990fa1fe28eec72d0dce475a8edc3eb00a5476639187db0fc21e1c3c2888110521214243868b0bae1cf28ebc64f0ea9475639586230d961d0a8e9c72b098e1b143a251d18522014a8d9c34500a512a620084a90e5e13a48d951cf8ca20eea8e6c8910fb5472e8dc8510a393224441851c78f06224a204c4090935467e398919ea38b18ac0ff51a58a921b0c30991a4a38715442b551c1853e0a8435085ef0e9146fe3978353093146f62668744a3770cfc38b51b7899a46da8dcd197106146de362872b0ede1d128dac72f080a13c48d9c359092546c6397840509e20d6424d51af8aa20bf42b951ad8d82185c1558736a35713343a051a98e5613343a451a78a9246960ae8560a3471cc414e51a18e4a46828c9d19319f9468641088230f0e1e0c44088930e6a17543a6519f839a0a828cec72b0d9a18a43a4519b8bca224c429c88510a54666132818aa32f224444751958d9a1d228c9c2bf177d464624c86b30545463e24c84098812006a2e5c4b3092517262e480510b95) (ReplayFast.packedGroup 6 0x2e4c23e8bad08ae4422741cbc717261cb43bf8e7f08fa2eb422b8f668f1b1b8431d854b1d063a0488890091cfe3dc410790eb0af6063c422801911220c74438916508561bea3bfc72d09de1d4c16f86a51cfd15ae2b5858f14fe24542cec2c11795166e3bf800e8ad71e342c78b93177e244448780d5178e0f542c9859d176e15447d6856b0d9e166a7d6cbbf0b262edc2a88faf0df23eb48714faf8aa2435c7d6c6cf24b915ae2a8847d0d9e13ec2b5925d1f5a0bd48708fbb01b20c74057912321b5166e92e859a9f5b1544367856b24ba0bd48688faf063a02bc0659123219d1e362c78b93177e244448780d5033215dc3c686f5192224545e584e5221e43cc8818fc921fa036419883ab25de3d12648c20d14fd2456373884b8d921c623c6ca7f02e6163c5e3820d0b35195e04c801706390f562e88c910cae063406a805307aa212c3c69110909733e45e38ae11f5a32523c6c0d5031a17449bd859b977e164c5db8551219615dc7e390fc87ab03540c683d519f22f1c570937519290f5644781a3013603540c6884b121e24445df8b9314fe166c1068fbb21c2435c06586f9008a438c3c6847d10de13ec40583d49097223c06a818d2612212c48a8fd7050e29a2425c17b041e323c067884b1e094c2686b86f926e2438a7e3c6cf063a0b6c2b5488f831a17447e38a7f111e43aa891c32326113f1e0c685d126ed24560678ab08caf195c0c680d500a6026c7e38a811782245448b91232222165c2cc90f326de3f22891c0d51f8e245c48a8bc101364dac11a820f26ce19642cb91231fea4dbe06c920aa6cf03545ca8917122a026c8bc912d20124dbc7b880d908fa02c490583c1170a0d3c25e83909f8f4d9c9bc8fc6a6cf4dac9bc912d04fa402273fc09900d201ac3014657831a4df4029865726ce444470085950b3e2ed436784170ad5195e9be936b0cae165432c8a7d041e212c7af465781aa195c53e93731721195e32b888f841e3dc4425c0b305ad195e36a91790cae03548048e7f0d7229d49bf845308fa1bec43c887110c62244425888f0af210bc8c6929109de2a129bfca7520124dbc8c2811108ae47940a08a78a6fb4ddc06a9379a6f24dee86590f304fa3f229bcd36b0cb2448c13e8ff4a6ef43ac896827d01aa40229b5d0eb0cb243829b4cf71021640f2648c18d0ba20354029937726d64da46488bc30b2a4442648cfc70b2a32440678fc89f8f4324878827d1f8d4dde67d8ae317924dd464b536b81aa4dac5738c9b179a33fc9bac17b019e3eea9b5c0d526d62a0c5e18b970b2a43ac9b9c20f26de4dc623e814105ad4dbe80491851ee210a4215918d075645929b5d36b1922033c16b814108fa335c9b6c4571ff94dae2ca90eb02f62ad40679008a6d32b9c64d8bcd19fe3eb6067817b1f594d9e88891090df243ca16fc3b9076e0b7c18e5365880e006a89ed071227a143c8a140718bf617e40389244a6c71a743528716a6c300b40188224a6bf1c9c3948bfca6bb1b1c2dd8716a6b7184c0ae81e6a6b313742718ca8a6af1c9c3928cc6a6ab00cc22453538aae17ec0b681fca6a315242a58ce8a69f1b6c36e8c90a69b461c85d855b22a546ee36391bb0ad54d2e37586c908da1c6a821c63d0c722b72390d0750ab6410a38fc71f0d321c829a4d3450a8d4d1e19c833f05c54d1623d8052a687190c9a0c34f076d4cfe36484010d694cf6024801302d94cee80c8f9b023a3cb299cc64307ba1a0a99bc6c908f21c5a3c3c7230f0d4cd68cb883aa57f152c31d86e32669220e95f8882a66b05ec2bd53338d7e183c39bc7230e6d4c662a99318a4b31b9c98e47d18fa21f0e43187c2a423484492c53318c860f941dc47398e461ce298cc5b10dd24c62997c64307ca1a0a3edc4df0e991e1e3c387da887310e435a532d8c020e4a995c2670d694ca61298202a64f09bc420c84110c61f423e0c83f10ee1f02992c5f70d054c8e0ae8dbea643064c6f25301a602011298fc045260201ea98ec6410ea94c6e321867ea63318fc2c34821904222444188510a62f1914126867ea62b154436385bb0ad54c4e24f8822a62311b4223530f90c62102986c6390af14c2e437878d00894c261ea92dfa5be0112983c83f10ee221a3d3c87d0f4d21a644288690d2d228e15382a9114547ae2518c508f2f1e5c8f58242a60b0a9c4fc530393b60a9c5015301a5e21e2a40ec81d10de4bfe3d78138a5fb128c2508948a5f7083c46552f99952137c6425207a40e1e5a1fac3f500a54bae5ba92eb17a14bde361886b90ee21ac34b52f590de20723cfc87d0f3d4bce1578bd0a44f1b8421892270af14bc643f8796a5df028c90552ed817e014a975c2b715054ba6016803307694b9e1a18716a5cb0fa402952e389aa31ca4b6c96d00a51e3e022878f103d4b7e96f878ca5c30cbc06f850f08ce0f5c40e92df90de202a3dac86f0f694b764cb8052a5b702dc02952d984ae095402952d7848e4b563228226a5a71cac2669194a43b0d6490e52d18e5e19341ac875b0d4e124a949c1cf0396006a170c2e105b61082415c26524991f8e3f187eb105549b639686ed0c8e1d528e4c5152392208290cc72f0966486290dc72b243546ae39586cd23550a769368b0f246e2d8414e85ef0bd6179c91dd2930ea9205643b88148b9710042e548518bca196c91d8850a59f)) (q (ReplayFast.packedGroup 6 0x1bdc3bf887685bf2e4c48984d109ca136c2708bcb175a2e8432682df06b202d432b41c387aa070c48a8bc70d722e4c06a8bbf14fe18ec2a58eb722f2164c5db83a50bce1814313862513d62e0c0df92170eb115be1548b70874b2efc5e38593176e24548ef90e924a624545e38b930c9a13bc5d6847d08ae457418e83a51f5a00642b75253978e0c042bb90d70df213bc23e9226a1d3477c5df875721d21a642bb91c31f5a458a8bccbc717264634804917908564614277847ca2f32efc5c986e10af24ae42778879175a39fe22b86fa8eff2e4c06a9009019645e43bf842b09f611f48c2477f975a244c4878e7f0c9a026c3bf456f8aa2470c2b7869b035e180c0f78168a477044483e51918dc215e437d842b201124560db85d083872e4c0e184d10bcb13945e581c78dce1d5a0e1c72307aa2efc5c986e114fe18ec2a58913121e244475b86e70eae193448a84f509de163c0db85cd17422eb402986c707f6128404d80b50e36114c43b830106060c141da834b069e21545c18827104a20a430a92b9102a17942bd929b038e070c0ba9190a25713a42a38ba1247212f45c15123a2222be2047c08f22450ece2fa83b287ab2e4c1ea84db09c22eb4741c4a917410f5648983d51d6e48845e38b93177e29fc31d854b1d06181431186290c5617245db8b8313d6164c0df921723193a0e48983d51d6e48845e38b93177e3a0c2c78593176e1b2c8e187410ada47842088fad2256489c27784571759489e871857722b944ae89586f923053eb616d831c9d07244c1ea8eb70c9a48845e3872b172629fc91384ef1f5a2eb423e84571cce46142e8804d035a3a0c10790e2a44f463416f8e7b0ba2013443f52218dce48842688756a4432e4c5df8a7f0c76152c8d585e70c0a18a43158753170627ac0df921789ea13bc5d08bad0e4e0fec1a6849f24a548562c986faa37712ec3a2519181960334891c59b0f0139fe01591229123007498f48858e4e485a43fc02d1cfd21f62a8935290ef152c91343f587e60fd2204c72f081121d62a891ba90df02b4970486d8e5a48ea433c7312321218e397933e90c3152c98648598c424ca242bc1b525d921563939214909b00c492a48458c5a48822aec5490ab915e62a5857882c3007c0b04163803e058a0afc01f02bd0ba601082e885d700841754079803a01e203ac01d00e901de00e807680f7007403d40d1804e0342049c025012505fe014817e830300a40c0417d805205f2176c02105d90c260158308861700ac185430780560c1a2bdc54b0af520f6442883c8f2322443c8483991222112408c89110211f4e44887d28f5722443d547f390b21fca3dec8590f791f2642c87c8901b216440647fd90b21ff2007c86f001d1fc6437884c8fd721bc3f847c58fd61f1240cc8391031201e41c8806909f218c42a483f90c62182417c87710e91f3e43b87ce8fef21dc41f47e98fd21fda407c7e9101d20063f48800905b20bc42747e5905e1f923e5c82f0f951efe41787be8f6f20bc3db47ef90fe20b23dcc87f0fdd166e43e859a8f2721f43dc469790da1a5a3c8c8670d2d179642b85e4808b1e4c022478b8f2201123c4c78b00891e063c48044801f1e04007524b8c66152c92542998e520a6239ac7230e691cf6391873c8e771c8c39d44878e4e121a245c7270915120e3938482890b1c9c24244898e4e12222afc5490abd15862a48560a56715549a352598e5a4962953c72d26394a361ee9342a517187c99c527d8c5a49f290ec72f243949c60e492d6a4bb1cb4938525b8e564a9a927c72d2519490627a92d0a4231cb4945520d834e4832907c031241d46563959194a37b1cac8de52058aa24972900c72b248147fe3979204a3c7069c8ff51dd835a48028ebc1b923c546b639691d6830f00c40c34189806206220c5c0310315063e018818e863b00cc18e47578e5a1d5a3aac72d0ea91d6639687588ea71cb43a9475b8e5a1d6a0c6c031031946660189198892f1cbc24b44958e5e125224dc72f0935124e397849289331cbc24c45cb8e5e172a3a2c72b0e8905562ab815485c71554171458d8aa6163206ac02f01a90266016809881a700bc069456d8aa215b22b8c5510ae1162e2a9858a8b13154c2c445878aa6161a2c2c5530b090a7e398829e85431cc415042a38e620a8a888c723235915be2a8856e8ae715442b947498e561d223a3c72b0e8d1d0e39587428e831cac3a051098e464d7a879c72326ad4386397924ea1b7186c98a50cf8e5e4aca7e3c03124b5223e3b291dc87ab2f245df8a7f07aa179c2f686051d6e223c2c78915178e164c5db86250c4e2e0c4f581bf178e1ae453f8bbf0c761c8c7e384d109de13d45d68ba1094a0d3490887349f8f29fc06a82df07620c7400b80190132063c0598fc7041a3f24887811520c13f1e874904f022a3eea447ceb71922223c0298bc70bda179c53f8b930cae11f45d68fad08ae46140d6820d21c5223e026888f0ba24442648c5eb0bce324232bc4ef05be195c1d8488f809a223a75bc59d14fd380e0f181df1d6d0f561ea8a7f0c9a16721eaca7f07aa16746f4c72d19231b9c3aa478d8212144a2b5c61517050f562b58bbf172629fc5e480d5178e0f5435c804d0f1a17240d685511c0632446f48fbb1cfe3ebe0948f3c9c0703547018fc91cfe04a47a24fad978e) (q (ReplayFast.packedGroup 6 0x4f0c5d0808706b2172c5e453c3912649449c3938f17922e0c36292eea75f2eb4984937703862efc0e38bcb256e4ebc4498ba10f06021c5e484bb24394dde0e18285177e13449bb93c3178e1b542778bcb256e225441793c7176e4d5c5e486b90dfa4ce45c1923927894f0e9bb84d103862efc2778bcb256e4f0c9e2c4e917414f0e75b84d1122648e423b8b8307b644ac0a0c14123a14eee0dc85cca6ef13440e18bbf175a4f145e592b711261e0c9b793bb09f2021c5e486c523754dbe5df92b711261e0c44a882f0db60a145e393c3278e2edc9b78ba126ee1ae49b986fd27934ce45c1536f8cae4dba9e3c6bb0b261bf29ddc4d1175a4ebc2788ba0a7730734151408795f2244c8e891110d8227ac9b98b8306a64eec043862d093a4ee41c9873705fa183c5db53af8dd62efc95b8291278e2f2436291d5275d4f1e4498783094248e49dd8b82a78b13d40e193c1278613dc9ba53c3837217429e0c6e7277f19343aa53bd8bee0a829ddcaf90d821ce439a91110c0a27ac9dcc91323a22be48bc8087054e07fc0e68b70a76f089c11481d103154ed640a8824a7671f2c3c553b1a74a121a7fdd08d02263fea9d7c46d275b173438b43d58c4a0f529d5cb9309c23a0a9d4c4e31d054e9e3c587cb048112b6256921ca74b484c39e53a3898a151a9d0c1d323454e7e1ac939b88024e5e25a8492a6eb2e4c5d68bc7177e2e849ba9393a37a2f229bad309268e12845c193390996462a92ac40109620bf421047a781a21e9c3c0465791261e0c35c84a10e6a48e4302860f1706195c5db51438d9e470a255c6cb2385070e5df81c322864dd492a8bcb095603545c984e526ce401c74192b707f64e4c2158477230512ae0e1914326ea49545e5934b0956138c2b5cba1095e4872255cbc724aa2f2c5df8e7d1cf64adc449878326a64d5c5e486b9272e2e8490e849d095615ac39a5397a6ae2f24328923917060d3c312860303a64df29c6c4bd05fa0ffc23486cf084149563279211272e1d4c5c986a724aa4d9e9a9936717064a161ed834f0c4a12f49425375a28613a4268914303862efc5d0939b179618e495b8897112a4ae4417938d01aa2e4c9ba939f17924d5c8c8cbc7177e2edc2e486bb0b2646429cfcbc7177e4adc44a882f112e4ae431c86b9268e2e0c1ed834f267212f48c885c9273b1894942537587f6134495b939306023adc3288897261e1344489847724721c7c5c1858f07b60d3c36484bd076a1c6c04a86a700a610842e182e5176e1afc9ba539b89de450a9ccc3db069e0ec29cbc64f0dce1d4a9c9c6e1112e4e4c44a5395849609240295393a572205443084310b1e114c38f538d89d6450e0e18bbf175a4c248a1938d178e4c749a9921107fe2f2c95b88930f0647545e486b9270e4dcc5d08b8306a612c4249538da2862eb49848bbf038e2f2c95b889324a24d2c5c9938d17921b149778b83271e2e849c8c3590b954e3e24f834d10a94e365d69309270e2e841ac938b1706129425a9188a71712c49c4c40109254e1e98484a1247246242658b82a423193c9085381893e4b5a9bdc64f0eb1450e5d681c326f62e4c9c38bc708fa115c8a1938909ea2f2c9c0937797921b2c3119376a7032eb49848bbf256e224c3c186b927024dcc5c1538981aa11f45c98bad178e115c7fe930917420fec2b78bc90d96188c3a0849d261a2e0c1a6848324d220c408985128adf2e8422b8e671cd21944984934717060d3c312856f0c05450e5e38bbf176e17242c991848adf15bc8a15387a6f6070c9c38bc90d8a46ec44784f8a70f2eb49848bbf111e2f2c27c92b711261e0c9c0938597064dcc9c1c6c115f115be0e481d30ade27aa9c0d0e126ff03bc9bec2b916e14dee0e18651175a4c245df84f709e22f2c5d092b7112649449a58bc726f22f249868b83093e0d34411927316e14de644987830d72128491c88370e6a2e0c074860f0c2e0d3c5b88bb7245a27aa9bbc4bb0e814dd6307855ca6e712949b8c6150e694ce62c78593176e4ca631286568b3b1bbc8d641c394fe070c2ce9309175a13443ab931f0d4e2e4c92ac4e117420d6492a530989a2137426d8de997964c7c5c941c3838629fc6f4930907b62e0c99c935326524d9a9b7d1d517914d9e5e38b9309522e849a3935f97924d5e311921aa6a72f1c5df8bb70b92164c8c653478d724d0e30a84a325c24cfe9098734a67313bc2ce53099bd2070c53f9309263a4ca62ce931f8c9a484298ecbad178e2e4c23e931588ae460a984c3bd14fe0e8498a8bc90d9a4c2298ac59d175a2f1c27b84f501aa2e4c23e8ba108ae0fec2508f671ffa144408e883324a21212986c4cf0c521d1a8e9c43b08f93ade8e98bc89bd337a475b53098e8618a41fb80c101860b5a75bc1c71d6d37a653f859d03860e7c6f452ef8c52133c3a052e187f6128c96bc34d09054b4632684ef0ea549562578492a4a73ccc0898f048387070c75b92218dde13dc3ab5217835e05c28efc1b70b9945e6128824f00a544b60698450a1d3034c2254877a3562f223bfc34d090d195e36783d585fa470a1d2c78b0f96090a16fc0d30891070e5df8a7f0c7603541ea82df03862f2475b9221178e24541d28623176e1aec2c99178874b0f5416f81c317923adc9108915178e477c5c980d5177e29fc31d83a521d644b48bc81750d16) (ReplayFast.packedGroup 6 0x49ce5e587330efa3a0c07180e916e24a241608a7e9d072f2c923883710524adc445919307aa2edc43bc60f0d7e1cd2267c629099e1d223c6c0870f1a1d7c5e4478d975a2e8426884a110ee2f1c35c84f717260fec36b934708ae2e0c1a78e830e6a221c440888b102a49a43c284330f1a1212741c4cb0c0a183c30b8bb713d60bf4044839290ef1d94043447b83aa075c93241c388420b9443b40878386021c2ef8bcb24e611ec34c869f1d06138c2728ba1172619241ac921d0636111c29583b09d0749cc741847b2706070c04385df179611ec34f869924e615845c9831b26dd11ee23d93eb24e54e1e378831b07fe4dbe2348446a6131ba49ee447b83861ba4939847b010e244c23b936f0e3549ce04381c30bbe2f2c5d6927326122e8434f8359272d4de618d83b0a6131b245e393830da64c249c3874d0c624de2939c087273e2eb498481c3010e177c5e58ba10c9249cc5e3937917924bbc5c1849f099a4622939c1c3010e2eb498485df17964f845c986dd07f60ae45b88af9243249cc5e4521989421b048ea43d58b5e0f528ddc5cb0bda48622efc6ed0c8e1d4a043c4d1010e46ec27784e909d62f2c5d08b93270615861fd86dd0d6e4d0c8ea8b83093a0f6c1a786cf27ce2edc57c89eb0c1e0aac0ae91111112220498787c3232e15843a682e50bbe0e3403981eca377021c8dd93838d9a2f228ddcbad0386021c32484d10d922f1c8dd8bcb26f24e0c5d051bb8d6e1a6432484d109ee13d45c98ba107f61b5c22b84a108de204c43993de810f021c8dd93eb827e0b4416981b505254f9e3168089072147568d084830bae177439a922b0e9946ee04384ef1796070c32489130dd211ec23b871b05720b045b88a7f03a647449ca8095044d021e5d691d5010e2f1c8dd938389e22e4c22b84f5179610041ac86b927064f9a9f4c39303964aaa043d1d5010e46ee8dd8bc8810f475427a8bcb08020d640439383893a4dfe9bf8498810f47540e186e9270610045d693e708a61c5c38d858f0b5e16dc0438bb6a7cf13d45e584f117261b7426893e30a2612d427880d50226400a8eacbad038619242688ba124da2f2c27c831b0de20ffc2c2858d035a4f845e393791792034c226846b23aa174a9f2c6d30df621cc43d92510f0a121c0868512a6f31b4c25086b926f246843a692470c7a0ae40718a7f25122dc29f0d3e103854f8e41988310f06465c39a85d50e994f7e9ef86faa7c31ba418d83ff08da15aa9efc4310b1e0c042c253dd8b5e481288ed11d08563f5a9e1c3530c4a0bf492a851f071548162c2858b0bce192c90293c3030d4f6e22986faa7b3100421053d7a4561cda043c6bf0c1e021c444930f0aba0b9425a8420a797192c2c253c9829a05a28c7c0ef231d4f163178602a41f1ba42d787170e32114c1488431060216142c585e7241e4f0e0a4856ca73749541ea935f868e11f29a9c6470dda0ce41a385849d6f191c376858d0b0a37a60d685d288f711ec2db871690ef15840ae8af88adf0ffc210455983364e9a237c7830e6a183c3678bb685f306b40c341c390ee12a42b78ba11bd2070c43b83e1174213ec2b78bbf22ee11bc5c98eb7178e4d4c9af8559063e4d1c5c183cd05f2202c8ab93938fd60bb275bc1c717964adc9e28eb688df21dc2b781c3177e4c7c9c9846f17964d4c95b93cb26bd4dd692884829bd313842718de890ef21dc1ac856f273521de5d693090ade070c5df8ba127862f1c43b92b717964c7c5c9937508ae0d1c8c14877a6124d4c9c388770c462f229e1cba1175a4c242b781c3177e071c9c98bcb17264f0c95b539388e60c4416f4877a70e21da9c2c2e90fd201128c8c6230d961d022b7c56f272544ae19c833b0e2d195e35d855c8adf13440e18bbf0ade195c5c980d522562f1c27783e109d22f2c5d08639256e4d1c44b889517064ae4417834f23220be431284bd071544ae2b784d103862efc23d84ef17964adc1f084e922562e8428e923917060d3c17b80ff0719195e275856f89a22efc5d69385178e1b5435c86571726115c2b78bcb256e2254449882f0f061bec9b993c88adf195c5c99385178e2eb426881c300a2013c396864d09ea2e849ba9347068a17248f38347170615442b78625069e4f5643f83b4a7a71bec9e8c83910e1195e9c28bc7175a13440e18bbf09ee13c45e58ba1256e4de432b92390bce17d41cf834117064eae265838aa70b2eb426881c3177e4eac364847927822f2c27c92b711261e0c9c293cf88020bdc2588420a0fb423c83e842b1f414ebe3c18812a7574ddc0e148758b8221d29bbc6eb08e6014402783ff266e479c2b55367827e151a98ec62505f2470a34bc8290d2d12ae31184aa8bcb019c04c456b81a611320e1d377263a070c2f28bcb09ca138c2b58b928bcb070c98e85e527554d5e3c188728bcb4ddc98f41c3977e17945e386d5263a4ddc0e1828526a64d9c98f8bcb256e2254417935717921ae437f84532795179698e93770bca4ebc5e58eb7177e4adc74193c588ee4f129e6d3bb0e2d4f2e74193c5a4722e0c1ed84bd0a7917969bb93c50bca2e4a9e2d31d26ee1bac238931f1796138c5d0840521d14ebe9bb81c6a6df47442a2c14107ce151298ed37703862eb498493af26de2f2c98f931ca75f2eb4984937703862efc9d78b93038e2f2c95b88930f06)))) (q (q (ReplayFast.packedGroup 6 0xaec55f513d810e0afc89e53fd87fe1bac23690e8a63f033c06a9006a27b021c98f8af9098244f29bcc6f10d69483e3249378a27b4c7c89e8d070d7212740438cdf099631a41a693fca27b4c7c89e877927fd44f626086c9263e2d74360808704ba1c8c66f84cb18d244f464c86e507f64b844128815281621ac907854919e14c263639308a7eb178424153398d82185c9fa531f88de021c99c9415263e1dac3ae93ef0dde0ac4a0b53b58c2a312a98fc5df26f6504c98f84c128114ce6237927f010e11bca0a9339280e507c3b5849d28321ae4326875b0d52468c14f81cd01c64ed299cc46f2671507e23792298eae1d643549228a82f301460f8beb0866505aa0ec05f00354fbe327875aa76b4fbc26593b4a7df2094414881511164fbca0dc6170e69506615d8ae0a7df286c51a93ef1499504e37186d919f15026a0994090562301422b8c1ea827504ca0c83fb2811506624e8483090a0d34074941789962f72a0ac765038d504e4128815243a5022a08c6e90b1911be260846ea81f18f456c540d848a0b4aa05cb5d19fa0974360937ca56b098c95a540997d60abc55854078dca1b6464a53a58c2a4e92a00c6c123434684923446f88de021ca009405857e3422a00c46f010e5004a01c2bf198150062378087057e4ffe66f8087099631a457c834d093a2d7436093fda6e62204934848701c64a2415d8ae4a27b4d2c23689a716ba4ddc8e8813b05a609440618a51055644f29fac2ab0e794df62a586e310d52be61588c2288df4df4043846f05762afc57c937f85622fe257cc0fb251111be265876508de319c66e8d05086613dc64b44338db2033c1fd845708664e3a505c1d7054111be2658765093a11bc5058c051896336c0748615069a1ae45b887349417282c35c937f110249a41588bdd25c22be29bfd37305622f72505c2b1183d11be265876508de312c66d934709ee3202237c4cb0eca127415d846f0d72282c440926909ee4ed4071928915464d1c5584a0b893a4dcc39a8aa30c0a185c0e99289141603f49fa446f98ca2b849448b5901c61b049bf846ea76b121c242834d07f630ca219d3b508654fee3608b5888df11bc24253f9811218b49fbc1c927eb09140ff53f38d26213a9bec49d010e49b49be8ca5197e32d437184cb278230fc65e86150d721cd4443888b105e1e1415d8abf235a1bbc63b845727e31bfc289828502660b429bed3c127da4df29f7c0cf08ae4a6a9f6c2b1010d4df69be93ed18414df626593ed17ba4df460f53ed8c9a1d5435480fb053d4fae1538b34a7531ae49b9537da68e2be295ac25d16194876067929a9d0718040ff4ba1819e1b9494d4af989ee2faa3aec2bb05622a4a256c1ab031911be1fd84f71929070e32781d310d9021e043846f03862be4741875d1796138c2728ba1095a2e4a741c1c315f211bc5d684d7174212ec90e4af9838611bc9c881c3010e1d7c5e58775175a11bc5d08e83232a17bc31186290c562e0c24f937d13d62edc8d18af904ca05740b790ba9d0713340e14b71a426121a0e1c1c3010e1dac5e593a9038612a40e180870ed62f2c5e484c112262e8474184a317060ae41608b7114fe4e8494486b304ca20ac075801b255e0bc429a92b4a7cb0bc421053bd83aa468a741cbc90386021c3bc8bc70d721dac5e586d308de13048d09247027e42445dfc109121f034c7ff41c388de070c4878401272d243e5d68bc9010e2e8426b84a1177e2f2c3be890f05720b045b88a7f15f21b049ef8e83248e2e0c9bfc82911164dca5dfcba117922eb423780870eca2f1c9bf8bbf17054dfe26b934717264ce63779218977f2eb426b8bc90942070c23780870eca2f1c35c93bd0da21bbc3768b9326fe2efc22b93390df6144c9f0c78510f54ef623792198c9a1d6a0e1c4b5175a2f2423780871742070c9de890e83872eb45d084d7093a2f249f08bcb03862e4c36e83fb24322be29f0cbad17422f242378087277b1d945e386b927794f76377875aa77b135c24e84cb17060d349b9934311022e4c93486ef090e208c0718b71277a1d6a9cbc35909254e0e32683b6a6ff044c06a8ffea43b136c90e8b92a5bf0d4c9f352738382448e12f82988f1b18ac3a4446f88de100427a8bcb096a0d649bf4561839a468a237c08717421e34237927309a21dac5e584eb0ac22e4a237c78d17422eb423784a1270511be3c693830f1a021c399846f121f1b243be446f89a21e3435b8087174211bc4398833175a243c4888765178e13dc5c986d7268e115c28985110dfe1bec09a8137066206941e8d2df07a11e365d080870f1a4e5c8918b83094649ca891c08717421e343b585250a361344275834f172649cc5e593e713d64f7441493e111261e0c89153e187f61b743a682b9058217745b88a7f09164f7e0719288a7bb222c8915397810e2e843c6876b17961de45e384d109d62e4c1fd919d24e71dd45e4519d8da61ae48ea478d974213445d6878d09f2070c24e84a1093e2f248ce8b8283872eb45d0808724e62e0c1a69397178e1df426687490bce1814311862b176e27ac0e184871046038c8e08b7083871aec5e583ff104e20a49878899256e464c378831b0b0a070c2c7845327c94e5e04393970ede2f229cbc46d0dd60ffc5e59239256e464c18d856aa4e72e84043927317924dbe31484c92329) (q (ReplayFast.packedGroup 6 0x187c1c951b3818646caabbc55f107a211aabacd250a1e349aab9ce650a0a39daab8c067248955be6c5850f1b1155ae2fd956aaadb027c6a3556b840255640ff55698cb236928d4c62b0d3a46a2ab3c369015201eaab2c59118bd558e2a8855316922d342ca8b4aaaab18ac3b98742aaa3554471f83291cb54c86aaa93211b99558633b85c8aabf02c4aaec05f0131556e02c8074aab315442ab9452aa8355045aa55579c3e143c7115555833e06646db55538042007c6e0555186620cb471c554f814a02b4692554d8be217e41d8554b9cb6143c7325549aa9237fc0ca8de4aa93068c0cc8dd0930300a44c08de4aa4b0ce4a924e619cc236a46d785031b4939867308e4f0a0a395a730c50f0a0e3982aa3c679277555161078d4eaa87394c32c8df8aa8316445ac553f8aa2155ca87553d9c1a1be472f4cd3aa7633242cf8cd2aa77164c2ca8cca8f9b47343e655399c12381c1b48d1aaa6f156c6d055358056009c6b355338d4a1abc226839b0895384e7408e670df2384aa98c3470b9d54bea97850f0a1a397aa97ce530a16393aa96c5510aae54ae0d9816caa53134ca93c3fb090947ee98691fa90fb013405e80c310f954962a9855508760c72a91ce671cba143c6da437b86f6548619e82feaa3f09f46aa551d808a1fa4176551b867a02f41bf83f6aa3315442a9804b009217324c2c5510aa6260c4bf8591130d26062a8855312fa26042c88984aa2f062c1115515a76608f2a89d20904454b9e352869d068a4b9a895c6a50d3a44aaa88c3370775543e0d8816c9c933924730842b1ae101860309244aa1b1b2c3a4550b81da006aa84c4df09aa2f9aa83cbe509b22fca3c7c78f08c154162f385ef044d540e3fe881eaa03054413354ff8c4e470a3f9c7f3103d53f60d5818aa9f705240b450c5842a4312218c3fb086153e636086bf14c94ef613293bc85f3163417c8584a9ef15cc0d991c2a9eb18b4100549f8d76527aa6ec6e729b93b2e76590b103c243e2a79c7050e161ad2a78c2d10cf60b32a77c0b30bc953b63b4925c86bb1acc1ae44098c0207540eb8408a9d70fec24545c7a3a2014c2e3871ea9d3094c33f5495a92a21c2a73c1b102e1539636e83fb0d0d4e9697084a327494f5e9eb874c8d0f12848ea46858d0e179c34254e38c3e0fb433e54e182523c8aa6fd213091153763b28754a9b71b5c250845726af1cd49ab86faa9b309743728790a9af15e437d830108a6111aa6ac31b2259534e18083bd0761534641c888086bf222441f865a86bb126c1af835c8fb71b743ed52ffa6164bfaa67c62703fd53361de94cb8b1e196aa64c59f0df5531e136855ea98b12cc8ca51f18aa647c2a61c2e50ab94bbe364876f25dd47fe8cb92b6a35f1b3c8d744e789ce47fa3e3d49d0abd08fe03a87c7047d5306053823d00ea1f1e97887c6a97f527437d54bd8dfa52ee417885e908713bc2ef48078aba0dbc4038842a97306cc0b854b784ba1e42a5ac34105fd52ce172836ea96320a4445873aa95f18d430583c30cb552b6116865ca9570bf486d54a98292061aa53c3db2545529617882e2a94720f442e544ba8962252a50d49d0df9527e2cf855ca93b20f4439549b8b221572a4cc421292f1a9c38e5495a32e1d32a49c6c1054e1cda91ed23d0e99524607790e0a91f15dc8c5548d8b8e014aa45c3f7291302dc1dd5487a3e20c72a42c1d1030a0e563258222871b0e542f6838c8feb09940ea82a28f6f1edc3fa417f8aee05faa41c1652903189c2b6547f800a01daa3ec1ab052551ee2f786010721207605992a0807f010c01f803b103a1182a31c3410c3e518aa3cc71528d251de30d85ce87730b6417443b387660ee27f5c02b004e3faaa3ac6470eb551ce2879182a8e30ba43f4879ca8df030c1fb5227a44e46121bcc37907ed4b7e25c92dea7170d4c9c553418c9a4d02a36c5e70bea0e42a35c659231951a638a85d0a8671824a1943838bda18040fd437986f20e0c3015467869e0e42a32c1b90525518e2b182fea8a302c4a285461829a05b2a2fc44301a9517638a8292a8b71edc3cd47b58f6a1e6403a5459a32a1df2a2bc27d028a0602a2ac0570125514e0d7816ca86748fc39a480186b650ca006d29f008a1ea440080d1001a0c1aa28c05f0115513e1a784c527cd5136202844aa89720bc37e519d89be4672a24c4d5155510c636b845709a610c2a23d141226a141c834544589b2137c65054438e4e1c9466254418f2221c2a1fd3070ab950f6050809f20ad0f4e05680a31e3d0f361e6803d07a550ee1978e5a87a3064c1e8482d9c8a377c2bb8e648b571e2c41685aaa8731aa4359844a9f5b0cd47d65437905e2252a1ac14502bd07ce0f9816aa5c732349718c7ea7ff46e428a446f896a11bc26693ff197d50ce3248602a8631f3c138537d84ba4df2a17c6b90e7150b614f82a10d5217dc3aa542ba53e207c23154298c2a1ceaa13c5dd090511be266846ea84b1924378831b0b09508e1a385d2a8430574361855e88df11fc237541f8daa21aaa0cc1c903fd505e0e48226a82703a414c540b82ba09baa04c60f0c2e28faa02c6e708ee1c5a89ec3bd076911be043913d08de0ac4610446fa27a11bc0439405010e49fc15d8ae2a6ff471c24347598c9a1d6289ed13d27fe4dfc043540786b6180a9ffc087227a11bca01808724fe) (ReplayFast.packedGroup 6 0x4447fe56a389ea1d5ab50c61f07ba519ab4fc3dd069e0e3ab4ec1c924f55a6e1ee834f27cd5a6603483baad2f595c1c954b78db252dab4ac6470b095a4e1de83b2ad23188c2b9568f816621fab46c58f284952ce2c794b2ad170d4c1c8541f8a96507ab44c22d03fd5a1e370924a892f12bc24b56858dd65132a4bc69f292d5a0e32883b6ad031ba42c2567f8d421aa438e567d806200cc2c656458c665912b3dc34d06e559e631985950daa15eab3bc3bd27cd139e25780ef09cd59d62ca86d50df959ce5449425152159862a59660892f0d642748496a657006499555e1abc2216ab38c6130ab959be044947b24f559b600c82f32c494ac632892b0acd719441d856699d860d9c7605667a93e5996a51865aacc706ac11056618dc221aab2fc59519d1597632386ed0b0d596e3269642acb301f408356578bda18041005643869e590a1b1c3630cbd5956305860718b1594e1ed9466aca302141c64ec5a23e0da4762564f8176022ab26cf231f2204ac836564b9e5a3e6c0959090abdf57bc08a81111ea1592612e8270ac8f05ecb1356458b2a1972b21c3db076d33ee6828cef99de164c67d56418b3e33fa24dc6a7093558fe303859f293e528c32e563d8bce17d41c5563b8c6e1972b1cc6e90b0d58de7a7906b02223f72a59d4b3238556eeadd8044ac6b167cb15431980660c6400d563383560622b18c5911a0558be41c885aac5b194411153d58bee17ec30093d4ac5716546755629a9ee17448e156278daa18cc2ca857b27a21bf2204d24d07210d76204835d054558962b994f702d14dd63ed83fb09be4dd4449562384a618843415621a61e20fc2af81df0cb948462769210ac3f183c35f855eac3b0d4c04491db8c5a0e4a5b8c34d09462dc443b43ef87de476ab0dc6070b3e4c3c41f949f06ce196a95fc593257d586632281c9048e1884111920903f557e60e486210c05513e1ed944ea9eb1b0c2cf85c6a8a718b4a7a945303fd4ec61a684a3276152f6a5e865caaef181c2c895772bf1581615581bf046644449ad95ff8f8a2232afcc591257d171e14386d90df90ff63bb85c681930ff40644379817a0de2a46c5c5291920062a98800a55f1acc9574001864a0002af8c1b72bf1565e1909596a86b064ca1a418183320602442c34d1109118e1928462abab0cccb0255098da657523dcc0a50f71541ea849506a78712f49e1443389ae10ca9cdc6cf273548063ba9200abcb0cccaff55e3836a5792184c32d061120760dc881c82ff06640bf5479868e51e2a34c1b928d111be268846ea78f1b549e354058ec6501220fc1b3083d159e0d98566ab830d14af8545d83725172ac0c1ad2b8155ae377958090fb17a443e549f8c0e527aaaec5e92ad5515604e945483e706bc0f9543d814650f21e9c0af07a50f5636383d4a8131824a0452558d9e4952430c6db10c152a6058955c8ee31dc4af15475834e52a2906c6ed28e905260a4920c80df01bc078524f8dce493ab0bc4bb2a1958560e6886cac2706d40295611835e05a2ae2c3450cf21fce0db85d288c7036c16c842b05d61fcc2315503865e02bc3c047a98d9e15c220fc3412b89103e207841f0d6903463288098801b540c23040038de2162a000c02b0856003400180010f520342b07c02701b64c2ab06c1990ab605140b0560b8d8e15b2b04c5ed076d581e32883b48acf159c0b65605834a580e070930aac03188434055ff81c21be4233400980421fac985800905d157f605a85e4abf717dc30083baabf319e4a3791af0ba53ade75b85c8abef179c2fb81fa8f931f243d855cb817a572a8d9c1b7236557d6037806d0c0557ce1ee85c8ab9b1b3cae655f18cf22452af7cfdf02323bdaaf6c615069a128c1b7524f8ec2493aaf5c0eb248957a6a2d95e7816a21faaf2c1b103f1578e30e921a8453013c23e4221845217dc11055e18a9618cc92b55df89de2ec2a86c6232a19577694891b90a2d4b5612692d4abb70b2c34055d98c3e06dc33c92a10715575e3049492abab1ae49eb55d38d4e1a7c38b82c90e394a9e3b492a688cb4a7c40f8464aba302b497f55cfa5e256e2ae6c61b0ad9572e1bf808aab93015cae451af8c4a46baae4c09d00ed571e19c8052aa7754ec8c955bb901e0f3a876c27b21d951c602c95ba84070da4a3895ba83f307e42f78202ab8b159c2e755c386165616ac282eaab8315fc0c5430785b20c1aadfc6cf02d956f60b494ff02d956ee054836900ed56e602c8076ab6f1bbc27b9218ab6b06e402955b3896a56c62008498ab5f17b41dd55ad8b76186c33f52598ec24962ad5c1b323cd1ee697887b92b4956a62008494ab4f0d0c29b847cab4b0db4174800b00ed568e0a68266ab430044029559f86460f3aacec36d00ed566e16e82feab331bac374831cab2f00ac16c9384ab2b06e42e75593988e32842518cceab2319242c3406380c6019430154fb834e53ea184c2d90aee0c22ac7c4bf2b1b1b343a2558b87fe114205cc0b900a556261a1853507ed561e19082d9060e0ba4ac2c7b90ff55576328955cab071ae439b558189ee4fba1d3c3a7075a180aa2dc219043a180aa1ac07928b650d2abfc43f01a91f663c587d90519060601483270aee1e2c3df8180aafb0d6424c557b802a02623fec193028a058a001c7fd253e000c18340c9818e032434b8488aaf3))) (q (ReplayFast.packedGroup 6 0xb5460184a1243a221c417888124d24a64444930f0e6611fc32994ab183a13e43be82c107fe11b43648a9108424fe458591a713f552ae16a8c030eca13dc60c8be92f6a536a49ac4cb126a4ca431282fd235e06cc1a7838b07be51e61ec8052a5330b5460184a109ae175c304860f0906305c60683f90d161a3ca5593db183148762658877181a4ca417e921d0e6a506c30489fb182e022433a838ca43b1b0458542d5926624c427d82d50eea1dac3bc877b1836307460c8c170c1218d436986b9243a471c44b8895107e20bc2548bf724722f6cbda865b0df61bf432e832f0342038405795baa43b0b543b58c1d09c65f0216ad7c12ef63074260929909a204fcbe18a912f8e2fa436e921d2522305c1f2824d0a8e4a3c342947905a95f1e2759298af875dec1608c1ca43b4a6426891bd183648e45ed8895102a130409f977b183a1b741ed854708a648745b7577b89de4a628d3c2e505fa469c606531f8d9e0bf41c694f707dd4a6626092992ef63074be18be9263e2dbabe2c3452b695f0e91084a917d213845fb577b89825decbe0c4a917ed5efe7b78111200d5dee8de8c1b09c646242518bdb027e5deabdac58f0b3e5ed2bdec51106025a4abddc4d92f731b7494857b78ebe4c32bdad32918195ece23b8546af63137c9a357af89be4d0abd6c4cb27b51d5e3b48756af57128443b57a98c3a46aaa59d4b318195e9e0a98266af4b014c19c834307655e8e1a293baaf430c441d9579f8ebe306abcec3ff08da112a34dc4cd020d085e32486990d36161c8f881a9029e085c0c3579b8dce1d6abccc6c50e815e5e1a783dd07151a5e393938f07f61a5abcac62d039a211404482fd02ca49341c95709a6720aac0ae9709110d5e4e2709342a52b0f743219294a553074c95456b190525ac2b0fd61f260e21dabc8c32b065e57b2bc7c7cb04795b8e1a6884ead531544b71566d8e625aa2a72c6252cd94f0e26a94e4a7374f0c9cd538789d64e1a9e1c6cf27854de639793788afb1b6c2be569f8c3e5a7ab2ac6092ca950863099420903b00b440e5469868e51a2a02c6c92809543e0a6950eaee712ec07782a30d425dcc4335735848a5cd2bc6c04d0ba55e2e1a6849f06e54c9e309942102ba4c9abc4c4cd2f0f18ac8ca57858c26164ca10949d278d5e0e2c98cf0af03086c2c447478c561d1ab4ac6ed2d295c2e129970aaeff0f741d8577d854a295abbdc3db0a855cf63c2973ca72f13d49cb5779829e063a17cc31705f15dde2ca859316955dd6928885498b3319c2cf8c58ae1749ec2fb970aaee717b43a4438382ca0e0abb8c8330a215dbe319865aaedb0abc53752bf90ee534495f576b8dde44b2bb4c2e50b1e12aabb3c76b24415d9609f928389d64a0aa20c54928825322b93c6f12e4d172e2e597638bda4652bb0d3070e69091e1239600aebf163cb0f575d85b60bfabadc6cf29fd5d6632183b48d271a4c9c057578786182c32f57558c6a196aba9c60b141d5d461cf8602ae9f18b417e974d869e0e4aba5c01701e1281625084a51409530e340838b0b1e530ab0ec2fd2c394f6e367932905fa163c9ed8420a65b4cb493d574981c6041aa03c643280d5d1e25a95a8a5631cbc92292b0a7874f0c9c55313869a4c4aba2c62325a552ce305834d078652cc32d45c78d7a171aba1c72903821834427574187820f1c3c7573f85ca114c21054c98d765322b9ec3c30a21563e3ba958eae770cf42105479837251e294bc4c1252d5ce635d86110abd5cde366925aae6b07240fd573388ae1442b98c33326155cbe2728c7aae5b1804112572b89aa4e02b94c69309115c9e18d8450ae4b0ea430157238bda17d433f5721809a0a4ab8fc13f05a55c760f781f50c055c6e31f8588ae330fb42a1435580fe0d541c857178bfe089aa67c1cd299d5c563c196bc892f03bc24b57138b2a2182257c4af23695c460678ffca6f3154c9bc570f878e545224dc4f506b2126cb51570b8c3e094cb85867eae1b1da491056678b3e599ab85c2530972022493d961d10b2159e0e58566ae131f3c137570786321632962c64f25895c163048734a447152c31d9222ae07094c93e5701862a0b8ab7fd431110d4de62029378adfb12ecb6d56fb8b2a1b64424882f2cf209e437e53f5910e2204435926927e95be632293172def08840d693b6adeb12e4b4d56f389ea4deab78c40509e25352b77d1e1044552fe2cf94bf293d535637894d4addb06b40c656eb82f659e2894c28722515ba62ca8578a38f1b4c94847dba38e1f6ab73c6350fb55b96126928aadc7154c2e48e808f831f049ad56e1845a0a1416a56df82ba5084420c84104e912de31484b68f9b097c0e0815d05321f3413a528f849a4a3ab6ec80d079d5b6e30e87730e8d5b6614c91cd10755b5e1268220adab46d407b91b0ada712e48da56d18bee07fab67c61b23855b362728aacad9718840ff56c9893a46d22bec6390af95b1e12282cc9993167c66456c589725872b61c607109d5b062689218ad7f06a412c56bda8121cd2b5dc14d0d695ae605b85e4ad6f13d490c56b586361bc432482f8ad671aa43ad56b191164dc22d6c5ad284931c62728c70ad5f20bcb3a56ad82f615f225bc4b70e915aae32183dd0d010fc61f891eead53191494355f98c8a57e2b53c72d0c9e4a1a279c6ef09e61d5ab52d08f1ece) (q (ReplayFast.packedGroup 6 0x1b5490a483d8c1e1afc41e87830aba21dc172849d09420e2c1a9892aa437164409846478c8e1bb4b3e45198a321484291851f002213a449580f108ee52cc098802d0092012c49c921b0c8624dc2e8859526d2426290dc033005a486aa59c033005a192490dc3b52fce17b4491921b094624ea28cc5230a320044016802f09d203c499dd33b02264fee0868f80a763190c2f683970cf94ce619c8343076147ce32183590e5e1a04af383b49a0f13bc9bd45b18b625a02682d38f17f25eec5ff4cf9805e00cc2284cedab6e2faa642cc7f190e3214640860f0c6a599a671c4270856401a65ec0332b8d32560598c65ae420b3260fc34f05e25c025e3c2bf05822a024d0c4d709ba3312179c2f3197a2684bf297da86bb5f9460f82f3197a26841ae846f231d0d76bf28c1f05e632f44d080ef06b92d6625a91b4949b057413a42f399f2320cbf184d71a0a2d645e38a4d05e633e2570c4cb2f290bce36097e309422b841538c1f039a468c15086b101c647cc24388291116073415091a301d626849de801b0d661a84bf184a10e6a21dcbee860519da319467182f301124934171838f066e58a2570d7e309422b8460f81cd23460a8435880e323e64fec2434ae18d825f8c250825f01d2476415a941315c217649fc93b118c92f1e5ac8d0519f25f8c25093391102473493482ab178e307c0e097ca978f2f1c57086c12fc6128499c8887192a2204934928924fe1d3cb604cf9ae06341a5e3c2bb178d325639394b30dde1bb45e38c9519f209741fd9660a3e70d2c1a68c650c9a47cabf1cbc7057e5f8a896c6a90d6644b2bf3c34f07b60ed2bf2c2b1178d5f8e68397e1909a5b0e27796c2a7f7484c9fd57df836a0962beec4a326e15f6e8c78c1eafb30aac9eb53fba7f61ce2bebc0990bca282abeac64d07755c0e15f8bc6ad871dac3ac56c181c6193c3ad84d101de32f4250848507f656dc64a5683869e5a0ab3dc62b298959b619b831caaef12d492052c98f9e09d2603c6a7091e1d4a426c84d2faa301a8eac5492d8533863ee94128f0f01fc1c943778f0e0a621b8c3770bae0dc266ac5530aa2173a666c615094659ea653d30f2841320e3af91bc975f182439b4b4383924b22564c1b302d50b7630d93bd2cda4e8416e86a12c4928de1798392909b2d0c66a8baf2b6e320c6668ce10d82213451b82ab0e46097415d86e5019e2b2493f80d51ac213d48888ca7110e0fec4354cdb87f6137c36e91d4999b4b0c66a4c4d85ea58924c4c6410ed221b2426cbaf19b62ebc6268ccd0c4e07344c4856119c6213496482bb15914b2632792c899c74ef431381cd0e62200266dc2bf19c531366268cd599c60afc5d74c4d99aa31340e692c30ac20a8467086a901c603bc65396c116e1335631681cd108a055c5a186c30e625c0c9fc8baf19b62b24abb91f119a95f561588baea67f163499f8586afa71da494a57d19e5604a47cc57cf8b1e167cb4a8ceeaeff0d3cbbf57cd8b2639fabe5c0e928261a5424256978c5a5a5abe4c3fb01d2122a73fc6d71cfd5f1e31d8578a9af1b54a6b54e98c4253a2be1c60107155f06a128c98ad47163cb5157b58c860ec2bcfd79f0a6a14dc84b579fa2ee14e4841577b857a2dd2b51c63f0ef6538a3eac453077a151a146c0dd02721f5414655ad89d6111aa1bc6d3238e50dca6454d1a84a04c2a61ca8105662a529d1c3ed274508de11b83c70cbd52ce8d68ae0a9571384970544b8b225dba99fc33b0366174a967c31508a14a663b592d0a43f187cb36521d8d0217b41d851ab8daa18242ca9356a34f1824b3c94d10e69324606c87d8983b02cc04c4c1b857e2dca60cc6d32896471a60bc5950b2233ca606c4770d921c6a43ac6c70c821b9c43a4c03a38e2fde1e191ca97d31b9cb514bdb8c9a0ec25dfc635243d2dbe19c831c96171bac38e4a9184a649ea49ad6c503960bc4a8542c384a65b2a098c13117ee12d4161924118391f9e9d381a103461bf2219c101084104c609887e685ab185424f868f0d124cfc9c04131886604c43b28c18826310cc0988bdb05aa300c24f84d7126a4e3c9c08be907f21bbc3af87691836305c9d483c311161e1427b851108a643a249ac82911164ea4bcf4433926a30640988bdb05aa48846018be908662dba49ac2d5180604c45ed849f09ae1b2492c8c171922223c54886372356306c9108be9271e4d0c41386bf100a20fca5948758c3616ecad688750cfa4b3c38c493391061452498d5f501e1243e06a90028f57115c8bf413182620b54601936f183612843d587e7858630723d5c4cb16de48845f480d5019e400a161c2bf16dd04c616a8c0326de306c25084cb06c2135c4998931126a4874440888b24d21eac3c2890f02660b24165813b0a261454892910b065e068407080af26161e643f38b0b1ed204c481b80e700ee03fc771413181c617949238131040a09ec1614b0b8246572481b80f51dc5243e16a8c0309ae132c9b78c1b094224d48488b0b1ed204444874b0b85aa300c26b84cb26de306c49a84a121222c2c5df9036961711fc4fdc06701e124d616a8c0309ae128490e888124d2465c49a868b0d121ae42418c190bba1d943a68c1c926b132c16a8c0309424874443882f110249a494c8889261e24d460689fb182e187c3b48c1d0582190c1ee834f15220934a6149fb8996) (ReplayFast.packedGroup 6 0x3802c13c55328ca1c442ab81b90316379ac12c6b10aa2154c66c8cd1159a2ecc5a3817b1b6e0abc0ae8c0b0ac228eac11d4652a5a1c4438a85fb0d6215442f4869d2a460b143a191a303f638d4c10d7951b9d21f653788e702ba0ff443e89c4b03f13042a3581d91fa509c4a0581b868e605ac0cc1b925b5605e0db8cd4aaab15442ab9554b02b371468a83691b81604e690836b1c7160466cc81df1b3d5e56981979516c54c0e981980f85560aa4589580b8aa2154c0dc980ab01b347c70b83691c3d602e1a085ceb01347ac67258079a2636640f08d94b00b07fc0b54d339aa634cc0888d78b00736546cd826d1b3d60061a38cd4afdf17a42fd81fb2fde37fabffc04f009a3352bfec2ab01fe5fee6df8def03c2347abfccdf92fef37240f08d28afeb37ac6dd81e11a355fce0ce81a11b715fc62a9855704aa09340c457ef9c223734718826d03be276abf6c6a50d3a1c7433a871aafd719e416b4243834202ac121437f86fe0bfa18ec5530aaa110c18e57e98c2a129439d57e585564c8aaf5d5eb054554dea9b8d94afc703fc0798070aaaf555c6cf57db893e331ab18d63119ed5f566e6826d1c615e7ebca8a57054a36fabcaccf702ba295ab83c5510aa65c1abb8c25f0382043414c5761812e089a606c77918195c9e00f819d25fd47aeb9384a123d55c9e65584a518891e1e2fc85e90f0d571e2ab85552b8d5c1e5a8859116ad5c0ebb0855c851b02ac14644659c3e388c39184fb0a8e367c24e80ad01be1cf42328887084a5982b60c25f054e09bab49c15d1b9958ae6e78e0103c234bab14c1ad1f8d582e2a885532c13013c02685cc9a03154c68055c7aa16433aad7c4d319653406ad7859f0b223402ad7c5510aa658ac67a55698cb23802aaac1af02d5550eaa18e6eaa8b36ccab48d98a9670574528542784be1b0c0e0815d26b61f4413753d39b92156c71d53ab8b265aa29b8c71b068e477a9b4c6d50d76164c9e9857aa6630d1c2e652efaa8a379296dc34519a9493e5b08b510b262d5a924c5ef0bee19fa8ddc34325b515f695b92490af946ae84a91730a0e46228ced09522fe143c8b94cf98bce582241bc837256d300e31385af2c1524ae286850b22d920f623687169043135c243451987f6467225fc6150d7216541af9370885b1a6434f8cf8880b10b4202892d0a3200cc01684bf0d9a0ecc29a87410bce56ba216c405125a1464019802d085a1db61ed83b2885b10144968519006600b4017842d12820ecc1de85350eda5efcbcf476d880a24b4254892b09be11a4494442d9276191c098842d126e248c202892d0a3200cc016845307662fdc29a892b038e128c49c858b8d7246aa216c02d0066146420293311259101627d8519006600b42028941104247fc27d8047006600b4025924e880b101449d84fb0a32012c229883d125211f42c589230eda1364019802f200e458c8dd842d12564e0424f92691062300a3b6c4fb0a32011c019802d00961db4927c3f70765162e27d804b107a11f44948405127614640198031005a4c343b687030e1e24dc994858b0c6a5eec4978131112e1644303883f2d26196a41ec40512764dbc202893b0a32248c41e849f272224aa41ec923080a24ec28c802f08a620f449584d5180620cc4189251232e4e0495b83f92e4e04c2601c033005a5a4c288483d8a324e42202c519006600c4016802f08a620f4495924f1282300c20284510de21bac098893911fe1ae49c58923094a46ac15e89372dae2332601c83d1256493c4a084fb0a32012c229892908fa1b7426c938b06b2300a927c519006600b45fbc3592fa920f628c8033005a20f44918bf709aa25048ffc64d069e0eea5fbc83d1246128428c8033005a114c1d9834f077a0eec288864d0c9220c45fb89409043012c927882108f920f628c8033005a0ecc28c8453077a188c26984d512522504410c6ef07fe33e2311c4a1254a5dc228cc45309a214644968623127620f449584a123fe248c16a92ef0c9a20844a052ef88a614644968623127620f449591ff12461284268803300620044009802d24724a944198511077a0f0c1da893725de220493492e1125213dc21e970712824c6695b8130a5df12849d48877127224bc2dd877727614a96928878327021a2cbee51ff89421344019802d069e1b2c49b8609254a0ed41de8511106a20cc41f92510f061cd4345942723fd4a961a784a109a2179c3268649073e250409892b711261e0c43b892f05fa4eaa41ec6231276146449684d10096114c278835909ea24a423e89410dba300c25886cb126e18249488635112e224c41f91ff0bce19241cf838b02620bf44978591107947fe3658937006600c401683b5077a196c2c793290b12486c4974c03925a011c0198031005a012c49184a510420ed41de83f70a224c644188bf7a3fe04c2410c6310c861d345fb89368c4714640238033005a012cb9b8623125613c41ac8c0307ee0ed42f392d28c475cdc49b8519125a134422986231252300c49183c3093e20849c74c038a32012c977847c8c475cdc49b8623125e134422984f7128250dc23689388d97190c019802d069e4a92311c4cd1806188c365876f0e81300e3118519125a13440258453127211f427b894126d224dc8ca849d0992300c49153698026188c36595550ee646442089624a42b))))) (q (q (q (ReplayFast.packedGroup 6 0x32a4c12c2a71665608ebf88d431c7a03cc08c8da0b04338f407d81011b0a043c6d057f1805a55c2b36c5530aaa59b2bf7c1e503c63704aaa8df0afcb146c7204fc78352086c7e357d580b2029c03a57a38c22201a96dc1b90e2a4b6ab49c3472b29509e0db86770b994c8e0cb827d02f94c5e115980f044d4a3ebea8e10a257027c0558d3a9a0317c42f497f11a0258a433f4cff8aa615442e4835d19fe294c60b96929a0334042f49317251e06b496d4d018d4a1a743bb97092f061c625e2c5930b220d723b7d7a30212042c69841778ede44ac2fd85e905620aec54c932302ee09140fd4177a2561dbc15d82b115324c8c2a9813116261544bf28177140634040ae8287284e2f12bf2c2b1182952ce016803104554c8e2f885fb0aa64784aac82229c030a046af4d019406154460a81770aae05bca598b12978b36ec6e682792f0636da3b7c76f178a46a44f89555225634045bb82a515fd2f165e8876f22562ddc5e28bcb04a627c4aaa82a91a012f163b7912b0aa62f147008a850c7615445de8bd10c1e08b42c8865d10ba1e0c13f93329c031dbc12289f12aaa44ac13f8d018aa24c8c5de476f9c02154c5e28551177a1dbc5e897e517961ddc5e785931a025fbabf2c76f17a2154c5e28551177a1644bf297efb04237fc2f885fb044637941068a84afcb154c680d1e12fc91dbec108e0102ee17c42fd855323521dcc3b789f1179634046ff8233150a088c8f097eeb04338042a8855330422f443b9876f0b914eae2a885530ef21dec2e44e018aa6155c9d5818f1c022a129d5c1770d4a17c42fd85e90d3a088cbc187190cfe4eaac10d52d2fcb15445de85fb0bd25f92991d32315fd60762f885e90d060304a4657e583f627c4bf28afea757154c5e28551177a4eac5e753718d4a15442a9869d26e21c62c07c5530aae06a40c5551faa3e366abcfd79f1ba15e8e6aa811d1a69509e6138591284e05dc35285e90d3a163c98b87191a015e7e13e8d5caf07154c2ab977d835a062ab83d30318525df45b155479ab635d42bb8d66aa3f547c6cb54b382ba36ea96ec0f903fd44ae2fd86b1234505de96e94b3055e05dc2f8912b058e17ecb8482230aa2154cbcf8adf15ae1ddc2c98ae8a96705dc358912b0bf6468c2a88553182a04c42c98591184e509e3bb8c22a5bb05dc89585510aa62ef45e285930b222f3c3bb8bca82ef44ac2fd85f1058e5c2411181771bca37fc1068a850502486e0698d74a25705dc740970902ee17c42fd85510bd2154c90d942725ba19fc67e8bcb02f654fc6db81fb22554b76a13921b0bf61ac48d192dd17960abc61152dd836a5e0c35885fb234608b434e85e90e8605dc14285f10aa219f4129825706864b6496e89ad1192603cc0e5427a43652cc35885fb234606d4116869d0bd21d0c14285512ab2551c149970719e22b946118b5d048a0a9ca138a50ae0f17a4bc181770be219f498b82570686239c8e854b3a4361a742f4874302ee17c42fd85510aae19fc680982115ca0a44bd1816d16ba308c0fd82a7225636fa90dd7070aa21a742f48743296617ec3588553234638d4153921b182938067008de6b04352cc684579f8aa2154c56f8ae50b222b5abc1c1770d4a1a7438b979f2f055e8e35893a0af3f05dc2f485f10cfe095434e86a50e2e0a4abc1cd011d015db6bb68da29a0334042a8855306ba5e0c67e543ba8760ccc1988e4ea87750ec7325795864e0c94732437b8aa215541bd576d9b2e15dc6d94e4d9c9a3a02b84c5530aae53f2b18c1e303ca36e2726cde70aee3932af5c36d11215746490899f02f6239aa59c5510aa658c2974c55b1b8d4ad67408e410ab6373a43ed5371b6505de0bb94652a5a4ba4a8c87110bf617a434e874303f6119443e8e34a25733c4a598b5c90fb1544c1044658bf61ac4af54177a5d25464b0581b925425194a9695530e2215442a993bb22560d1418f887d09f61c5437a855703160a142fd86b10bd21a7416291a30e864ad40bb8ddf1bba376c6db8d971bae00ac06f80ad2f2a091413f8ceb08ca2bac1578c2899d75db45894465854e30540ad92fe84ff2f4457f82a716ed05de34e85e90e861ac42fd91a30aa2154c0148177177a2f145e88aff16ee181c35f825f054e36fc70d819308c905de34e85e90e8615442a995d119d633dc5a881770c121b0413f55d18d3a17a43a195d10d861afc5b155d18c0e151c24e869d0bd21d0cae8817704fd574635885fb2346154c6818b5702620974b848a4b048a0abc56f427f80521a742f487430d6217ec8d184fb02f6551c13f8e431c8a368c06f95d0aa8f15445758b6318520914bcf427f82f61ac42fd91a304fe4c0c1228a99054e29ba13fc02904fe119295ac69d0bd21d0c2a8855319fa26946788bcb16ba4ad46848c230d860a9c3078dd71c3605dc23252e9a8ca5e8caa392e904ae5232974c5f10bf24ba2bd1d46510fa1c442f4932e90fb17c443e85fb0aa6155c0dc818b04465e8c5d9855119a25194388858f050a1ac42f4869d048a2d1c3a191a3147609743618ce526064c9aaa3c5510aa6551abd1d7a310f9551e1a29546af47154c2ab81b9031617c42fd85510446608c12697a290fb519438887150aa6155c0dc818b0aa254b4c129823068a4eecc1398290aa22b5c43e8dceb05315442a98345277619e43888e01841a) (ReplayFast.packedGroup 6 0x491402f980703fa291ca7e85510bd21554bb68335083a0d5417f481f9b4a00b42ab8555103e02a4a0e8d12903f36147e38d970052105c6d48db31b4a0cc46ca819f003e376494f881f058e366c20e95e50a1236b26ecc4171b5203841638d9a9b83366c6d986a50d3a114c37c871d1b81361620e953f1b3636cc6c286a50aa2155c34e84172fe236a438e86f91b8207cc0834dc18be217a4aa2868106b93616a9f837f1a2636140ed95551b32078c6cf4d859b36105c03c4d67814e224203cc5510aaa0cf417f836106fe344c1bd8dad1b525fc46bc805900f21e6497a95e509fa356e1d08dae8ea701743a98db4903b15442ab81db1592601a3a9c181082e06043a98c851ab620746a84d5b8aaa15441a082ff0d3a1a942a9871b2be532161a087a28ea71d4c09f8c849a37154caa09562990b04042f485f10cfa4d8c7338e5d1d0239cc28487408f4717e42a885e90aaa0bfc26587a28ea706042a885e90aaa0cf41bd837f05fe594c0c086a50d5e346c6a883a1073a111c2a981811f5a0cf41bd91fb0aa2155417f9363271603547398d210ea631e442684a119351d4e35285f10ea6060419e91fb077a15446428e6709fa39ea68dc33d0be217a433f8d1b1aa12eae2a9802d006235146a78d4b1a7215dc5d54d1b805a4b623d2c4b5219d1e8e07f8390888b18dc120c6072ccd02360ca81e3041e530202ec18100ba02346d18241073636bc0958dd8848315442aa833505fe00cc1208061088a35e2120c5f90bd210741c8408d830209043d1808d0f4a359c01797e28f4b04740798d868f470dfc04680f3064f00cc0384241830202340c4405d8302370402e8e06831303fc0808d8480bb01740c485f9060217c4917418983121e8c2a88555067a0bfc1b095c90f2a1e7ca2a86a50be20b0409181770eaa03cc1658d7e83131e8c2a88555067a0bfc1b095c90f2a1e7ca2a82050f324bc404e801d004a02342a98557041e09049778189035606447088e17082e3992120c32703461e241bf80f304820dfc20b80710062377c06d8d5a8f4703cc1bf87a19a221e8408e8d0e8f430234120c02f00e1024e1658d2e80bb0c041a0805d013a02843d2837f0cf2346202ec5510aaa0d0417f8361060209043cc87a32b921e941bf86791a32345c049805d0f41345e102820f2c52345a3d2c08d1c750906180808d0482015c02e8e3b06fe1e860798d10848302341808e391c6e15442aa834105fe0d8401280930f4a1e843e592f100ee38ec1bf8d191a3619d432982411a02065468b4d1b8aa20d042a985cd277606440d98d1b1a2a007c70b84171a4d38ee2f885f9076938e61a085f10bf219e41da4e37840a58a471b82151bb938de1a08e370cf315442a986789c6f085410296290422374270bc3252c05381e2a885530aaa369419e837f05fe344c1b0801d00ae027403b87990f2a1e7c04982051c0e58a46cb820f1b3219e633c91de9c0f36cc70384171b51381e19380252baa366ca9f8d95033e583c6ecc0d31aa93706180808d0be217e489e4da19cbe10ac6b7473d85521cf26c2c5f90aa217a42aa839105fe012cbf14445811a17c42fc85531f5a0edc222876e9acb3a04ab48e5c86ff15442aa833d06fd350e35f860f2e0534867248d21084e10a46b34d219c8a10bc6b64ca3805e01823cec70f0b9106066a181811946350c0c08dc10f3a335e2fc85f1076d328e2908e408f3b1e746b2802d2ae236140848cd71b411e766ec8e39005a350c6518e3b030213ec922805500be3484c0980a900ee1e74407959f1c6e37c619c831c9bb3350c0c08dc18a6a39026a1cca33059335e09f8180994704046d080fb1b0a060408797e51c7906060698181305d1f5e35286af005e00cc22641818302608421f8d65304e1f5c0188dd90092012c0c09821087e3594c148e3b2a4a38dc2fc86af0bd2154c34e80f309321d245d5846d0aee335471f47d78302608421f8d65305238ec2f4869d305649143c387d71b4203fcbf18d212aba385c3a483a12fde604c5c0ca0f140a281a3ebc181304210fc3eb8d648e831ef44264181b06203546b298290302433c079982683036084a928e372ec2376406a8d65305238ec2f885f90bf617a42a9869d09f206040168d43076a2e043a08bab0aee38fc96d95191c0e19e413e8df126c24bea5d5c96f130612844ce4b81809660ca0c0d8212a4a38dcbb08dd901aa3594c148e3b0aa649143c3818128ba38fc2bb828117012e7e6518c490946335a5c0cb9f1756127c5c041819c0e03546b297611bb209f406c9245304213e4a928e370d4a17c42fc85510aae1d54c1a816d1b82554c0a2983719a611f471c83b5068e017c71f8d2101520602c1bc4790e1e014c71f809b030160d635285f10eaa0144c19c76508f95d862f885fb0aa6155c018818f301e5d84922583181aa60be6b29829305b1abc34e8420b057571cc14c101304f1f5c6d053238cf651ba669c34308f91f5e08481111b0a5fc46a147bd8aa2154c669428f81b209f4991828f0f7a1f5ac11c6750b916086c1085e90d3a1d242fc85e93042609c1c98d211c7a38ecc118d8509021abc24985510aae60a40b78dc13056385c0f28a05145960ae6508b3302ba288ac14d55d304f38f4c108e3b3046361424085f90d5e124c2fd86b10bd21a7407f8da11c2e0a8c3a4850117e6)) (q (ReplayFast.packedGroup 6 0x2ac40f912b015a37d43cd8115074237ea3cdcd5d19460e846bf810f1bf50fc60c881a3033e0fc2249c5510aa6124a3a9c5510aa6608a249c6750f390606055813880bb060420b805c888f15442ab954903e64c821f8c5fb0aa217a42ab98051b710f46ae7878886ff5c245a9405d8302107402e43338346066c0d08dcd2a7e3842121c1b9254106260d2819f1c1254fc6e240798d865b7a02ec05d030215442a9855503120d0417f83612a5a090c1bf80f9010a289c03c8cd50b9a479c017802d004600c437a86530f7a0d541998e4f1b8e39146ef8323003e0f42199c86f1b1204246b44243831215540c085512a5a0d0417f805d0bf217a41c884930cf2207c1218df71bf236e406f850b2f060ccc1bdc1931ba10cce1a086791bee154cbc180d31ba254cc6ae80291f5a0dec6f9424381a606040c483410aa2155417f952d0bd217e41c883f10666017433c881f09260d842a995330f7a3eb42238d6d1b8e078403d879b0f961d4c7058243047a194c0888109040a582c6a485e51b151d4e2a991d71ccd0fc633c85510aa60644bf9819b032a17346dd83f11b6d111ea9a844703c237246ac8dc30a160dea223d535112201ec19292f11c8e1eb42858138866701740c48181068217a42a8855505fe17e41c88d271a52142c199437b864a0dea199c181068219e468c952d1a2a066c02e80df103e124c1998d0d1a2e347c0ef81390f9208f2199c05d01be06041a08679103e0e74691802b064a4bfa0c4c0d30302062419e85510aaa0bfc1bf85fb0aae111c199945302dd0cce02e809f0aa60604a998fad06661ef4a9a837f09261d4c6968d271a52343c6918d150a1610ac0cf878e8ea706041bf849300ba027c2a88555067a0bfc1b085530aae57243cc930b0322062c99044478aa606040c495331f5a0dfc02e85510aae1d4cbf884470f4755740b7475380ba06041bf85532a663eb419987530aa21e8c223933d00e11e8e02e80a5003a154c0c0833d2a663eb4a9a85510aaa0bfc1b0837f0aae00b405b801b00a601540c887a28ea7343468797f10ea5207e05580a51a311e8e3de87a286675e5472283331c951ef606f80d71ad91e8e3c492f100ee343c3a9c1091a21111e24995351a9e35246a58d371a1a34c46a2833301be142c0cf80a506f710ac3c7418980ba0604a97943b144e20740c4835516aa0dec6a48d37103e1d4a1bdc05d030206242f885f906f6037c06b8d6d005e1e8a1bdcb5500ba04cc3de85470302289c40e818906aa0deca1d84471756067c0d182c71b712eae0c08a27103a2eac012805d2a5e4bfa5d5c01f092603e46bd4b5580ba06246a7811124351ef602e818906aa0604513881d287654bc3de8b551a9e39946e68dff004a037c00f819b25fd2d562f885e90f7a1a040c0818900ba54bc2fc89850f471e8c03c475381be007c3a947bd86f60174a9785f10bd20b1c3de4b53805600a46ed4a479b42391a3ded363109a19f43de8e8086f70604513881d03120dea513c051009201e240ec5510aae05b21bdc05d06aa2074a1d952f03020dec6a78d3d1a6e069400f92ff103f00ac0118d45066a01e240ec0df0f4b0374705437b80ba06042f885f90aa217a42aa844706f603e41c882ff0f470cd41da4753833e4bfa249c01f003a3452223c10b00b90dee08880d31aa50d56056956c85e738046e94189afe20174099802d0aaa155c00d805f020d01e62a885e90aaa0bfc1aa924480bb06043a9807906f6017422382c903120cd41ce87a2831300b420b80ff2aba17a434e87492b8e1a942f885f90aa2154c2ab871d02de0b2c09f8189251e124c19e83910d021df417987a519de5f3cb2f47a58aa233fc67942f3827e15442a997fd0f4a0bcc524859114811e96a9e8a050f79124e09f85e90d3a1d2407f86a50be215442aa82ff0f460e842494189859604fc35284170d3a1c742f4874901fe17c42a8855503120cf41d082ff09271d6cb50877c83131a9434e871d0be217a4a1d8681031239947378e111c62392c72d8dff1a5a03840d0802b015e078c1b58890888f040403c41898aa6558c68d8bc50b3e2d4a02ec37b00f21d4c02e818903010c9e4e684a1139d062608085e90d3a062407987a501fe14ec3a497e3064e2eaa1bdc0790ea606041bd81892fc619d4a8c437b830201e464280790ea606041a084810aa2155417f881d0b1e1a942f885f90d5e17ec2f4855306f60dfc29d8675073a17342e483a1035a06cc3878493088e07f406a97f11a424dbc40f97f5144e325c5cb979f0466088c55a4a27afea15445138c7318fe2e3c25097f72f3d289e2fd86b10d7e59c43fb88872666444415482a31605207e50a8a13142e287c2508d4280f31d4c02e818100f234d240ec711301512062a88553284d01e62a8855500f20d0417f802d0bf217a42ab841d090250741c844818aaa154403c84171b520d0417f83610aa60dfc33a839d23ae19e468985cd1b46366c6cc881d032200ac19280e11acd01e6016881f067a02dc2409613082e36a42a9839d09023f1cbb68d851b2a36cc35285510d3a366c38e86f900f2339c0ae8b5489030dfc2fd85e91b0a07f4c038db30aa60e7419e837b1b5a02dc2fc86af082e5fc403c8d790932366c8f7976d144e12046ad481f9b0a00b42f885fb0bd2154c2ab84171b52207caa286811b82) (q (ReplayFast.packedGroup 6 0x3a5401a80b1004a3c040148fb7035a158c2b28fe71f520da445381e11f8a02d412c423f806e08f40af8e95016222ec4a883691fce15a47d481e51fbd00de11e815f1d2a00a47db8feb23c6087c7d49005000e26444a8855b006e5d747f3423d82be3a5405880291f6e3fac31686210c4e087c802823d066e00dc7f8800712a108f605886270c5a00947808feb2eba3f9c0f78feb00523edc05886210c4e087c802862d02be3a54003836912a1087e0d6833b0afe17320afc0251e0200d4aaf4037866e0cd47f883691fcd00d60128f0100523edc10d815f23c200d40fc80f901fe00da01ac0291f6e057c8f08fa9004a3c0410d8fc5006a077c7ef40379f0604347ce4035806a057c0148fb70162179c7f588b7117600dc463875b2f361bbc45f91dd0b2a401201bc029005615f201ac0291f6e057c8f08fa9004a3c0410d8fc5040a02c42f68005006a00dc6b98d710ca657e430f94511d2a078411f415f80523edc0128f0104363f1405885ed1fd635cc6b8857f200a057cafc861f0c36478ca288fa91d2a078445a855b03eb3f9c0f9c3352eb9057e7f580291f6e15fc80280251e02483410d8fc502be19640f7c39d1fe1057e48882bf134902c60128f0102be02540128f0102be02dc7f880b11d2a02d47e2804d00523edc7f58187031a51d40a785810afe3ea40fe90050d02078400388ba82bf00947808feb1ae635c40af83ad10fd001e00386591f89057e0128f0100523edc7f58d731ae2087c1d340078ca6009478080291f6e3fac6b98d71016a06a410d8259000e0e9c8fe80291f6e009478080b5043635c46b98feb000e160443f40078ca600a47db80251e02086c0d480b504b2001c7e982c7200d001e0fb8e95004a3c040ed8005006a00dc3da8feb000e35cc6b881db03e60e9c0f7815e83e7076c0fa815f9fbe3ea4136815e8137083c11e409383420a3201ec59f0c6a183c3699291112e542460c930f298d00e62f4869d0e91003601d800d01fe03e46bc817f0edd003601d805d05ca1abc34e8093014e003401c84331b3100e601c800d2a6659b401d805d05ca15442a98679007a603c1628d551b5236ccbb68da308563224a9f9536807b00e433c800d2a6659b4049809d00761a942a9869d0e3a603c01e82f3013635b46ba8d5f2a8e07ca179c6a50d3a1c746cd85531b5236ccbb681f38df22f0204dd80f0d4a19e434e871d2a6659b42a982cb1c262f045ca882d085634841d08d44807b603ca8f803d059635dc13e8de6807b603c17940398126029c054803b1b4a37d41658e5c801b024c054800d1cba02a401d8da5014e0b2c6fa400d80ba003404980a7013a34ec1ce8df31aba0e846fd842f2b0e0db420a8df8801b00e40068093013a026c01e839d0596354201ec2c5007a19e4c0781f31a9e35142bb8d38807b19e41a1980f058a00f40f9c67906861a94357869d03e61c6423e83a108a107ce02e82e50bf217a433d958909960e4a01ec05d0aa2154c6988d4f1a7234f413e890d176a156c97681af1a6d00e604980a7013a00ec69a8d9907420e7401d86791f8e5db46d98da3005a355402e82e50d4a1abc2a885531b5e11442178c892a6e06bc8dd400d8126029c04e80a90076017417285f90bd2154c006803d007214dcb36852b0a3e355469a8d991b4636b46d786791f8e10bc1b6976d072630c201cc0a9007600e201ec0390d4a1abc29b851f1a6a0e7422840399b4a14e472e400d8d4a1abc00684eb0895003604980a7013a00ec02e82e50d5e1a740f9831d007200f400683551aa900f602e85531b5235246fb85270a6219e47e38d211cbe20b41b68c308073017417285f90bd20e4c298852f1b69003627d80a7013a00ec01c803d00ba147469a8d991b4619e47e382d908565db4006830a88c3206c230451d80ba0b94357869d06ab14c4210431d83e6024c054803b0be217e46d283090a3a0ec2184c05d05ca60b20f9c093013a02a4b368d691a8e0eac72b81212fe23622049c1f31a4a02bc68c803b0126344a0f9c03b1a2607cc68680f30f4107ce68797f11a2204841d08d2a8077029401d809f1a1a00b4ab8803b014a027c686954f1a220e840878d2a807700ec1aa817f805a017c922403b80ba027c0bf831d1a8a0b643cd86791a9e155c2a881f31a6e156c01e809b007600bc3ce834300a60bac0d487ed1a721fe4184479d82fe155c3cd855103e6027c69b831d007600bc6a286791a9e00f404d879d0f7e34e43e4c1a900a51efe02e82d90ab65614184479d82fe155c3cd855103e6027c69b831d0076328c6a2805d0cf2353c2ad85fb0d62154c1f083e30f3a5c2469c8d4105460c242bb87fb02621ecc3fe82a52c191e7604f817f1a921e6c33c8d4f0d4a1a7438e87410a1604146a5403b813e351402e879b0cf2353c2ad86a50d5e1544698803b06860f846a4844d085604dc63f403b813e1e6c33c8d4f013e34c402e855b0f3600ec04d85510aa6603c69c83090aee1ffc4c787bf2c26515c69e431d813e05fc19b839b020a017417286af0d3a1e7418e84208f3b353408a8d3082ff05fc016806082ff1e6c33c83a10f3a05fc0878d9282ff155c3cd855103e60e841ce879d021e3f1c02e86a50be217ec35885531afa35ec6c38309028a15dc3ff875b054604c43df8177056e05fa3cec10d1b1d19e61a286788f37) (ReplayFast.packedGroup 6 0x341e3b58d06880f101cb804c1f880e307a5fbc4f517ed001e01380069aef181cb104d6d8e4e4fd26b4c5ef27a9359e05295a481931c9c0644d5b8d864c9a6acc6bb297d1f3636187cc9a631af4a5b400181b60002653c3452be1289e01095968d0f135434348d789725872433c1c92589206e1a381b725d900161b480090f3201dc002800b1035084e1b48a2681030bf4932924d01020e4a0f4cca7112d05e631491f0811f00b401983b3011e235c27c8359076a581c321821311ae00cc01683b309f20d641da85f72c0e05e446a8867056a24b20bcc02d006634f404783b311ae13e41ac817903d2134495b8897261e224c3c18d312b6203bc6ac9195127535668ca8d378566247a698d3731a6256c40778d5a9a6318241c582e5293634c2433c0ef10cd34c669890e101de359a0f4c08f02f2235c019802d076613e41ac83b50c922584bdd88930f0607a44ce9373129e438407788b9857204c20f4c08f006600b41d988d709f20d641da864912c25eec44b883f2c0e236431881e9129e1b346ac41e98786182c32f82332cf622e20bcc08f11ae00cc01683b309f20d641da86491a7a134435b868902f2260c94888990f0a07a43a4899c83d31afc69b898f1a62253a0bcc08f11ae00cc01683b309f20d64b038179006600b41d984d1011e235c27c83591a7a07a4344929111321e146b486c111d634de1e184a51a6d35a635b87492b6203bc2b6c2b9127507a63448033005a0ecc268808f2522225c41f87c30d6e235c27c8359076a18c4b038d3d072201cc6ac92df1ad2238c462860d037e08cc0f4865d02ae163c2c8856d132935a635f95b101de4e746b3c2b9125d3566019802d0766235c25b84f891af46d404788d7057e2412362c6c50e91354695b88ff857e243246bcd5111ae023c01680331a7a0ecc2688d5911fe20a444c92b7057e0b046b386510c9223626b3cd271219354e8018f6b0222425247fc08f11ae23fc01680331a7a0ecc2688d67248e121c1a68d529acf1cc401680331a7a011c071928927aa0a826aed003023a3daa6adc2b91245356624f84a11aa746544ab4d51811e00b401981791a9b00d4b034d278de259f246bc34f273a00cc0168d3d07160b94b0386cb011e0ecc26883ff1a4e084c16088dd11ae34468e39335293d084e16088da82f30b0446a40cd8582234a065c2c111c5023e4c6808f12b2032c8da897b019a05d62508d10819b023c4ac8d4d0c86269c32888e70bea00b4023802f00924f9c464825904663d0c0948fc2819735340168033011e256432888e7076613e4a4882b51281024601680331a7a4b4a047cd4d0c92267c32189a70ca2239c44f898d005a00cc69e83c3042646d44b4808f094a53144d6408f806600c4011802d005e3fbc86e91591eb6032c066817902ea0c0c1828091011d084e6a68643134e182c4c683c30c92267c32888e70c6200b4019803112f61c9c24f834d21ba45647ad85770426578432d4d4d931a00b40198d3d076613440178049076a0d2c1a7835912b213e44bd849f232a26b46a489ab27522204934848712420a4c47e82871e9204747e84d49806600bc375846d1a870ffc2264d3d8bce17b41da4d3b822e04a47cb409b832a4ecc04d4d398d321a7c2264d37805a00bc7f78f5b0222145269acea721020da483a48ff857e0ae447f4d3186a64e72693c033005e11b4691c6eb089934867ad81111fdd346e08b81131e01345e28490829a234dbc4d64cffa61a26b2679c3db27320ecca54946c9947075400d43af875e5c92644c1e32fa90f4600e83d08ce719cc3174c858c0e18245dd4c7f803a02743c04c7387fe1bac9884bab809e01342e84b5586864c8a513c0a52b71269636b8457299126467a1820d1e7520f637586c9107925461e1938f09a649a44189732922309140a4d41704420524afb482b854a097c0ae86c32592221a356c6ad10564a1a45ac25d050e1e823f0c0d701ba3bd2244c7e1259620a444684890bae1cea453c1d3044521be0fc81ff029605b2416c0532c2606dc38c481f818646ccb098718903700841b4832927091ff62f385f704011fee78f821520911f2e798820f20991f067b8821521d51efe36097048f6b045c0948f8c8f4f1b9c3b192d08f431b0ca05479d8dae1a5a3cdd0a31d7e079487d463f8dba13649eb45b18c7e16c2390c25d06a919b6948866ba4565c122f1c6350cb9160635f93728ad30d34251937484df0a1c12e826e8acb009c3d34531a84252742e3452b82ba587a28ec68f2521131e1e1835e88a313548e343ad855654221d3c36d1db10d562a492f6866b078c84f431da3924e3a179c6090e750a3641185e32f950496092811d1f3908fe79781211dd908f6265838c843f4104842855b20e507d6390909282bf1ae4a6d40b1898e1dd43a24037a8420a943e04035806200b430085f50455001e01480251fd63edc78080b1006a057c74a823d006e187c31291e3043e3ea480281ef1f8a078445d88b5000e156c7f8837d1fcd07be05a96be806f02c47f580370c3607d40f78ff100523edc11e80b1006e186c8f18fa902be3a541b488a7129607842ad8fc50cda40120f7c0291f6e08f405880370c36478c7d4815f1d2a3fac19b86730cd65d747e290051fce07842ad88b4806f00947808feb03de00dc8028007047d00de01b823d02be)))) (q (q (ReplayFast.packedGroup 6 0x4b1600a8266946328c496252ef82a2062a976d07306da3a8a50ac74b1426285296dc25f04c62bfa968c05107ed285650a8a22a59b2ab426f8ab894274b3426a84d914254b3651784d314412e4636f86db0dba2e42964c2af056e2e22962ca4114054aa605a8052a53f13e494ac64d29b931c68e48c71190e1384655528785ca52d402e932aa5070d3c32483b485bf13ac16f52578b223122929c031035a014a764c14d02dd37366e68ec8a45f1bac18d83112799285626f8a14a45717b42f3802d00660eea765cecb09aa13645934ecb9666137c5944ebd968e2cec2698b3098e3138c6384eb59d960cd619a81df03ca3af219ac3351d69486ea3991768d2f1b9434b51c5857247124edc2bf13b547f60f291fb8ab61c028f1c04f00a209628efc6eb2f393cd681090330cb240f2764d0ad03c23b1a745c1e11d9137466e88f3503c23a2a8eec087057e0ac41aa8c22a3af0ac45c451c5a38a2eca8e4c4dd09b6135c63e51c58562302a8b6c5070a0a45b28d3c3c3184545662f785e7296528f615f82c114b128c65188a3c9d5f008400f801d1d5d44f689e8c0b17660abc566513da27a2a3415e8b6aa27b0adc1598a78a2570aec87dc2b505822dda86eca99216b0afc53850a394b226c41528a70a13f53ec0b882490445420eb7881309e2b3e0c0888f148b57156c19685aa948b2d9412e8b0094872ddc12e8b1294830b044d94a3f8582296a51ec9f1055e2712518c2b7056626c2512c34d093e121a50bc0732e9128261e193fe93cf12ec4e8c3592b6126f623492828e03279c38082bf1489205e8e897eb0e3d1c0638088170ed628c240bc8170e021da43af8a430eca290435c89bd2d7a221c4178815147e115c73f858b0b1e28f4b4a86ed060210c4b5b8a24937b1c043af8a43093a128484193971449205eadb8a168e031c04377909f235a26f2380c9d1142e1c0427a8a248e03274438084ef14611c064f386e5213e26f48d6888f0dda290451e84571742205c409881125724944438938f1412428cb728a3f2cf209e438050a38b1e165494a8a3ea13f0aec4f350838942100451249d193ce27440e38a4093a353b49bd89bd0bbe28f451f85952dd64ae443c85c713a141d60d092fea09b1454441873aa09311a4bb248498d6a1084172805c8c231644a1044258dae2124417941f0af2109437d43558c224b0c1aa8afe8c23563c1aa92c326de184459248078c765ab2308c4cd20920d348de8773236e0d54961950d168e2d845a88b5d093e0f0c4a884d70db21aec308859f0d9a201c59882e507fe108422994c927c21442824c3551fce4b0c59d4ff189b65cca1aad74506a92f2e5e58b8907862eca7f5c959134e0f0c4c64ecf850e1b6437f4cfd8c160f0c3314c658c6e495a1aad1b706a91cfe039822d23890d56bc483548a6331940454355899a4b0c1aa8a4525862954298936f142114c636192c32db629442cf86071fce28bc1a6958f0d9a28ec4a8849f0786288440389f107fe0b94a7a842110f6114c3c284d70a210d56961835519ea4dbcac792c318b647040718fe719660d3435e96db19e21834668849f078614c456b93a1177a1a8435982870db21cfc24f834d090e209c4128805105e0dbcb9f86fe8e7f135c66845318c1a1c9c0df86370466197c42e92512e52214a1aad1c10a6246549618ff12b1a1dd442696db06ba1c9c7f386290e7e31b45e7834d093e0f0c12e8cfd234a0b9476789a1104a49a4418851108a610841fc83ff06aa1b9464e4cfd893e0d3441d92691d9d14c6ac691c101c63fc47f596db258633f42988bca99fb5b6c96187750d8615242c78bc519fa2f2c12e86d9232a337c3148c690d2e5f027f5c59f28424c3c43c87f710be20ec9348613258605dcac6877529ea2ecc8028b890c520d3c6c28feaa00b0d3424f88209fe35b6c7f392c3198233142cf9421261e21e4a7a8ba69fd738e45424fe7a98a17bcbb94fd3a9160ec27e2c477098204fc1f285469f871afc9a14fb78c662d5a7d4c60b07865dba7a4c61529624e3a7a1c4d7270127364e682a9160919ae33597ba9e77097c1aa4ed589b2135463d4ecf81c626842434eb188da11a44264e958c7218d4a074ceb99d60acc15e8a5a86c7182c41f8363109d3a2636984d50e99399615187f50d62501a72fd5b701a9392637485b7266d39163b292209c830d34bee84a329bd018e031808a9c7f0d141fb4e3d9f5a0ed271cc2332c7538de39396e29c2f0224b2b93e69c1704eca464371803a00841b84e07894650a21bac61506e9380636484770ec637ee373871a8b833a5c770842b1da91516b96960685bf1b1c3bc84710dd61c5c38d85c10b860b7c019854523cd0b7e23882de9bef47449a54375803a00841a684a306e90506148877902820fbc2a34df38e2a0b5a420c25f00f10dc61e183708fa321048d2427584ea1f440f64de788ee4d9a6efc4b5231d376e053819526025f526ecc1e3074937460f181df1d1137360f181df1d61370676781e121693686a6182bd056e2dca698c5c71a6221c2434c5490d8609744344d8b86864b326c3d2530252045c7d04c95816a3252147c197051d01e630980789ad317fc6b44951893e25426c2c731255100de0e080369afb1b04b60473d8c2e1cf25d0c4e1174135ee35c91a68f9b0a943e6430786420c1a0f7c21b03dd) (q (ReplayFast.packedGroup 6 0x4fea519c7b72096051201bc84d1992333c01b86d52c8a52eca64403794662cfc01b8130999f1c046678b3d19422ea4600932b22213ece7f28fcd04f23eca7f2c27b050243427d3cfe52002156c7d350d384f60a04869504b84f60a04825543f8942162a769d43f1da501963b5876500ca4d06149805129ad019603282cc9caf394c2808e5680cb1dac3b280652a3e4d0401694a92abe4e541a79338aa3f56dc669551d8bde5f0a3dbc6530b921edc2cc906480cb02ec3b58b5500ca093c1228cbd2abe0eca9c1c0d701ba3f3285bc19d216d0196a28964f00ca4e0aa61d1e308f951fe08f9010a72753ecbad92089dd70464775538582a2006a88fc5d10b9206ccb4850a79a763bea831c021015a447a1e9c0ab07a53c1e304859f1d793b4e7698f0702523dca7c5c2791f15415e73183d2a0ab3bec32c8f029cc702bc7314db1865a156c9c98db080130024a3f800a800b480c329800501b2429c8319589016e3c860948f20800b009c32980050016415cac480b720aa10547965057882a4202005c02126161e641b6959d00164e1282ac057003a4c2c63f8799046601d274ece9d20aa3e348fb94c320ad51fe3cc947ea97f3b240b792578aae1ad2850c19d034a428288fc32925fd444e0ef8700a14f414432c90649d873f348899121222e429c761911f004e035c0f2832d033e0294af5511ba58a03c2854c01f0ab60cb4a8e4c7fa97e31fa760c1f305b6521a3e4c3bd071a446c760911906d6143492b8c468b4742a40cf912682b714341b38b19188e168c0ad90aa879702a41e583c71d563a842ad8c46828b0ef48fb8f9b1f3e547c0a247b7833a069482342edaab206bcb5d95bc82c700c43e441459f123e2c7c981450ab60d9c0b187b705d93eae7ea81111e953cde0ce81a51f56044479b551f9f123e3c1368f909deb044c77a50fd875643f297bc84d078656dc6208bdf170a30d407492f6aa33048c0948f74a7274e4c3cc521ba0c204247e4516da2da486aa6fc1d1039205a2a6dc3470e1e39643be54d7ab6e11f2664ccc91099531e00a80f0a98b568407854c381b200122ccc5a70b46166467352a9805a4aa2a60d5a1011552fe3cf9454a87f3b4c08b81131dd550f61588a849d7350f405280ad1d7150f674e80a920ad490e921943f287952de69d8f28a87f02a40518e86a87b3a8c04e8f28a4870294056809f1d1943be13d90ee9ebf407c799811d1f413d067af81111fe90f4ea1e83d31e8133262ca8cc88cc707cc69e4661a48657b209ec13d00a5175633185d50cc1483e2869102a2fb3d1483081111f9145c6304860d1189432618c82e2a06712848c44ecbae9a0fda75ed3330d7e50fa73cc095018939568198e55210d39b62b1862e9cc702847944e598ba2191c0294e5582123fd2728c1111ef938b60ef961e9c1f044c7f9407b83c601ea6fecdfd0a1a143c8be4dfda2e2142c8b54de3815602bc8424a498b3e16445244db183c201ea6d5c0251df1369e0f091fa9b2340240888f709ae702dc9ff4d57817a0fda2ffc61f2f2d0f261e48d570a0a141c2ff84151ca1355e1e48e590a1e143473184151cd9110e7658ebc87930f246d88da71b564324397872d2392110c0968d569ad70ce4221847c8bff141c2808e5487930f246b58d911cc614240808e6c879317fc1e48d6b09f636441658de308fa1c4c707870f1cf217cc2f58dfd0d02196404380d504f635ca6f1c72d0be617ac3958479068e576c3be4d9187921cbc39691c88bff0f24397872d09f631c473e43c98bfe0f246c882b10e5e1cb426b8ba69b231cbc3968731296d0f262ff85fd0be60edc05983b1062235ac39685eb0e621cac27d8d911cfa0b2470782cb07921df43408de316ed0f2673e82cb1bfa0684057872d0e6224fc49e86f50eee308c1e486591cf21c3c73180e12416378e92982791bc5364639787311c5a0a5c4fd8d908bff17f42f983b10602483c26e82b90e6204c416082bf0bfe17cc3988e7d0afa0b2c0b9822314e152de26b8bfe9ad7396409680d31ad552d615982b714ed52ce396872f09f152c677291552072526e02c82d9040543562f485f9071d36be6d684ff1b5d36ae6d885031b5543262f985fd0761430e86490c30346065486a50c3a192430c0cc90f0a193065c0d281a1219151d606e9726a8e7086c0c3c1a9030d50ee22b8ba0a84f0b0415f8a72a83b1bc4226540fa38e2f1a9bfc4d526fe3a226c2cd8528174ef41ad514f8a9616546984d5b84be0a9401b96e11ab53c067919011023a3e42769c123021a047c7764125847e0494084810f1e0108fe7698125047d3b4e7838f730256406a701ce03229e3b941b38ed2a29f0da41b591549c07453c76d836d22e5370619480048f371e6c632ce031b8107160e28c64a80f0bd42b853ff867a0fda9fac02d28a2017c92693e185c6006a9eac0bb2fbd4f362ca94d686df182c41f880506de5da432d48758ec221d29d9c5410a7a4dd606097c4890b0fec2708484a6cf072499bc5510c4e180a356c6b10d594cae99582b319a14cae0e0932b0552320c667532b91024734a094a0b90564442429c0eb14151a4e39383c3069a197c42e92510d26214a8ddc02d23754c9e19e946ea647052c0b453218d421acc21053118be617f41da530180660cecada52fb810e0a1c1ae41258216049297bc0cf1ee9) (ReplayFast.packedGroup 6 0x7fa3f4c5ed1d051f1e2f396d08b2f167c2ca8c528a2f483432796ee841318b41c8415b829605ba034c6070d761f1ca644005800a0b24adb806880df1b3ca4040698eca01a2035c35b076901a603780050a721fa472f845308fa569c025805106720cfc9a982cb190608240808419081603fc0798eb900d6193cabb8a730c9e01a41c6865302e218bc28b8c9113a6165c75188411b9a275c0ad89d893a74914396874f07520ebc35a8153182d21067518dcd19d236bc14391208b2f165c66787b720623fcc09091748a2f145c58e8f3709a2056c4e945179082145c5058287204a047c7ea4a0b909a36ac1e190b318ae0574506484194160f0c66789df16ca2e1c3db82ab108101a600a80692a2d01ae0028539045211f4025805106720cfc9a982090202106420580f32b4e03fc1c68eb919060b2c03787e90e5a114c04c801500d64b14326957702d24ce43d484d10e9e1ad402e8ce71692324472d8dc523fa34925a4cb1d0cb24a3a539c7a929f6537c111415b8c9a2f6c90c86010da2088c0b9815a93a72ce426b8b4482b72d2435c86fb10f221cc95c87832cf2056c5d782a913a5145e17686591d3a0a9c1558daf13fd082600285390452320c165847d26a60cfc19c80510096569c03787e91cbe04cc39684530202106420580ff01e65f8c1c684ab1d721934abb97a5076a34f488484d10e9e0d2c300835b22861ad4113815102e229cc7d98c910b2e428c66785170c6e152441a883f109e082432f4a7389a22c745398db1109a3abc7614db1850e36c46d78e8c9d73214c9de82a10c02305a539c4d114e63ae258ecb1d1e6f21341e18b2080df1d9400285390fd2105cbad80ff08161064396822908fa0b2c025805103f24e4c3f0806f168600543a780992f493cc6890827b1fe52c7658e8b2307862d1258ecf31163a2c5c2c54f3187862134763cb33268e2ca2761c3c318d53ae65c383c32bbd3abe42692f71b5628cc32c914694e729cc75782b516c93abe1e1884d17364d1c5c64b1796462c5c2508b189d57127c59c4a7394e60f0c53c4ea3a1de3efa74ed0ed1f793a367e582812199282e5d48b6b13ca282c5d84db19e963f5408e902499233b1c89d90ad225e44dc87a80a719212d2632997770b3e2d226d7c2ed0b2a0a9c0984dab909a0f0c63582a717bd359e1138601076933a652982a713fd305e00d926505c528ce25084a518811fa6387935e8fc356fcade400581a600123e4d179059912ae304860d2ea50bb660b964119d1056e0988b092d0e2c0a0a1c6c1175d00163b28005146600143b2872d0ca6056c290874f0ea2105c20c840b0b46050c1669559035e0bb435a94db04a24f220a1d78929f652fc2c6814282b70b347558419082e00143298765241a056c0d795bd002a4ef4255459799922bd45b58bb1054e44ea255d57701e10f2e028817082b70d1c94e414389560d1c88f406fab7a518492b403783564bba002c765000a0f2c2908596800b0f2c29087652a3e0f2c3a780370eca10642058417082a041c75180051d3a13dc29085a30ca636bcb4a847d00960c7c03795771d7101be1c68eaf00de16640a190b71d85050e0a18f3702b61f22037c06f1b624e0c022930b0fd2045c3cc8f5b1eae359c746406f80de045c3f0406f822636ac97f81170a1a3bfa002c0370796102c20b8415020e1d9429085a3071a1d443298e9d1b5e0014abb84f708fa012c75c83b51a7a38ecb2b806f1b0a530a75cc06713f60ea49de93e09d3b1d941e58521082e3a743d44ea38e5a4e5c00692430d6a00b403383ab13f609941d493e09b5700ac6d54e9d89ee4d7a707c10d02263dd26f1c3ab1da536c601580271fd136be1a385a31d6d0f2e3b283cb0ed64d02648c36d1b610f2e3b583ca8ffb0b9402e959b278915ce0c8818d21850f2e20a87652a3e320c1e54005a3ee378c74e865920e63a8c7cb80a700090f2e16687650ae63aac01b83ca8f6f16442cf8bc087970f2c3db8251049e09142f28cbd07651ede20b838d0816194c90685c90c5e045c3db8e0f1992395c3fe802d00ce57f4abb8d8501e11ff67ad85011eb91ede329920d0b921edc66487fd2bfa3db408a8f028ffb1cb432793ef24fe1a94afa939701e11ede286850702263ffa1e5c417071a194c90685c90f6e0f2c64887fd2cae09441278245197a17941dd4c91882e0e34329862f1922419c8398ea323fa4102648d20d19921cb43298daf0c9a55dc90c95b72bea1aa4a6193a101e10f2e8fb8eaf210a41bc8238f9f20ca0f2c136802704f63242755c415006e041a74ed2031d723a748284de3a3ee417c83c8eab1f3e378c0024ce780ba07e468c8def1bfe47f46dc45738ed61d9420b86cf0f5215cc9af85e727b928ce0d882928b4b3cc40948f9e8b470ce48e94065869e0ed201bc03700ca1dac3b2859789ee087e23e821980a20a4a01bc0f9006d05162d085a50b2e339a0a1c5a3033a069485e4037859a1dac3b2951f00ca320c20b8765020a10642058ed32abe1cb43a7817f0d6a096c01680bb045a1dac2298653040a091494482190492086c9ca9451197a536c9e4965d263a43849fa8143075e181401b81451f66333c10f828f822604347be41459466333c0a2850d02263e9a0a2c7b7028a047c805901d201e167c1474ccf973a2eec5da943f177128ce519850d21a6))) (q (ReplayFast.packedGroup 6 0x274424a492b9256423c2849086a2d31b249f24d17a2d2345c84551e58e5e499a823d1e5208d41fe27e850109fe41fa8b4c50b0a1a45a290dc0bd00c5411e84b850b23053b5676a9047193d41a627e850120d1480e834850920cd47de836850b2281411e2699046a3cb13f4280908ea3b7541c6054f2f9e5e04a47ce51278cce449a88fcb251422447c5f151d38e825aa26e1c05d2152289c6e151ab95d64bcc614517598020acc5d44bad99be30141598baca15b0ae4856514d95524b245f151478c4a5892899c05d06da0d9c69250259b9238340ce805d1b5a34a48128dc11ca544be02e82e50112333a526c7cf1499403e8078bd6a24f19bc30151219fda40242bb8fba9f03048c0948f809e972f542528bfc953b3d2c54e84a1154d447e30b825f03820dda88bc113022e3bfa87ac6430775168e1a383430d090cfe19f85a2a1df4554ac39160a1db017419683211c9543460168033076543368b0948f21cd431e0e088c8a187190c90e50bda4724ada85bc61f2d5542ce3078700a15b0b0454950a398460ad45724e4d9c9a263a850c34f28b65a0a7c3c31500353dee32781d3035208aa79ed1ab1e7a421c28091769e7b13fc28690969e4f182491f82f290cb182493c4119ac9604647ff81111ed11f1679b87c30f8a22244328baf0cbe4bac31b90a09e2b0ac415e90dc9e1b08341088f3c9df33be408f81231e093be678c81291f0d3bcea8c8ef29dd70c64ac547f986b659aa185c7f9061508fe793823f1e1a04447bd423f8216042477c4125824a08fc78a81151dd5426e0cf81a52186482484d50a1952e0acc5754f7d9efa3f5e7eb97bea0f3400c0948f6a9b8302a46e05073abde593280fc6cd203d049607181249d7b183c75e4a43a5b6290a71cc60d1c71335e0c994569417282c66b506f89de596a629c5f118a5417e0d090a09cc702ac731504f8d9e501a784c6432efd2d5629a8b54880f0d5c203409b8052026a40fc343103d0b762a882dc87a31aeca2040a5814a0f42146c4d7051900f635e803c897f18cc25f4ef39de6047c7844f1fa09e3eec0888f3c8f6b1ed477981131e3d415e16082b921b9046608a81191dfd41460a882228bfb17ac2fe83929f6b09ec13c8fb4a08f3b546635041a2ee51ac88749d193a213e26b3c6511acd16a619885a8a07b59942af4a15942a284c51d4ed19da245bc771836922a53a8638794229b4336847508c27055e2f3a750cda115d1315e97194452b5e33422cbc59718ad34d67508d349daf59a41b5836d222d3b4681e8ed106ce3b5a81ec36b06da453281cc5e70bde088a750cea125d940c60b3806ea04b037406b8fd0a03f4dbc3c694509d37077c0f18e9a9abb0d3c6ae501d85560a945f05019a50638f280ac03102a23242807cbf309463022806c0332b220c5c9c2500b818256227cdc635172248f432f4f378c0e18343804e3d869e51b471e838c8eb31d6479b810f022a3e023acd0191f360484848431f800a0c7c3ac4eafa0163abc084810f200d402e80f8fa10242425a62bd56518ad3fbe07c8f5c9faf046408a8f049efb3e8484b812b1e65292652487009d9b44cc1b48ecc9edb094412794c49d5f3e1c08a903a8b470d0c1c6431f9faa3db418f800509ea13bc11485a31d5e019c4fd81c301313abe27a864d0e5a34f41da8eaf0c0221b40784ea186d60d9c7504f75a646180a6c8cd9121313d5631389309a7734ec7ad4f4b894a127c5614f4195962ae42518a9e9e1f3d04843431f89de0c7a6aed63d07690c9e1a79606863f001406a831f01fe3ef218fc31f09960c9c699ccd3082e0e32193c31f099643841a78005261a1cb437386c908f2105c20580d5071a0e4c4ec8ccf0d6a0e843128ec9285a223c1338013103e1e6c6ae8f55064e270c15a8a00864f34cc15383269a6727e425089f68edf1dbc6994efb8c5a07fa774d0091f9219647fa43d387a6415a728cfbb04f23f5a61ecf4b187a042c7284c3d9e1e042477d45238a463df40948f0e8a47048c08f8efa863f1054277831f1faa001458e829305a10c7e7ea8f6d000a46f42918f7526be168c9a9833f01aa03fc27a831f1dd230f48b94ee99dd230f67018fef201630f4635859518c1402e426859518913fbe81e811f201130f651984a118793fa67e68957093e25d27f2c49f14593f5600293c09f9b25244c584a312d53d567aa8fe3023a40ba7dfd00104f6449a6aecd5d207120b605d882c9e6b3d2479a81091caa2d2432c90089f7b3e9c80f811f1f413ba6a5891609db73afc77486591db53e9e08681131f0d3e56025847c9eeb148c23e4f6d8686147c23e4f5f86860fda793cf271f2a047480a4f5d9ebe3d7478c81111f0d3d7608581091e093d5e7ab810b02123bca7abcf1f023a3e327a5cf971e52047480b4b49a4364082539c3a11fdd26465398b4913213d268f290609e6f40dc0848ffe9e3b044c08b8ef69d8718cc0984eb989423d22757c067141657d274ecf9b02523cb2741cf97023e405a6d8c11f201936be1a7939c9b570e2c08290d4987b165461e438b8bd217e41c54ccf8bd217e41c94c91a49a4aac60b4c538bf64c5a5a4c215218d2c76028847c836f06dc95447b78f6e2db2539c2111321282ea928e3a93b30d3c8ed49d3841a084478e41a983524bba100c5e90bf608020f8c1f103ee180a420c5e90bf6) (q (ReplayFast.packedGroup 6 0x7cc87a41f78c42076607c81ff039e03c20c6d7632b61058e1ef83d923a1054e19e8392829f47b4248414b809e5e32076d21d02c641ac68b892b231e052c397848f031a03b496f936f029d054615f82b90f6d053e163877d2e0e1c14385814f0d6a1944133815320a103b60b1892b031a035468b848f01da41ac0a581512a1a052c0b1892b1a2e41ac076848f031a03540a891b7058e0764149919500a21ada0ecd1b701da5c8404c866282a30b1c8c7872f0efa1c1438586b504ce054c0a881d920724ac20eccdfd20ba07648a691ab07861294539908083b3447c78a82a703ed06360b1818d03b2189407c968a83b306349b782cd0296463c0b1818d03b224ac1a9877c89232be404343538d924f3c9ca421793fa0aac58641d9a5be41ac6fe91e303b246dc25b86290fe60d4c6d08a3120ba085c2ca82a5026106360b1892b231e052c166818d2a1a1df4248913f05f64e52248cd1709221cbc6fe906b1a2e13443e295fd2a1a03548a691ab0786129469d47c5aa1a447c379822d0f8a1924b8e8c028f8b18247cd418d82c60b3468b849102961cbc84291b7031a0914317945b10c5063684291b702c641ac8c7818d03b107de87d8a70831b052c8c78163059a57f484291b71a2e12440fb818d0c921f141da418da31e37f483580d5049e46dc8c7818d229a09fc1e18fb283ef37f4afe8d1709221cbc88f909d0c920ed40f983172a16072c30180d5284e07dc1e18d35094a348284ecdfd2caa08b468b84d11f373e6c846c3c3284d42160b1892b059a41ac8c7814b0efa4234122909d048a0354835918f215a17248518353210a29242cb924f04360f0c1528fb316ed42b632886cd27b2198c9ca81f306825e02851c22d1a2e13442e483530b2e0f0c8b3509da3da294461182a516b94236afe8662a10b165c90183c3296d37f685690a28cc74654366866327b1218eb0387c583e644fa1a9cdfd210a424c284908c82c7218c1a995b110c642740618163036a51e20b1c86306a64e2484e8863029648f492a82d107b24dbc8c7877d07360e7c26880c3045a038c1de91b322f2058c9ca967f242e05542c481bd146241748df97072356290c85194090d821f141bb935b182948f6431839b01da3242901d1170a1644da8f6c2bf010d46fe85691679e6e3e6a84ec86307be0f640a582d3059a474475dd36f0ef93ace7598ebb03ca4272759c1e303be3aca89bc113022e3bf2431c863243944d67ff828121c9441ea1e90dca0bb28f46758afe90c7052c8c7939f07420e7c1cd886320ba44d406a939f07421ccc1cd839f09a20ef485982d3059a1df438287110b0a44dc74a8b910e9a22643c29107222e145289bd7072c6e490c2528f911872033c5c4505d90c6052c9cf839b073e0e848c7905d226b44d489f932727fe0b4c166804d0e0a1c442c293b6a26b44d489b82d1264e1df436693d8a26f0b4ca829458a0bb4e7c1d080d521660b3489a91b7223e417289ad72125a20a4a859d1e328dd417664f970717a2033cb1b92431f214006088900090c7052c07c939f0742463cbc380d520ba44fc99382d3059a07e438295a310c541763be8d868297463c0a54e7983a64b52520c33d066e0b8a40bc3e907c61ddc40b4a3f8c2e42ca4c8c2b9057e2dd235bd505207202548f641f58cea5faa0a5c401029646fc07c96a08297052c12a825720ba014c12696db07c61adc0fa46f3a23e28c41558a3c8d6f44d4b8390bb223d052e90e82d30eee03b439783590c86052c73c939f07420f8c1f480532cc60b320a5c6b720ba5b6c0a581f5a26e0766b83814fa23e0ae451f82ab1481052e9cf864306b21ddc07684010e5e19d41cd83a1224e052c0ec80d502a6053c2c486f313221ad420786cf24ae445c0fa46b78c860d643bb80ed20ba1cbc35b91671cf30b3407c8e79240651f481c52038c061a040e893010486305a8b3d05d0d6e44d485d96db2e0e447e15c82c1152d42ee25290bb16020aac4f950bb854e0aa44e446b7a73e134432183590eee038c20096db0e5e19d41cd83a107c60fa489382cd050a47bc11085892f4e1bcc42486b70d9e42ec8b384a52406447a8b3c4d10c86459c8d550bbae0e42ec883c4a5284d42ee821923d217648fc2c9813117860abc56e414b8296542c883816ea4af2b5c53d82b3151d48fe36994950df948f661282b31799480e34c85852406220499982b917b1480e8cb91e585724c628b3c6990d6e16149a790430e9a42ec44a882f05722fbc09897cd1849417690e91e50396542c82e91078d9e0bd49ec50bb8572304a82ed1e50396094c07c885902da578c16647db8c6a1f6c2454d179a2e459a822d78720d25434822916723ee3b8c0f181e52216485c85d5045af0e41a4a868d1723ee441c2858ea903c6079482e92172089441e8838edea3ef465430e936f0bda179c80f95111aad441e0f181e5220e485c85c4f3b8e523cea835d135226d41a6834906aa33b582471f503f83c240fa539c11314e6445a495c92b2339411e823923ca27f1b249ec506ba27e41ac2829144a26f44fc835850f226d1a7e34f86a70e2d459e8fb923f0a0a141c8b351f7a11242442819080a0ff523438b4d17a0fe345a834d06923ed44d6901850b0a1a44d2921c50b1fb604447a645ab833e16aa91fd16f0a1e45ea91ed09522fe14148c4521d8802) (ReplayFast.packedGroup 6 0x2122509c1b102d1273e03680f0851f0a3c74148919f023c4c08f8efe90c74a24beb470d8e1a047c0918efc83e307c4431488da6ce0724a894663815e198c1e183a483e345b40f84863a2da423a3dbc69d0d4a1c723cbc1a11bb116fe05381a10e1116f62df85bd00a51c3678881291efd1c260f187971911198e05781a11121172e36484328917122c51845879b9a43fa2c1d1372fa1122e086848a896f0934afe448b8226046c7c144638c124ed2221c70d0e121ad21bbc7c72c0109d62f785f70d0107c684b8503210d063608581091ded055605d81f100c5054e089900680bf0c240a9805f236e21340aa86630b9646543029787142a543462b86bb096e476c22181c1054a097c0ae87cd142e09d20aac1530cc606340a981550cc603ac8ca85ef0bda179c36696db277a468c00d932105c2118c1d8415582a6198c0aa818d820e035480f812482ab055402f81532f0e038c8db884d2db654349b791950c0a122c4e787c522e905560a9818d00be054cbc391b72db6038c1bb415382a6055425bd18f18e1102693292ac82ab054c33181552512041c06a955f02490556331815501aa218a0fbc1cd058505560a980d501d6463c331805f096e07dc0aa92af274105563db805f0cc6054c8c780f901aa12dc0fb80eb0e624abc2c3838d28da51ec17b82f105fa103c00d84090bca0d3c02683b102e23eb42c1815488131024acc90188b0f054c07580d507be02640a992af0cc61024364858723451ede02f866302a6463c07c80d5096e5a840fbd80903ee1edc44682ab13fb41b40898fde911b0afc5d847b79472288c2518a0684cf566c133458783aa57ec170801a896f161c0a980f90eb2463c25b47598e6209149d082cd03f21fa43e393672a1d161e07c8153039a2b849de9452896f017cc0482c11e8110263be8f7c82a7198c0a984092b5231c2204c663081241b40a984b720551026204805f01d912de06a81091fbd10260a98663081203543ac440980be198c0a995a9020e02243db415382a612dc071805f01da10248ed8443142a097c0e08299259622342c3911119c9161e88892f88813017c0a980ed0cc641b425b80d513f657ba0a9c4b70cc6017c2c394c7011218b492681cf0812054c7b645878f6e27ec2c347b7b0120ae48074377909a543436693d905ca273c1bb91c7112e4c3c15c87b6939f30145a08a350f9a332a3e2c6bb0b3e18d48e38c19112e0a1441f94ad0599122e6438c0b19562d1c6288cd10dae0fec1a68f3b104a122a0f4c59f03d11ede4fc8b07234a3002379d1171d39198e27c84b780be463c2474491859a19c4168448fa38a302c15f8b6a86fb0df4ba843cb9fc6044c83843a3849a44f21bbcc0b14762d1c3e68cd0866f578c14941f7968a2ccc2518b1681db07dc07682ab260907de5a28b070552273a076ca39054a302205bc6c104be0dda02fc0b7091e017c08391f71a2d02de247805f01da0e8c0fb8663096e345c83496db2a1a4dbcbc39195264217b42f783370f8a078c50a87010b0e02dc71f83f707964d320fbc4b71a2e41a4b6d936f2f0e465499085ed0bde0cdc0fb850109fa284c75281e320b107deb6d8d1726de5e1c99091950bda17bc19b950d092241140fb4337a8de42cc8d1833713f6473a0fbc0d50e02345c16694e703ee02dc1ce8e3f0de6142c83b836d0f6d1bce8a891810ab642e225bcd172db6118e19e950d26de46541fb81f32b36179ca4443a3891e345c8fb805e844f3acc8578e8b21ed017e06a805e83b3089c7b04163a2fe400c215916080bf0764083848f208e345c02f867b058e546c3be86c9096d017e0ec8107091e345c05e904701da1bcc02f839d07460b340b191c901325f14a2881c9044647bc1f1833d0efa1bd438293cb23c227f48bd8fff22be454c9a6846293fb27f4518d01b023e3e724fec10d0a1640d23dbd08b1f3a41ec83b842b2b0d1bce0ec848f02490e661f192e4844f3d6c2878f2c83b3123c11381d91a2e0f640b1904707ba1df4834839901d64ef400d926522d10e66b8393950de5058e1ee82cd05a6058c3be4227891e411c68b82270f6e03ac2c380b7073202649d08d85277a1acc337801b14820fda3dbc0ed13f61eda3e2d10b220a141482d47b7891e089c2c346639dc63b742828ea68b0f035408c422783b2123c68b9069208e03b41a9822701d6472406a93bd03ee006c93280b70732290404c83f70cde3612248cea90a163b7a113d0bb044d123e07684f8844f089c1528eab1645089e7a5849f17c107460e88651044d0d4e5028fe5170107de9018f2e83b303b424780f903b2073c1ec917883b307dc07c866301da124436484f9208e0b1c38287110fd21f1c0fc81d90ac248b4a8741d983f21f1c83480d501c60764ad185eb0bde189c424920907f2088c2c3835304fe45348d58ceb0d820a9c7208bfe86a741a41a98b911d2a1d3444992510f6e1f14431cfff022642423dbc7b7056e5dea3f9c6a708411f1625094b51e951ede561972b154d12460fb80ed0efa1242331c1f701f203b4248877d0d92198c0e791b322f2525cb9d41cf8c5a1fa40e7927a8cc707dc07684910efa198c16646b7a98e05b2331c6c9264e12de8d99498892313e4823448f89f2345a0e7c1cf27d107de07682530c4207dc0e692dc83ef094c0fb4353aa0e3b54153844284cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x947e38b52861317ec35882a31afe0c248db80ed1b3e04346c14309820a5572109ce4f0bf61ac4151808d0f4a1edc2a885e90aae37ac1099557020a07fc81f8ac91a8a09b46d28d9b30063654c088d991142198a136ce4f00ba0084ab78dc700b2079403a8799096a4c2c45680e91149084e0468deb1c9e1e943db8d7f00ba0b942fd85510bd2155c6d5810503fe2b246a28dbb1162251c47997f5302a09b4c06408d9b5202320c9cd9510fa6044380408d8612064c082953f0e861c4481a82130eca05dc069876f09ba0e84046474383261a942a885530d3a1c5c97381b927760e64195c02f005a1dba109cd7f020a54fc2fd86b10aa20a8c10082130e220b1c6738da7236e03b2109d53f040217ec35882a3032635fc35285e90d3a1c5c3a186792e1203b402e80211c46360c6aa8d1f1b7e37bc6eb832b03c200a46ed41939b52414ca9f805d0aa2064c3888213207e555c10090352a9647f46e34213a36e54fc82981930e2235fc81a803b040217ec35882a31c9e5c243bb82c701da26046aa8212a06b080402e85512069064e02e82e50bf217a4829838f2a7e35fca918201032636946ca8d131b3e0da40f28a068327414ca9f82010bd21a743a185fb0d620a8ca918e4f1afe0174010803b2e1203b46eb8d551b7e00a40c992fe9b8f371c2878dc4a0a71aac08288489b4f01742a88d1f1b7e369c7185051807636640538d12a08b0174aad95671b1140feaba8d12a037155c5094deb807636940578d989aff1a9434e8deb0ef235fc35285510bd2154c34e871725ce19e499793ba9bd71de438d4da98d5603ec4244d7f9b5203ec6bf4da99b5213040834dbb80ba00843c492ff25e236946bc94711a2536a60828d7f8ef2151a68ccd950326365a109c05d004204e497f87ad1b6e4bc468c8df5042635fa6aacd9f01be388a6a2cdeb2fe6066c6dd47bd8f7a35523d2d01b0f4a36a2012c02b004a3512727c05d06520cac72745079cd6394c2838daca07b06cc99850359b2a367c68991fd1b65409e29d871727661c6a80dc0e101be366a6f5d7f31bd535566d480db1aa940666ee81931b8936de0cd81951b6d15163288544a023012c02383f6a00f168c23e4fe58aee258267dc9f319f628427e8c84d12fe164c4c14fb5a56a58ac3804fb18be217a47d8867e99ab012c0248cd49abf357c6cd80d91aa9357e06b80dd1abd3ec6c0c86829f575414b7c4f458752190c1d095e90d053946728827b1e893e7615d82b516d53a763b486411d39052e2e4814b0ba6479c1a292828ebb1d740434f9b8c36187ca3195210d09383e06e8e0e82db1f1c0fc87e9245a05b27ccc3851cd93e365408a7508ae29e27c5c61b2c49383e06c80e11f3136c67078db11f193e0e3218603072e1a0a7c0cfab20c93dfe7bf947f1f213c2e7bb81111e153dfe089810d1eed3dd634294770d053dce2cb83c315f1159e0fc856703fd3db6991923502e13cb618d941c9d9f123c8468f2c8423084476744c3898618a4b294f458502435a1a4c46b06220d22515ca2b04662b02786cf0d219608547a24f5b8bde4c927a5c3250656452a746c44d03e610820cfc1a5033e429213cce8d04f609e47d84ea58dd611b47524f3f833e42a279dd0d31f6a3f4251cc6d30dbe28e279cc6b30899175e8a490b122623ad48fd4211841a0842050d4470142175a5d5c01b26ca4b3a51cc6db178110e622084388aff28e42bf8baa9dd71bc47754f2da29a44f45e583c318460abc5724f2588e6014a791cf8b1f1d3a7e74f903f20a508461088f38829b3b240a691468c5746a43154f1b836605a278ac5950b3e2b3a281c32f0f1d0286282850320cd026e050809a8c57073431587c70fd2180a767d0c51e7d21be316886e8c2752e40d986251ee907b60ae861303d90c7626983c30639282626c8a092f7539fe22b8ece8baf44e4287906c82bf39fc0af88730bae5dd22dbc58f0b6d3c4e1fd84d31ad93c4622b858a9dff16547d44efd8d7a3b3a76fc7250c7a06fc8cd4edd8da61ae43364ed5a65253346d74ecd885614420dbc1b7076d3ace303903c9d5700b401990f48fb70fec3ed4d8f8b2a363a754c54b0c7638da741c6dd1d053a9e35c86c116593a96364871c8b6f4ca42db4e9d8c361a0a1c8c3ed0c3e0e42741c6df1d053a5635c8b610d82342a6adc59f1ab507ae3068233037e07aa67dc2b313bd01a62cf80688b734f44b3a45b785da33ea189c649062616dcb404183830616e4b1c4e8b89be50da743c6b90df53a0e3698b94810346bc9ed816501011b1e3638716810318b40404dd9ac5e59126d0c6cf2d9d363eb75962f1c7135c6b3a8277084933ae3128cea9a7758bc32d4d359052222ca144d218d9a12cc9ec4ceb85fa33aa356c64526c21ab2675c6cf2c4933262cf942090931a944244861a6661cdc30b8700884f182435c8635175e4f5c4448887257220bc2ca8861084e1bea435cf251e463c6c8fe8e8684c71b94131886a872b060c1ca4c8988f24e5263fc02518fd321e2f8966d0775315e766913a98331aa438c4c0386b6305a5c8d3b12eb128c682f8a312156066c8784af9909a3324a9d4ae1a02204847c84a73824e04b47b9408d9b1e04246b8405780ae0232331c01d0342078c3314a398676494a518c1a32135285e02e82e521a92856813811f1fb1212634e86b10d5e) (ReplayFast.packedGroup 6 0x39cc012c101004902962659010804b0094017802d01f61dba012c4cd004a1a940808193098202342f881f5082a029433c808d033a067c0da8398833b02340ce91d283eb0404082955d03e9029633d80a4833f384c0ce884c832713340808105004a13042fd85510bd2155c0ff8465082a08040b785fb0bd207fc2a8819319ce198c6d3871b0e02067c0764201820a17ec2f481ff03ea02343a986ae83eb009407d84650982105473080ed0902367a0cfc05d2ae61414974419d9cf636d42828e66814b1d6c3be4071811a5ffa022c5510aa607d42e4402580e2556403884c1004a0414022867b0402132c85983a118a5011633c95591141009608084cd00e2556402e82e5098201c423280451b5603ec0828025082a080481a819d1c62067c052419d8f4a03b40ce903e808b119403884c1004a041429c4025811a17c42a88553303655842e498172a46194c19d80252c463404aaa810501da367c01d804486f7030c1a1961280e313340808415093a130408280fb06f60dfc07d8105074201c21bfc2cd0bd217c434085fb03fe02342a8953f19ce084c199871b06fe1df43c486c51cbe1ef23c4c08d0aa600a445d88c3116e35ec45f437f8bd217c434095231aca28d21bdc08d0aa2154c2e4837b03eb60640fa437b859a02342a985510bd217ec08281ff0aae2b2407d959506760dfc1bd86c501a61ef21bdc5570aa22b24bc1837a8d8b393c828805d00421e246dd92f12aae40fcb189044832717ec2f481fb00ba0b942a881928d5f02342a985510b923ec42f885e903ea1a0a29cd53f058e2282022ce4f00ba0b94c068d55008912066c1810f1c55029681a805d05ca1544c068d550ab6252c052437b9b6e0dec6dc4405811a17c42a885e90aa617249d586828427285c046805d05ca15442a9980d0ab638c42cb8c54808b011468c81390f6220341eb9018808b0174010804525fe203c1eb8da4811b017417285e9011a084c025804709021abc20285390f6e207c36244058d5e1204109808d00ba0b942fc85e92f321edc29b881f072603cc86784050d633f347f492fd094a2512202c81f2aba1544109933d090217ec358808d01e60a8c20286af0bd25e647138d291b92228c0f288c4903f03fc04647b7890222b410945ab8eee40421c7c3671cb9084e1c785ab0d5e023410980c1068614dc2f4805d05ca03fc362c7771d9516ae35785ab011a0e3c10980c1068614dc2f4805d05ca1a9434e881f0e3260743a1438f8bd21abc04682130182017417286c5071e1edcbf683450e8703fc76546c58d5e084c04686a50d3a149c81345ab811a084c060838f068647421c7c08d04260304be282c926c5084e04686a50d3a1204109881b0e861204046821308f2215a109c38f0d5e571c2f48481011a17ec2a88557042616ac38787650d8a03fc0ff816e8d8b02342f485fb03f611b494f8c7101fe198e3318e2a8b570174172838b0bd21b1404685fb0b5607ec07f8e7322661e6c5c0421389021c54389808d2a7e03fc109474385961c62357c1010119198e02e85511cee34ac8fe8dca89031a74046805d05ca1abc219438f827e0232195c5fb0aa217a40fe97f90e010a5e6fc8de1041e352a046c38f052e0234416870f090200c4458802f1abe556420a866306c22d5419580f9226640922adc05d1b7e156c71844818e860234416838f00ba0b942408b550f0f1e1c9224481811a21f42408743020d12061c7874300ba0b941c5808d08f245e424048b1916206940cc8dd2916338440cb8de4814b01747188d1f1b060cb4052482d871e1a9434e82970e3219e4416808d115b00b4505482d871e1a9434e82970e3202341a392d926e10a5e1c7808d0d4a1a743898715036a54fc14b80c32e12207c65e805d05ca15442a992b51c990a5e14b808d0e2a1c4c456882d1b6a17c42f4867d1d023974739850d130920b604686a50e261a741c7871508f254fc41688a0915b023438987152a7e0414450c20100ba154471a8e811a5e47f46e74663801a01742a9855508da289c5b78e4b2a6a370a1c7c08d071e017417288a1199e03e4236817f0cc5229626e81769143132c1c745ab8d4a17c42a885e90aa61a74341903d0e310e3e2d5808d08f211b43a1838f0ef21ddc2a98555011a2dbc2f885f92022522cae3876509f121062fd85e903f6017417285511c4e37e47378dc927a6444a2d5c5510aae16ac0b7933d108201f492245ab811a0e3c38787130aa615542368b6f0bd21d0c36287790dea17ec2a881fb0b56120467391331b4e228438d8b80914302343a190cf10fb5fc45054481890202322d5cdeb00ba00846d68e6f1c1a550c7238dc901ba00ac2d54743882a0232331c0d50edd0e3e04686a50be217a434e838f0cfe1c64a9f82970cc60d0c6ab82128e37077c0f18d148cc70e3c352869d0e3217a42fd866303fe406c1094663811a0e3c352869d0e3254fc2f485fb03f61206a288a0a871f37cc046430980ba0c841948e42852f11dc046426d89960fda109c5fb0bd207f402e82e50aa23ed2046c6ab109203ec3558849011a1edc6bf85510aa6084cbf684cb2339084e04687b70d3a1a9438d821309020cec18481050cc5067602e82e50bf217a41c7803b2ade371c136829703ca0674a9c89f28cc740fc02e8e4f0cc636946bc949b1b45198e086956e804b)) (q (ReplayFast.packedGroup 6 0x5bc02283a10cc61d5c4524055807200ec00485f10bd2576c33e4039804a018401c805480c300240ce800b004a017417285e901820d0c3a14055804a571c01d800d0016002402e82e50aa2155c1c580ff2aba11948998b8102de2c5c80e8212807700240ce800d00ba03fc01d836d2266124c697403b804a017417285f90bd2002c046819d001203fc1c984650d3a1d24aae95c7071e06ccc0d800d162e2e0480e97fa801b0024012819d007639bc02a8653032603cc07f800d1b190156012803b1cde002402e82e50bf217a40c980ff072634a4805833b06d2394a01dc009004a02342a885530b92606c1a386531bf2565470680f301fe389c6c685bf1a51003616580251a52389c6fc83f1014e1c22005c13f00130094046805d05ca15442a98557033e00240248031006633540058dad2eda36cc4c1898f2a6e05ac8d4899d094a44bc4a7400b801200bc006808d19aa00cc01880230092067c012805d05ca15442a9855700763f440058361199e44bc2238169026a370a005c00b001200ec016802f00ba08041b680551a1e04446864055804a0024005819f008e012402594c101f246a486786b0801700240cf808d06fe002c2118f94807700240468cd5005e35d401681111a9d002e0468cd5006643b4017800d0062008c012805d004235bc6f08e471cde035c0cc82d90aee0c2c3c04009804a017417287870aa2155c005858f001200ec3d19034807700ec01295c7034e002c2f4869d00c21d2402a4061834e00ec2808009033e002c01295c70b1e06742a885e90aae1a743a48465020e55741a98b172fe205bc331901d2afe35040888d62807700240cf81a700160094ae3858f08ca55740224009811a0674012819f034e002c0048cd30846155c2aa801b2b8e163c2f4869d00fa1d24232804506a6015458b803b203a14046cf4055811a15442a984a5093e330c0fa8cb880771a7401285e90e920174ac38b17203a386ca928e2a8013067c0d3800b0b1e17c42f4805522660cec1cc867d0d020b1caac903522660174196803b0a1a06246928e0901ba002202ac5570aaa00940cf81a70016006cae3858f00ba17a434e806102fe01f43a48465008a0d4c02a8da51b3e0d9c80e8b1680ab14346c4810b1a8d01162ab855102de1a7401285e90e9203b42ad95928017069c0ce819f011a01742ab855500e2334c0228db30076006c02a81771a5a0db403b879925e21fac3d6819103fa14047408e7716aa549421f8dff21da54d4199800a83fb00ec09c419180ba010406b82e91aea0b646f88e4a82ef01840bf8d930216353a022c08d008a01c60ce8025034e067c046805d0bf615442f485530aae15540bb8db31b4a606c0388347071e494c19483671bd656540c881b31b2e366c6ca80292b8e006c02a82031a26601c0fe800b286a0a2c5064203833e00942f4869d00fa1d24c088b8082ef017417285570aaa00ec0bb95511cb60d9c286801b040634b43dc8809079d080e01285e90d3a01f43a483b91c6105de01d8025011a01742a88553303617240388347071e494caca8191036605dc89982970a1a395c6ee8e091a4a549401480dd04050a5e2fd85e903fa023402e8551109a251c6238a0716325fd4145815d20c637120bbc5570aaa006c01295c70be217a434185fb0d3a05fc03e874908ca08943b481770a1a0d4c6fa8dc503be387a0bbc1770d3a00942f48749201e0adc7a042038612002a0d3c19d033e0094046805d05ca36b40d383610716333c66980611b1a080c0848d6e8407108c012805d1be2561c72341a7804a067414b85510aae1554101832b034e006c420807d02dd0cae0128b551ce5069e0128d29040601740ce82971cde0cb46d6803b033e00846fc832b2a7e383406e881d009a069c7af8de10ca600a43cb8e268657009402e82e527a60caa1dcc46501d9080e02e8025033a0a5c737832d1b5a067c2ab85551ca6006c02a83b90a0e549472382d9040634a40bf8e3a877301740128e6f065a00ec04682e50be215442f487410d0219f4aac82c727a63724706897d28e90e66046884d0aa2154c623859318910a5e0128dad0076023402e82e50aa2154cc0d85c900e20d1c1c786532b2a494c0c881b31c1a03741cc85ff052d0e66012805d06420ca47238e532a4a0e746f88118852f00946f080291bf2017401083a5274e076cbfc9451052d0e3e046980083eb164c658419f833e07d40ce85f1006617e4016851f07750dfe3eb808d19aa00cc018802f004a154c7378de11c8e291c7f24201811a15442a98955129e164c4a641f58402067c0ce81f506fe14d42f485f10cfe0d0c96c437f804a017417285e9294e14d428f85f900ba11a41bf836d1a5e05fc643437f811a0cecb544201833e02342a985510b9217a40ce853530364cba0fac19d033e14d40c9419f833a154c2aa819f08d22dba0cfc20103ea009402e82e5071606742f885f90bd2067c6d98da506ce0cec33e852107610cee04685530aa2165c62a8bc518b9067eaa6803b040207d402e819d0a420e3c27d85f10bd219f402e82e52aa200941c5808d0aa2154c7408e5d0b2e023402e85510aa60d9c0cf8c5518ba202c5e287eb0772392a100c19d011a606c20241f5804a06746d681f51cd655346f881151add07d601285211ce5067e1b383d6833b1aac01288488327) (q (ReplayFast.packedGroup 6 0x2f4c95e81d325124e849de8c2b131203ac35086a9094230cc00d87bf110e20bcb7d85c729ea30c42c78c2f062e4812261c2bf16f110165bc82bb15350eb695b9192870f041caaf80d326750b6637586c907fe0e62151c5490b3e2142120c8290f0a2064a94851302124a6a11cc2c7058a361a0f4c6c122220aacb7f419d8c2e1cda03fd285095212f41ed834f017601fcb298209071a1814172819d0e4607a411c877904820a8c26882d929f20eb43a08e8323da344431a89c12fb229aa16ccabb157e2b146888ac0854704fc20b853e848312f4824423987b601fc25e838d027e105c2a341e989de2f6c3b5884324423eb20cec3db097a01fc1c682e5098602ec94284a906c22b545618ae30d8a06740f496c315d507a625e84e31a22379c573419d91c2237c27d87790ed62b9c57586bb0da6167c6ac949f0c6a4c3c120963f10f20cbc11c823b0dfa0384add407f897a04fc4de944f080a1dd43b5877901764a14254807f15aa2b0c5718aeb13862ad457396e703d229b203fd44f080a1de405d9285095201fc55d89b9157e2b045309111260e332203fc08500fe10143b5877901760b6494284bd07b6557c29e84d1070e0674a8e8d6905e200cc65182a2870f1cc4151c551151d0676aaf853d01f2101429084d1289e1dac3bc80bb05b24a1425e819d070e4c8415183ad0aa32a4c54c8a95072300f452d419da89e12a43ba876b21e61de405d9285097a529c8f882e50722067229ed285097a0f6c1a78cf3076e33e48fa85f30bee1544b1e419d833a2b444df8ebd055629a20ceca3f29f20eb43a0855d266a06721c8c391178a2b642cf8ada880b02ec94284a9097a0f6caaf906f0e36179c2f985f72c7a192417b82f1080a1344275813f0a8e114c23b85c90e1217fc84c8f71022203548044405897a0f6c679853d08d2101238dd55f20de513c09f84a9261a43cc1ed955f2c8613ac26880bb250a12f42a3845308ee1c2438d83ad0e821d0c15f8a808e8750dc8f647418a922b945748ab70b3e0fec5428d3114dd0eb651f8ad715a21c045698a650c6a0eb238dcad515c62b9ca1b8aea8e132aec55f8ac1286e2b122ffc391178a2b7c56c8adb1d162aba1c8cad31e2a2b4216cd285097a0f6c1a785ff0176480456a8ae307221e9c277906f15ce2f6caaf8301071a0b94a4f883b10720b649068adc87230a5488f8aea817712f41a783910ef602ea362c3db069e082426189c2817712f41a7861f0c861b2c99794e3017657622ffc709250a12f41ed834f0d8a1c6c1c885ff2abe0b94946975909d63eb415c8ad7289e271415496a31d791b1638486c505721d04a2789c48e8303a430481c1016e29ba38dc2951bf91c2694284bd07b60d3c32687a709de41bc1d8955f060208241c6839105ca1c2438d82b114fd1c6e154871b15a63af42c8920d15b51c6e35c886111124c3c95c949f05b248345674709937e1c044e0859f1d7a0a9c4d746c5895212f41ed834f0e1241bc362955f055208244dc470989520ae456246c5a50a12a455d84bd07b60d3c3d3906f1582557c1c6839105ca3c1c55f46b5926a4382357c9d30ff51ab635c935681a31db406893988d5706acb16436786ce138c2728c768d4b44ac883448b8c2a183c62a41938326122a33ec61b0b7a19f234ec18502990cee160833a8d270ae460d468981c602da33cd28927424ef40758f872259198e2c7942518c5192e07182128c27163c2ca94d08c07492415145fb8ca2229a004c0091e8917e60048f6c8be30024b4745e980123e0a2dcc0090c2510e6004843882ab00240aa44438012110a1bec00906f915de004921a8ab700248934557801253ca2aac0092141154e0048f548aa30024760453980123612031c00900c50ebe00483ae8a0f002490f450380125c72249c00923e51206004893088cb002492f4447801257d221fc0092d4d10de00495e6881f002420744058012521a1bcc00906f10fc6004887e87af002421b43b98012180a1ccc0090d690e3e8e382bf17990e2e30b8ede86ff18d479343698d125c121a9c0090c8617bc3008352848f191412343539e8a0ed20fec1fd06a50d9e66084e1193100e631081cd00710d4e64f84e1198d0cee15f8a7686670acc5ee42678d725c14443882f111220fc304858b1af612fcb229675005206541e3826686570d3430487232e0a39049f98888863b138c038430b8daa16546ec97c6861316e416c42e98d725c14443882f0e4618cc2ca8d711af50b6636a81f4856f4f340984297a026405c1b48e9884cf0384281421389c62192101ce931f2e0da47c942019ef20da474840db81be036c7d041fd89c65cba0fac6332dd1069e3a59056833f068ca8a410f95c2043c08a8f76833b471cbdc8ab283331b4c37e4193823629ca0c8c49f0639062626f87da816f0a9c05b418389b24c520bfcb91076505de0e986ac82d74a34133414da1a21fe2012c4bd00490376350814c811b192c0c14071894648e49488689069a1a3cb58848280c31de47e2405d85924efa02ac60b0d2501163a591dc8077056c84f40398e623992012c625263d003654e8f4080171aa480640098d3a17a42fc805d05ca009400480390016003407980ff0e92433c1c986b0807300e401295c700760024006800b00ba0b9435285f90aa217a42ab80552fc603fcaae84650726) (ReplayFast.packedGroup 6 0x25649a3882d8eea26b240cd0d1105a203c40c84d1006600c432485890b1e471c44a882f0eea247c2e388fa905b434441c86d3105920e62688033005a0d74274928312e601c44aa482da1a213440198031005a13a427592830c9216242c78839112a224c4179251105a23b447894ab11d520e68e382bf122520b635c86fd0b8e4bec48280711201207e27788ff133d2076019802f133e25a41ff941c90331dd44d1480f8eea26a2406c9630b2a2592403d26309f11f1630387c490071b04bec47fb88d21d0211fc033005a00bc11f427b8b2a00c4017817b2c8e09ec7dc4443888651923fcc0ef2e8d1fce3718806888b0b941de84448fd70ffca6a451d951a2a24545851d150d1d4e9c78727069a06fc91147498ea604c2218c45709a64e3c24f882524d2205441897bd08611d16120888a87730d3c1dc45b9869e0a742dc473f8d7a1aec5a746b581122762352c02d006643448ff90108b734ca42dc91ae877318b41dc461d8dca15ee2508f128a3b134c9a3444f81e6017a1b7c359273e1cbcb6292df0d6a0df214ec08909965d3a109c9c705522bf202acafb00aa0ac458741c3a956128c69a405580aa49bc535923703862d8202ad23716c21d7c5b0876b16be01544eb836f161e113c59b829d11f2213426b87690a2e0d748cf93bd14d618240718637035e03ac590801b254a0f0c5b8885d0cb62d342c782f52285015602a835d06de2c3c14e88f90ed22d8429c923280ab194c10980550efa0a74969405586de2c3c14e88f900aa502c21f405594d608cc31b81bf0426213428e81db06de2c3c2278b3709ae0154590857b1052222c9618b5f277a161e43b8ceb169915ee5358233089e2cdc109884d037e18dc26b8055164214741b78b0f0e620a7447c93bd0c9a0d3cadb83b9165a0c7c0eb848501c60a7c35087d684271dac28e8b6106de2c3c2278b370eea2d7c10980e3098204fc1c3d289070d14762278b37053a127428e84a1232a2d7a28ec84d0ed6200a1b7c44f166e15ec5af836f0b0e2c8424f851c86df15ec5af836f0a3b1dd4426436f889e2cdc2c38b21069a15ec5af875f0ee62d841ae83c30c6a120c1b7861d1699120e26a8827112e1474241461d8a9215ec5af875f16c21dcc1ae86350786182c2278b37069a1c9c402883f23aa5d0cbc5865f037a1cfc4eb45878af64dbc5af457ba58e15ec15489d7053a145c15a8a6a8a2f1cb443381c9048a0ebc28b81fa8af7113c59b8587057203a45b0857b089e2cdc42684a10e66194c179877d110249a4a9495b71659161e3b592c6889f23e49cf84f516c2377c227457b8ed20d722b9d4b70226429a2b2c4b501e656c21ebc65124610de6266856e834b06840d2865c83e7563c0a841bb834e1a920a8c4cd0003320c93a86cd0e561d243a2936f0c3a00041eb843b08d606ec083900b02a106ee36687490c3a17bc2f3872b203e0de20b7d2631bd250920a8c6cd0f1a4dbc3a485e70bda0ed4236846b0c3a15943a282cb059202cc02981512a02498a0a8d50d1d92172401dd50103750006366856f0af61d2430e936f020e000406093fe8003034c4f38c830d9a15bc2bd81070e8a1d242f3936f2a1a07cc2f683b501660b2c8db82c907fe18743c692751e5a172401d80990ae600540b7814f02a23b3c000457ba6de54340f986cd0e92187480f951b1a7900ee4f38c830d9a15bc3f587490c3a54341ff936f03e61d142f785e70f1a49d4268803b01a611343689505044651441d08173020e0b242bd814e86670ccc634457baa1a172451881510002161c5e586350af5161e7df848f0a120f0c1138cfa8af72f2c3a68897257215ec45c40019fe6456c8808f3122d63b64053800082a3543457c8a490b2e0f0c2c38dcd02a2127c7518ba68fd74dbca8681f30d9a1d2430e85ed0e8a0b2c9938107203e581a1bcc3791a791f6e1ff8e8c82133f7c084906c8faf132c20447d58d9e006c17a8f8a8f7b1a643f947b9805e3be23dbc02f1e0a1edc79980f3023e3c623dbc02f0266361a2b2c04700960fdc0474197832e09f42b2478b865e03843c540ad81a63f24056811f204102b605680f320c11ec606f97308f4f07e43e387e911190dae1a29252815b04cc069917d1f92045488783a122061edc05687a70f7a443490787b902723afc3d8836b2db91ef6069813301f62d223dcc0d3026603e45a447b7864643f2056c0ad0742440a3d3c0d701a63f220d7c1af08c917d617b838c835f17d40d784cb27cd06be93e80c3039a21140d794788a0b3b9c75685051dc11e9631b85951a765baa3d1c897112a20fc417865b0faa1bea3d0c4cb22f2073a3cbd77d29fa1c723c4ccdd08ae0d723c3c2871f9d1e0623a92d88937193424d8c07272d1dbe91084ef0edb0c7c3ab475b87ca13bc2a14757898215023a9c5950b2230423a1c743139a0aac15389f68e872ff451682a51671079e15587a0833b185c0ce95ff03cd1d06017935485d30ba4563471ba4420c7a384c49d05d11b1617e84cb0add17fe0ab8d7c8aa346dc29f82bf170a563c366974516fa496c5bf84d908ae50dc5c1453f898630e4b6184048a7b130429f4405880a320c202853d2e6e30ca29ecc39080a46dc6169745185e2de461a84dd238e225441794f516290a36250828c880b30dc58a86c1185a250c5bc8405098630e44478c350562)))) (q (q (ReplayFast.packedGroup 6 0x2634250803322c200bc80183bd132e21dc4458785029635244b484d31d99052e4c6804b1356052c4b4847d0f55052e024804b0192174c2e786651a4d03260198031000643344cf409d91fa003c023804b04da08544d686c1013a01944bd898d0192003c1de84cb1b422564172866126e5032610a89ad0d8202744c6858f0b7626ac265895926e6221c41785c712410296052800e813b2634032897b042a26b4250800f077a00cc018802d0092265c3078877111220fc04e89590d96269ca25899f103e19240a58588813b26b44c6897b0942265c43b888124d2221c4178889100a152444f802d0f6e0ef40198031005e0124025834d2bda33349c782e7013a25a46a492631356267c2e786d50b261bf489080c921d603640cb421580ca25ec4c68215099a004c0248747232223240b488fd132e057485f4215893e4c344ac406580ca0854bd489ac842b003c03283dd12b2263425284b5011f00b4017907880cb4e7c007839f06b21cbc023804b07ee269c67f8065037a52441dc90c71281019625c8609292256c447e86891281003e032800f005a00bc10a808f064e03ec7ae432780ca0854080808e842b003c016802f027e361a032c215001e019213bc033006200bc8b2922708564482032c06504ee0aec489427780ca191c024804b2782174415d8647006200b448c83271219019613b835311b6434432684f509ee13bc3aa806511a6234446a86e7119e254446e4353806a456421f42778c8e00cc018802d005e01240258277076a1bd42e8835311b21edc094912086a70124323804b076a1bd42e8827706a50ed613b83b5278223721dac2b5278224e21a9c353056a24da1a9c2b50c8e00c401688cd02620c9e2ca87c084ef00cc0168d4c842b003c10a8277064e49741a984f5002203c41c5c02d0f710d4e320925d0e5a00cc1a9886c864f00cc016802f2eb20d6401a830512f6128c6c38ef901ee41e2182c2c1057e232a13bc033005a1b2cbac8901006a0aec4674215801e5ea401687b7006600c40179759006a238c10a81291f75064626097b281cf21dc4b640a38a12160a032c033005a0192048c84d12924d1c4b5400f801e4344019802d005e09dc073830501221d443b2884d014625cc27b83b512ca0d3c4aa83c3032204cc2b940a3806600b45fb4091a1a2003c04880e701461ccc3be8327011e00b401784b9091a3fac29140a3801e024439980e70efa434413b83050146132c04740a38146134431a8d490716224cbdc874d12ba130c16a895a87171ccc35892510f065c143df868b11ea23ac9c088f0864f352427c4323854e0152182c35d0eca269c047846f06070ae449b42778122003c86880e70e661bd43be87510d721344019802d09ea13dc1da834f0d6209dcb82888b0f0a0c0c4a4896b268e2572181c6470606253c788853e86070f0c25f973312c109de4a98971268e258a130c9871306241c13d88d481cf003c3b4808f012606ec07d804700660392049c031005a5b5a048c00f21a2024c04880e704c209dc0168e79019626b213bc76901cf262c37a8047006200bc024804b13461df432387511cb22674073859521be3fcc140891e84c324ec3b48d37135908fe019802f0d523ce2107c34d26fd03966b482a08127024404989a90eca0392073c033005a0f0c032895681cb003c4d189ad131600cc0168d4912ce23ecbdd889711264c3c92880e512ae132c6ae834f1b5e0b949f38995234a2312072cd4912ce262c9c78975014712d40474093801e43442688033005a1dcc4d4898b0ec216c44d6899d256e224c9288d4912ce1b2c4ab938f12ea0d64bac400f801e024c3ba877b1345024e3bc800f101e43442758049103215d418187790096194c2e8800f09a24adc44b883f257214a4290851b09f65c4cb3c8595012659142ea860b0c0e028c4b3950d12bd028e191802f01ca028c1e788090fde129c8009092812700cc018802d045a151404980e5041e1dd447140e5805a00bc781842b1ec9024e3ba8966801f434440c83030ef2134495b8895105e225c41f92b90db615d429485210a3613ec0198031004600b401780490096003c32986090ba213a427580e50d725c4cb3c96750b2a591470786fb045a398c2a28093064a234444e90750f95024e35c882f0db6165437d96750c721c94213842504ee09a421580931f3d039630492b7112e20fc987863912e601c44aa944f1daa23044c9861100a9003e86888190606134495b800f09a213a4275896312b61b2c91c8942801f434440c83030c72003c2b484e90ef625c2007d0d109d2434440c830309a2003c1a592b711261e0c019802d2eb2254ca2788bd222223da007d0d110320c0c3bc84d1256e224c92888950db61c942a5852909f60c9c4aa86b9128a226c011802d005e0feca7580e3047e039c0728c3d060a0f34405941f001e09844754327806600b4365944f064e22f41c588da86071de4868830309de20b2181c76b21a20c0c184c4eb12d10c0e86888190ef626ac35c89a70b2a1b543048633113e01242ba804b0ba214a429084fb004600b401788fd10720a141639627061252f47fd85a507a60654181845b25fd20e641c8287124120e6016802f1f0120663bd87791031207e0198031133e1924a084819a1a21344019802d103e191c40c89ab09d213ac941897b12d2) (q (ReplayFast.packedGroup 6 0x10c44b48741085a114cae89369132e470c20884d721c90296011800f0b560174007881f131a0f74052409b8046026c3bb800f00ba026c40f898d008e012c1fb80a5814a46dc4d640a580ba269c2ba800f077a18240529329132e1afca25859110be21743fb87830aba4ccc43b97ab05ca12744bd86b529224c0a052c0130092012c2e6809f853a33aa04ec033006219d4b8d409b80ba26ac268898d0046003c1de8013005a00bc02480910cf61dcc4d686b90d9625649b984a511122204445880524d21e1428a85110266115c4b484f112f64c4c1a68ccd1282121c03981f71eae042c0b48dd11191024602e8023001e011c0258ebb07ed0176011803300620044016802f0092012c323805d0ebe1dac3b487650d4a17445fb84f701e211f4769870d059609b4110809112322374157893881231ae4130845712c2258c481827b11a10176011805d0ed20d4c323800f077a011c0198031005a00bc024804b07ee1a945fb864d09a2119412c875f0eca0a4c16681330122268c48988f7117a0aac13c4091802645c404d809d0122260c48388d50f4a213204ec99d123e238c3d289a881231284048409b92de241446987a512e5024628a88330f065c143df86b90b0d01763b5802380ba5b0c011406592e60fec4b2403f819e1e1a011c02300ba003c016802f0f6e00fc032851f1ffa04448474065804600fc016802f1ef900fe01687b700ba003c01785270a6e3ff409591828047017400783e500ba1304229802f027e00fc06d8022807f150401687b7006600bc04f907d0611008e02e88fd09f604fc03289ab0122114c44f8033004600bc024803f20fa4bfc1448293223900fe4d3805d09f604fc03289ab0122114c44f80230092012c40e878f0aea165401f85d12131024601687b7006600bc192923b1fd9019602e84c108a6003c27d80a5027e150426888fd0d8200b43db8033002200bc37a8d49012225a4490897b013a41f403284a301be027c09c809b0f5a1ebc97892f52b92119c2e08f4b0112572a052d1bd1359026e1fd872712b24b844129661103d0246254805c80cb097447e405d80ca024432380a5001e0f74019802d17ee488402e849d077a012402597a924b211f42e780e70136260c7e882768137012c32380490b9e039c23e80330062026c4b7897308ae489a04dc04b0c8e01242e780e7005a1edc0198031005e134c0a5809b224209b422b89550192264a073c647005a1edc0198031005e259c4ae896112be256c29f912109ae032608e8b708137011c024804b01360324288883324a21e0c0cb938f01ce25d20cbc95710ee2532064c98b12d625247e1897e8137259c4ae895b0c4614fa048c00f014a488402e809119a6104486d4091814a0174019802d17ee003c1ee861b2f52191c910849d0e5a1edc1de8215032e57042c780ad03f613442f4814b037a02444b3895d12b614fc4b286230c2a4a9416a86b908ba4ea422f887311121bf44028ea9034231fc66640918dc2026c048898a8137026c4ba8973128a185422b86ac813700b43db802f0136255422b80c91ff9026e01687b7006200bc9c7882724d2201441885150a2204cc06f826d08aa3ae466683751e3e078c04d41fb801e01740528033005a2fdc1ee861b2f52065c32382152b8202b4910864d0e5a57ec17381fb0aee319445488b3115e22ac21888c085cf003cae0801300920414b658168832f08541ee8033005a2fdc910819709a2497210ac6e726b9065e24e8647005a1edc1de8033006200bc0a59121244e09b40cb821484db262c4b384571351085629f80cf1201065e0cb895d12b604449529276832f033c48293471231052e4b7894f133a25849a3899a814b029402ec6470e5a003c023804900960174326922102960fdcbdb899d1346259c18f85b9032e26520a5c033005a2fdc910805d001e0ef41ee96db005a1edc01789571316259c4ba86b1271e134c801926902224b0202ed22100ba257432389830e5a003c019802d0092012c3268bf712d6052c97e86cb130e16e418f897f032f17342c88276829700cc326895d0c8e260c018809d219a334c383875480bb488402e814b032e191c4b08033005a01240258bf70d96256c2e8880d0942462a0cbc05d032d052e02e814b032f14fc252808e82971b24373805d0c8e1cb4024804b0d96258c32685b9063e4eb202ec00f006600b402e8bf7005e400c0199161085e0ef4215851110661e0c43b9251084602746698fd50c8e00b43db804700620124025814b019225bc4b685bb21990326288883324a203220a5c97101930474a94405d8e66108c00784a100ba334c7ea81c709ea1ac4365897080bb1284019802f01923fb47fe850b19c6115c02e8fa08193128439980c9085e10ac8c186470e5a00cc01880490096193427a86b112de1b2c91385b90b990326019802f22ba13f4285845722c641f402ec4f512e61b9c364805d1bf50276019802f02c501964c6806512f608544d684a1006202748738e75001e0ef40a5819712d235241ff80c913560b9c1368453047e248447e844322510b9e6a480330022004c016802f0092012c2688eeb0ba2570432195fb26c25742136c4a10066188c4ac82fd21dd065e007806512f608544d6809d02962634250803322c200bc8018e75077a134c21591890c4625641cf85b88297) (ReplayFast.packedGroup 6 0x2a2c26a868707f2109c5478409112a48e441797ad150d109e52d83fd080a2a2c26a84232f56221c440882f232e4adcb39858f0b8e29c2204c5ad2631101620288930f060ff49d48a8714b64444b7a89b2880b5bc409884dd256d0ff654a929521b90fd627a941485f3192417c43ef81e2041a1e9c49d02150f3e3b494e8879b3d6c13d924887770ef4a3343b58d8218fa1d6c51b0a5e14cc296853c872f08b4bab41418ef211dc3748e49028230321c5c2f50035057e25086b902bd003e007844e86df003c1b7437b801e1e02040c00f01010d7e0078dde86b7003c3eb4353801e1f520d7c00f035d0c9e00787a0864b003c9494309801e19f2182c00f0cf10c0e0078df68073003c01c42e7801e0dea13dc00f26e901ae007806a84f3003c7924277801e2eaa136c00f191109860078c028487003c2de423f801e1022112c00f20fd0856007881680bf003c02f41cf801e073a107c00f182d07ee0078c9083eb003c3e441a5801e14e209ec00f0279065e00793b28307003c705417d801e090a0a0c00f028105d60078d8a82a3003c40d414b801e5232012c00f0049051e00788748273003c1f7412b801e0fd2092c00f2c2502e600780b88217003c8c740e7801e46ca06dc00f07f90336007847a8193003c950409f801e200204dc00f26c902460079394811f003c8bc4065801e4d2202ec00f2689014e00792d88093003c9574047801e0d6a01ac00f24c9006e007801a8067003c0294031801e4742017c50b0a123ca2016d04b1e45008e27d9529090e0d3420240138d72182439a8887105e222441f92b90a9618cc2ca8d7b0b161b54b2296750026069432d80e10696540c4278793040e051c0be40138c6616540fa94d30cb500461af9582801f003c0088033005a00c401a91ce80230c14011400f801e004c09f8011005a00bc02380f1024a14947ae4031801e00c401681d3073e08aa023c4a90027012402e80230256004c02391b7120a247c9e186c111d10176064890280930afc011401380920d6425a95b3011e008c00780470136019409c83dd013e225c41f83592b6603bc1de801301220c0c304805d0262512c497409f89b21d2cbdd83ac8123235c675408f808e008c8db800f20221ddc04782b90121024e303944a80cb0d64ad980230192024a023c0c90046003c0238065273e12d420083970932024e07782b91251019601180c9008e259436980e712ce1ae44ae874b001e0ef44ad84d509424f8c8d0851501c604cc27c80da808f039c011804713162134024896b09be146435888f501ce262c01180130d96261c01e809f12fd0126011874b01924e7c25a89d101de0ae44964047808e019425a804880cb011c07389a900461b74064806512e61a1c025c6c100a9012606480230e964e7c4e880ef057224e2023c0230192003c669874b008e00cc01880490096115c049939f096a0e7c4e880ef019a042c1fb936f27361df42e98589244e22e2085c0230e9603249cf84b513a2003cb7e83dd00ba0242066c02d005e3d840948ff68127115c01184d90dba003c1de80cd0a22027441985dd0c7a18d4928885511a6024c4b840cd801e1274066936f2db64042066c0cd08ae008c26c80c9001e334c3a580470092012c35886cb0efa25c47348183286e0e7c2dc896c819b008c064800f0942127c06586b107ba115c01184d90192003c669874b0efa268c7348183286e0e7c2dc899481974dbc2a840c98192042c0738033005e0334011958b0d5215b49d080ca819300bc066800f005a04fc0648f7c821703343fd80cd273e042c095c023057e241a085c733006600bc066844908a6008c3a5800f077a011c018802d0096137408583f7069e498c1dd91cf0c62052c36d809d025657746a4877d1fad052e01182c111b1042e01184dd0e6600cc01780cd0892114c00783bd0062498c36586b10a2246e4011800f077a065a066c0230e96003c1de803109a20334099813f01ce042c0a8814b08a613c440386cb0d6205d428a8831232e065e95b896f0c46253a0a5c4f10062008c3a580cd027e00cc0178d39047e052c0a8810b01ce04cc268800f077a1b2c35881750a2a20c48cb8d5082eb25ac4a490bd13050546066813f0273039c09c414ba6f2201a09cc023057e247a095c98712e212844d1410b819a04fc07380230e96042c09c838a821703cc06640e7801e011c025810a819b03349b7812b09d6039c011874b027335243be412b805a00bc6c340e7801e0f74066c4eb0256038c2688023001e00c4008802d202213c493180e701e21ac473c8d49019a262c4ba89a912ae410c10740cd819a25cc41b899a819b1b4c35c91a1019904ae016802f1da5039e3b980e682171b3492d84cf07ed039e007930d0d9a496c80840db805a00bc09240c98a6a14943a040a582a2274204ed1cb0e99026e324803300625042048c6b101de24ec49184a51259017615c8023801e00b4017802301221494297853b0136017408c409b81220f6c007405d80ba008c0488959013625ec251882c813712a4048c05d001e263404d8091013a40444ac8eab093e0d644bd409d812201744c6809d02ea25ea04ec09b27150246052800f013a0f74048409d8066026c01695fb2456017405289ab131a008c00780312022256433d86670cea02747558225133e0d64473897b0c76))) (q (ReplayFast.packedGroup 6 0x37e096812f1ded036604481f91c2e5a5c19e808e818f02241934043882e1122020c0d31fc6010408f902e808303cc06983ca8043189436782fd29ee4ca41a784cb07264a8c05e83450065007600e802107fa00740698d610242047406c40218222367200ec01d1c42008420b8e14803b387421e8d9d0086037c00e832f008214240638460803b00742174043887a36740698d61008634fc08e83fc8087034c6b084291c52034c6b0842b07563862010c0210a9a15240218e2f065a0baa021c0210a9a1524175854f0a92010c19483211c3a38640738ded0222367421880c10f7656ac3d98dbd02c20784217411181a63584088811501b3036469f40218042367421ec0d302263582218c0d31ac2152c194832d064238747178e1901820dac13d95ab1baa381466b8dbc80431fb401080c781a63584013854f0a9a03fc0798d1d1b020164063859a81bf040471240d9874238a2020c0d91b3a035c6b080df1c4201042a6854b0a920354a2f8423082e3864ae18e1481b310c470280d901a63582218c2c91c6510be07f8d1c87fb03cc6c043edaafa4a7a1bcc379057e0aec566437994f20b045d943699112225c1b49290863318cca5e41458982019209cc4c5027e1de41698249049604e403240cb89c25f22017c02f1eb21434795404581960c648db83551472108cba2936f2e6e563c96180450c6a0de442689a10e9a225c44c8805257220fc3c283fd07da16440a28cb687db181c4268a39295e178c5c28c5f045a0af49258aa502e617ea0a2c84d0b32165c7b981450b22127c1b885150a2226641f643fd857e2ee21f6c135026e50aa1bcd1b706aa563c0228635063228e4ba2936f2e6e4b0c1bc83ed0e9a225c44a883f105e0ff42178ba915f2171c59e442fa36e0d54ac78a390c6a1d3444c87851126494444a882f112e20fc402936f2e6e4b0c21794af16fe171c58d442fa6de165c7b9860b069a127c28a978b090e04cc03980e30d350ff661d8ca1195a1654a5743ed89c60ff21bcc35506f213442718305085d0de6022835507da1b3468882e506f110be19d8354808b5cdc0228354885b138c26e8ca487fb137465043ed87da10f4220846b2e6e4dbcac78415232a179c2f68fd287db1cac36683ff073209941f6912d03e6011c20b80eb041d0fb618a872b0d9a0ffc1cc826510a6006a18cd74501961cac36683ff0de20e64132936f25a613342f691c101a603ac3ed801b0632105c17140cb899a4704961958f18e21b343c691b706aa5d149b7973701c6032c15f8e83010e18d43a6889711264c3c92883ed069a0f140c48b8c87db278c5ce8ba319922bca1e2c49f0045012e025875f07da0f144478c2487db1bd41e283ed0ebe012a1e2c3c507fa10b4adb8be6885b012c3b484a507fa10b41e195b7111e2fb49d484bf1102222c09892690f0a4834268851509ea2f941a6810d090d10b667683fd885a223c2119577084e0ff2216c04b0ed20f14217842d09a2136c9068c0517e62dac0988709248110b61e2842f2aee2fcc5fc808188ae4ea42528080878b1dac025c88f19065bcc2168c2517f60f14a5588291116012cbee442d87da10b41e2842f8d725e4a216c3c50dae2ff435c8d0717e6115c25293a909b6221c445882f0f0a4fc21e2c59d078a320c5f743c5885a0f142ce8bec878b1ae42ce91ad26f62f9c36884d1094a4ea44438881111620bc9348785078a12942688361085e008c27a8be4878b249c49282050a26145422f845d07860f143f38beb049a02b2217c0e301aa3e9a216d2112aee2f9425184c101aa400c09f81132129109e36086b900a91016251826687fb2fb4bc98bfa87db341cabb8bfd184a3024adb8bef08ae4e3c412881517422dd2040d73d111500060008a8b216a55dc54c4001a16a2a640008a8907fa020454684570dae11fc6418a9702be14742c783ed26522a3a1f6c4a109a61d14bd5417988ea00ca040c3fd14b61af40008a8902f21dac3bd877515322a5c2548a8b09be4d0c0408a8682f305e42748a8b09de2a640008a8907fa01fc54391bd2f622a5a15bc13f07da187c32093a306f61a0a0bcc001151205e425484e1151505e652d91bd152e05e42548a8a82f31c8c1fe86bd00022a241fd8179150e128c96b8519104a2a642ef8a7126fa04c20bcc3fd00022a240bc94ed1532146424e813f2e3105e60008a8907f61c8c1fe8a9301022a642ef8a71229e04c2040ca930c120ff435e800115121b5c28c91c7007a18d424e8895151e54244178081055626ca000c00115320adc6418a9680030adc54b80012db60adc2668a968003000415b958f152d00065498001151a0ff40bc889709ba471a0bcc2b7152e0ff42ca8a8d107e52bc9b78a8680032a341fe8a93056e2a5c3958423026259cc37896f10c920c6c931858f1516114444b883f295e0ffc3668a87073218a4264834f02f2405424080012d310e4627b87ea856f0e445468405152618241fe86b907fe109c54584a10e6a22244438881257220bc8cb8451153213dc15b94d51d850ade37784f729aa0ada213c4272da62a1a213c391151a0ff42028a93094a0f0c25f908287230ff42138405152612a454584e300e22a1c9c68391151d109ebb38a98881313049304405880a2a342758405151a04fc3bd9296880b1014b868a98880b0ff435c86d3080a) (q (ReplayFast.packedGroup 6 0x19541b29742814b309cbc48a5503821f7c052805503c2038c89144bfa36e0bec34942d581f2373215bc2b90001011616a804505720ada022c2d5236e46f43ba884d0ee60d743af9443008a5e24969974526de181402a84c50c6a0f0c1a6849f0906201441f83732eae12fc26481dd23aa3042264c2a5003a5d0a262c2b917bd12fe4ff82b313d90b568db91bd0eea21343af8cc526de31b424f834d008a309cbc48a55038201540f0825f08550ade8db804517f501862f997168027004c15b8bba8027004c5db84bf177a018416a44bf82722e3c009970d176d0b5616a8ba882730adc5dd8139097e0b545de44bf856e2eec09c8013176e49643b48bb90dae115c25f83290b1e3a1c0af8873173a1e0c9d4970b16fd12fe0098bb70ed20adc5dd84bf16da1c04261c2a9008112fe0098bb70ed21904b0a870100820aac57b42b780265cdc5db41399752004c5db81390ee22eea09cc013176e01845de813924b22ee209cc6b900262edc0308bbd02722dfcbc984a9173904e60098bb70ece0ada009c139177a004c25cd5b7063d004e0098139177a12fc268876517721d7c5dd86b9190a12e45d495b709ea2e3c5ce86d708ae12843a28734802704e45de84bf0ebe2eec3918765177212e45d489091216130c26b84db173a2e3c8da96f10c9a12740098bb4898704e45de95b702722ef425f8765177212e45d48653171e115c9068bb50b9216548c044bf82722ef438d84be890318b424044bf89722ea409c8bbd0ca649b45da84bf177217242ca918508ae48845c744bf82724a545de44b982722ef4259c76b094f04fc3b741398272129a24cc471091904e617d81391775018624c80611771126624c8b9d09c61dc45dd80bb0d722dfcbd79239171e4adc9c38bb489331264b7e8bba827312645ce84e300e22dfc57b81390e0206bc253c2b916d904e631a860905aa2ea415582c12a1229ec09c8bb889330b542548ba885ab0ae45b682d506be2e7216ac2b916da1354250849916fe0b5491c874d0c7a29ec57b93df280112661a784a105722db41608a7b0a0e4a24325808688cb15bc02f444188821364a2441d58c02075c0ea820e8297052c342445b8d460b64373805e876f528432b4197a80a38043b184ed032d029625980a52b510cde9de816c84470884a548222865f537410c42c5859201020d9c1c903fe17ac3d3419581fe015e0d984150ff207e4a67920903660cdc22d81cd1df60cbc25382c50eb2041c069846d082e31c402b83b30582003202bd0e522163b8c8a28057032a3da4b5c8464858b073477d81b32d96126480587e90f8e07e439882c5233e53bc1db4499839a07e4a678499059d129e0d98477066d06ce0e694cf03f2126419b81f9277a15840b681b32cfd1266a8791a28927533c0fc950f0ac112363bc8756891703ec02f446788ce2cea23dcb39174a0a1c6614467974e0a1c66244659ffe3b8c8a9909122de035c6e04337839a0a8419b846181e60b3222dc7c708b51176364839908161c7222dd6b30ac1113e7c88e931f263e7c8fe8f88876760248f597db18dd05fe5748ac515522adc9a38aea82eb014c1a3825502ea095c65e817f0886113c029834704aa05d412b8cbd049a1da433883b3092613e2227c053068e09540ba8257197a1dec0bf444388d6014a016c02d1f66143479d4441958a134c55b443f9fba04a47a7443d8efa0102218cc7d03b30afc5c5402f805e0762217c6d708ae0902215c8230fc6504a146c1c10552135c07491d9051a0a64414868d11161cf2214d1d9110249a414644258dce1b1a1fec33d0f790fc61538040879f190c1f843cb85622df20a2d25902890f163508c1884c71ca413141c58e5207121c9c36107890df61a7837c839f02240e742eb8d9e0baa08ac051022909be35e826e85f31aec90a401980320be21a8c7670eb50cbe398862a82ef187c0bb432d86a25292194c641079d0b46304848a859f0b3c05f82d0859707e42eb42c58a0622320e7c4cb039d051612b8255028a086e23c8032828b1ddc12b814502961c7a0a2c25504ae1ddc05f82c5028a095c018821b017e11e402f80d501f612d427c8192858b095c1f1803084371ddc12b821b0062171441e421b8eee4d2a0a8c213058902fe0a8821b0596010405f8329065a084e399821305560a9c4ee432984360b2c194832d81e650b2194c1510596010405f91bd058b27bc5ba82a515f9054610d82cb008202fc09f82c5048a094cbc4808706520544193432984360b2c2b086a9277d0c3e187844c82a3054415382b514b105461168b6b15da000431b832916e61b240a843298d8249b409886090e461b542ca9645286652f442f84a104d210945b484f316cd0c9e5ba82b515050bee7f3804484370b2c8de821b05f60c86079919e85f7086c17d82cb008202fc19080bf027e2bd457f84dd147a093494492bd010e038c57984a110c90c8615589f1058209fc4d842fb843602fc5e882c1150609fe079928884370b2c02080bf04fe086c12281a68427084c57642eb85f6090cb67421b857226444ee82ab15d9078602a8c27054a295205fc0d301e602fc16282cb1ca23be410d957b28e505865378aeb055627120a8c6e71bf6054438c412785620aec000412185820aec5e741158d9e0becade87a8822304447ef811f20550446093812d1eed) (ReplayFast.packedGroup 6 0x11459c4541808a319a29dc045154d14e60228c428a6f01145c34535808a2c8a299c04517c114be0228c608a5b01145074527808a270a28cc045143d141e0228a008a07011452744fd808a18ba272c0451961137e0228ad4895f011460944a79f4a3e8c2878f8887cb0b2438987790eca034c26f84b500bd07a60228c29140607a458943d381a6064a18dc04509f90c0e23a808e84274ddc18140bb808a27bc0a389e501761dec4f586090ed627c4257877913da18d4a8484e50e020c6c24e81510216278c25189df277a33aa05dc14713ca02ec25489e28177011410989eb0636051c4f289ef094602ec4ef4213808a0c6c0a389e513de084c25383d313c6128c4ef8191827e0f6c0c843d3808a0f944f089f113de12bcbdc88930f0618241e989dd2926271a1e9c3d30635084e10989f1094f051c25389e4842701141f289e113da1b5c4f786b90c120c6c24e814713ca18d425797b927ae13943808213021604fc4f187a30946163c99489de89cb01144f789ed095e00f44e344af87ca13944f043e5808a27bc18d814713ca12bc4f184a313be11a424e976486370c6c28185270a0e27c218dc045028e279418d83db13be0f944f5852713e227bc257831d13c5141e28c89e08a07224c3c185068637149c4f885030a4e27c41f289eb028e279429689e1095e278c18d89e90db6141c440919709c64a42283c04513de0f9428389ea8a5b01144f783e513d614b444987830a0d14b629389f10a330f945df89ea8637498c18d84eb0d390f9629689e307ca051c09f89e487cb01140a389e507ca1dec29389f113de13042a184eb13c214640c889ec8a5b051c25489e48a4f051c4f2813f0a4e27ac26083508a4f051c25989e48a3b1dac3b741478a3a56dc0a3451d8a4e14744f14527808a27bc25089f10a5a220443b870109aa149c4f0802113be01c491c89eb256e16b44f4452d808a27bc15c89dd09aa128493492470582038c94489b08a4f01144f889ef0a3a278c2508cdb0d82271a28ec9f1096a0d64ad880ef057227720a3c04513de27840a389eb2aee278c267929513d9141e3df89c6899f128426d86b90dae115c3a29704828f051cabb89e2828f27842698147099e277a0a3c04513de4d1c9a189ed0d7e051c38044cf93c2133c02289ef02be163cbe94503858226c227ec0ed09ae1d0a279c0eb277105760ae86c30fa113be8d38be2886b508400940278056009c21a44edab460e621dcc64d077113a626d84d718f1137e2789684899f49644f6448d827e12321b1c1bf0f860d8c0f540a38ae6028c379416f82de3c847c743198daa0c62022d58f0089133669e83171ef513261a08eb6898b3b5c76291188633165418c44bf85ca0ef4a4f94a30ba912ee27284e30861126e35d86bd1695002e005858489130aac02a446b85560102215c407003506563ab80bf03290e9e0448107039f02fc0e741798d9e006c01a82f5084253dc0bc43558036026c864415386aa054c84b4355825a046c7d042fb812257f214cc7390e761a2c34685d909120a6216ac5c90dda4cfa151c59f076d08de0258000819749a41fd80cb0bc21e420f9c637046d0046304801083c3193c9184185868e0d1429e416f822e3bd2052c185003501169b782fb008a029409cc2bf05722d9203cc0790025011605282b902721b3417d80a5008a2bb45b586bd2f125d144ee925b16da021c2cf815d0c6a0f0c7594139857e0292058c6d310be216c41791970df613f48e340a58162320c1aa80452f125d14ac7849b014a334451d8079168d02960228355014a320c05897892e8a126c266816f16a21c0412f82a5038207cc0f08c8d13ce115c07182990fba20bc77e813883e72d4412f91b5085632ca0b7c0a50162011464197892e8a133436691b703e60a8c2cf86bb0786194c8da8a2f069a127cbd182e50ade114c235816f14963ea4a5d82f88547320cbc481f3016201142cf80a507865d14ac791bd0ca646dc51086d708ae25444d28d59145e21ec172939113ce34843c284d119a62c74b9980f91d420e9a0f9c0b1008a167c05283c306aa320cbc497452b1e126c39484cd0d9a46dc0e080790976527cb9c82e502ae07cc1518b3112a2269459d88791a4220fc66982d519f90a8e3058653236a15bc59d846b069a05bc7db82a283e7320c02280a501620f0c1aa97892e8a126c39481c100f24b4c2f6860b2b662cec1a6895105462cc431981f30fd62d5a25dc59f0d9a1cac3fb930f10be21e47d489a516ae2cc41ff91b50de20e643f5911b03e501e62cf825f054a01e224dca0316263054664930f10f253d45bb40b1ae6e1b3464180a506aa308c5ae978901625d145288cdf19e2126c66089e701c61f3224dcb5d14a20a940e0825f08570d3424f842a83c332cc4a88c8c814b320c9b780a52e8a316a052c355014a320c9b78be2814b4dbc64180a52e6e31a2052d789014a320c5088c45008a03a40f68b24814b12ec052875f09350296b7e80a52f120114900813f0eea28446348d5b1649029625d80a526de07820f6c25f1992070415296d883c346d429f40a5adfa5e24022936f142231a46288b25199252744d24045a36e46f43af84bf008a4dbc6364045a37a1d7c8db84bf008a585c67a978914aa0d54613877306ba1dd405280550f864c3c2a481c1054a4694a10935b03da))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc19c80bb057626da19cc76905be1bbc19c437785762aca19cc339057611ac578433988d6297a16fc6ef0d52192c9d082bb0c5d0b5e36086bf16110a8e26a84a10cd909a60cb813917c5065e0cb96c317ad065e299819717be56dc29f957717aa09a42678bdc84d3065c5ef95b70a7e14ccabb8bd502be163c25086b906522d944f9943b275e506a0cbc19724b22f720cbc765032e2f5c5f48bd50a66128458086c10f7e488429f8b65148a18720cbc53317d22f5413483fb0a7e0a8c7ea81970eca10920cbcfd505ae2f5c260819685af0a8c2d781310b1e2c0434782d711121efc25096c917a90b5e31992b90af20c0427b8c7285473f5437383f9054613dc87442a39faa1b2437383f90a7e0fec5ea82a30e3a0f9438b42a38dce1cb43649287096a4f62134cb6504d22f8c447812684d311dc36486530ef209a429f83ff26961bac16f922f2b5909a636e84a917aa5b9c44a8b6508ee1de439184c1027e2c042a387570d821c849be839b17b24c2409841f78112031c1f585f480df309c611806f16ed07560fb81d517fd07de13f8ac505762e9a0eac551027e04ec59d82a7087a090c6599333056a20ac5629619145d05b62a8804102da0a8c517416d83ee07542a88269251206bc3fa8b3b188a1b0419c82d701a63d74aaf95e302d90ce62a88615093a1cd4444883f158a08b41298cc10c6e5d5c2608caa84d301041bb855083ef01042a880fd098209a46608339145e07dc1bbcbff054e2cea19cc55105470aac59d426981fa1544304804103aa25dc4bc849d195609a44448887111620fc417878509962cec62282a705560f0c5ff8a2f281a2b145d3863703e65d5c32d822d0346015ca6784d109f232cc28a8511084653d42d081352855075624e813f017e32ac02081d5198209a4445878505450b2e2a88b3b054e0aac5ff81af145d0a8e08181330aa212742658b3b188a0a9c15583c317fe28bc28a84d100ad09a62a887bf1675075605f8551015a010409d813f020604cc24e81d5198a09a41de82a3059632cc30d824326350b2e655855110ee587c445858f0b261e1465d8515284a31c2151c15703be21645174269815a01042a88f5b0d0a5b2c2c78243145e38b465941d5808202fc09d810301ee060c0a5924903aa5b2c2d18a2f00620aa41e28bfe83ab060c09d80db2ba60cf42e541c789ae337a01dc13b007505c6a5983c8807704fc01d40dd83aa0a8201dc10101e605c401d8765038e102c1f6403b82e200ec1678479006100ee0b880ff01e6040405f841705921ddc381870f04d20e9c1c6833f0bfa3b2c019845d0bde0374150803a84d305c438787770592035407f80f3020202fc20b8f5f08160fb424a8c711da209a41d98275089e0ae44318bd717aa12842994275989630fc250854084d344948c3916f228a40dc771910b0cb216fa0b8c0ff01e6040405f841708fa2c74ad3935f1a661064205826913a256a46388ed1054619e4b67827506ee0a840b88eb5059627cc29682a713910a8e9af82a32082312c61f90330a8109a619c95a708a60c7c9a9826905a3087c167426985921da4134853f16564bec26242698ed20b2405f939704d253fc2b88115238653ec00a8d3d20720262134c35d09360b4434686870c22175c2a0854f18ae1314134879c85a3148c1688c5d2f2632d2291cc4b2f263292168c2d106ba148c62a8c3f178a057a291c35d0dae4ea425288810d5a49a45e2938f195d140e5148a350942140a1e2c0bf03060f14301428d89420a3222dcf3f21810a8e0a5900684e71aa4381845a83d31decc0f406f9626164436081e9093a5c14037888683d3164436082a317c601bc443852280df0a1c12e81e90b221b043e7882f04e6171ca7a81570b1e01bc60a45238a461642151c28704ba07a42c886090db21b0404489d9053a0b941514523a6e65f7460584a917fd0a8e1518c14868f0d1c019447b80962f72227c5231de619640918f17023e4152091c12902463e12087c5a5089e04a44354109821e04248154045808a11ea21ec045087905fe022817e82c301140b04707808a2e7a193c045064d054602281508dfb011439f46e9808a1e2236ac0450e851b360228e94871f01141c741fd808a07f2365c04513211b1e0228f988b6f01142db40ed808a03b2006c04500190ece02283b285db011417644ab808a12aa35dc04519d11ac602287fc8d4b011458b46a3808a39b2339c0450ce51a7602297068d37011462c468d808a33ba344c04526b11a1e02293508cfb0114884467b808a43ca33cc0450ef919c60228cf68ccf011448e4665808a246a330c0451785195e0228ba48c9701145cb4647808a2b0a31ec04515b918ee0228a6c8c5f011455a462b808a294a314c04518d518960228c9a8c3f01146124611808a33722f9c045195117a60228bee8bc7011458845e1808a330a2efc04517f917760228c7a8bb3011465c45d7808a2d6a2e9c045176117460228b448b9f011467245cd808a2a0a2e2c04517a117060228c088b7b01145e645bb808a2b9a2d8c0451a1516ae0228c4e8b3701145654599808a2baa2cbc045193d16460228c288b1301146814587808a325a2c2c045179115de0228ae28aeb0114637456d808a34222b4c04514ad15760228c208aa30114663454f808a32fa2a6c04516c515160228b2e8a87) (ReplayFast.packedGroup 6 0x11f4001839d1e1a0ef4a1296d5091602740ff82c905ce03041a191ef006611ac229803108fa0104001839d1e1a35ac24495e3057e0582235c04103620b9c81c85fb08d50a0615f8150800709ec00182c901820ef40dd80d306be5f5c786848b224202741408fae813b2a1453c85cd14ee137451c863909420272245ca7d057e2b7a0ffc1ff0075122607a955f1df107fe24481ff059202fc09d832b03560a442459221015a1a1424a936b03760d7c06980a91dd20a045428a5914ee29e42e686d30d7a0a8a24ac087057e2b92245c1ab1e1a5f5cadb81ba834f069c34e448982760b242ce81ff017e1a1419581b103560a4481c85fb087a11aeb9a8151057e1a72195c279052507fe0dc813b068d06fe1f289fa82f3056419585b082b305645e74165848a0724313973503fe059403e415982b20ac4613407d8982020c03e817882b306fc3bd815902160d74662846b01d612249d093bd0d42096c354848b00aa16c452a9111110e0aac00d86cd149a33d4a728c6d01a65e4c94082f8891712243bd813f06ba11ac07c8758891306fc3bd8159027e0d742d8860902163314574805b015218dc52a81af18da128c21397052f26222417c883f244a1022235d28900b6467c52a41bf837e146c0858cc50ef60d7429084d10b62109c9a18c6d03ee295402d9289274203ac024412b8256151a007c4b5001e55f222ec13f303d1096079848a828312f40a0418d9e020634785413d896a487208ac6270982450c818811505ea04f400d80eb2cb1106635284a3094a2cca205c3e32f410fc6ac0822a87db2dc438043ad8d3a0acc0a84393850a0b3a1b1c4dd1db909062639372833b1934016926a81530674116927d06c6090424e810b033a08b493e80a91466127c2f040a9909a5b0c054424184820fb42dd4241833a08b493e824106c72a9415d8b848483067402a87bf11020d7c93480a92d8621348cf80e304820cc415d8ba286630d34410424187d62a020f5d4cf241106fe27582f8833b016c4e0819d145606fc1608a54837f18acb6180bb109a12844eb842704ba1efcadb861d05f1067602d89c106be0ad44ff4159875a19e202dc05b0151048606987b481532f1c0908ae880ef01041d6810680b7016c15a839280b701dcadb805a80ef049c5b9405b80aa00b41c981bf0c6e08ccb61884d0c1a0fb439191110d820aacb0288891116067400e87c3107e007c0ac8363109e07ac71c865f00b602a403b83310f321fc42d482f90dc25adc27482bb122e2e8c98584a108b209021f6c2bb0b790e4e540839300020fae01685bb2d862134b5b95b715820f2617c84a10dca109cb82857b04ba01521c9c2b115010ce619c82a500a90ce6244861e86570fc402a42f985f22fb41588b9485f30cac3128ea705f228740d7919f257614fc0718c7909d24dcc909839285f30cac31282f9193a00b49538055222222049348b9506ba0c7c9de82bb15664a2495e93a101c603ac63c86a109d21894250835b00450cae42696c3193a0be615f8b94837b00b4953414789960e9a016d6c30059022e06a8ef8805b1b9c016884d028e1ae40458453037a1aa434c835f2742468c9de81d706b60b7c5cd979316f90b7e16f979305762ae216fc2bb153d051e01686a9028d022e01686a90116051e2e993a10576166a045c6e7005a21340de86ed0dde1aa434c86b901160d7c5cd91a3277a13849a181d716fa07ec265835b1f5a334ca8e408b805a1aa42b0808b028e21cc3c1835f14464444599414781161b9c016884d1dfa0d7c599408b8dce00b442686b9037a1bb436884e126862e8440888711dfa3a1c59f858f0dce00b442682f901164ca458c408b967a00b60168339028e022c0de86ed0dce1bbc35486990792115c5e0835f2742468c9de8ba31f1a075c16f832a87931aa49d086ef01aa1aa414f81bd09b60f247fe81130252423ca778f6687931aa49d086ef0e9e0a7c06a8ff9022604a484594ef1ec50ce6354856081171bbc04586e705a1058e25284a116f5022e377831f005a1da4043402d867206f437686e70dde1aa42b093a123464ef414f80d5031e075c077802d0e9e394410f83c900361a641ad82e12e420864509808b02c604943cd8a04879303dc1bbc2d32bfa08e2016c6a9053e468c0eb8601277a1bb49d0818f0dde03542b086e70d4e1a64a76922901f64ef400d802d043e0b2468b8a4106b65c841fb402da77a03cc166802d2166334c1ad433986721d3c0de86ed0dce1bbc35493a101aa0b3c256837708ae087c7fe828121c50dde15d85ba867353b40de86e70dde1aa49d080d509b6033c15d85770b760c7c22b8ff886570d6c5c242df8c321d4a0dec6a9274206f437796c3171a0aec55641bd85be1bb437386ef0da21aa42b08339037a02ec50e8a1914360cac9d089b68657165430496eb0f4a05ec95c8d7b10f2142474341bd8dce1bbc35481bd172a4e841bb41bd85be0ce437686ef0d521a6435c83c9191e0c7c9d091a3277a0a7c55781bd03ae038c0778637065631d21e4c2df0d720ce437786a907920fac53a8b930c6e08cc2ca829f286603bc2508b8a87d70b7c19c83c90dde1aa48d193bd053e06f40eb80e301de0fac15d8ab087d71ae43778699063e18cc6c78aab06571284195835b0a7d0f2635493a0878b221c14396ae86731aa49d086a90ac2)) (q (ReplayFast.packedGroup 6 0x71e36786c48373106425e41a78c1607ca0cbc6b90df905ee39683b882eb1d2c25d417180a63a720a7c1b9068d021e201832c80cb02fc16480ac804705d40b891ed0046094c44387cf029e069c23f8065079e05ec0e3843d16ba021c0cb846f099631a40e193fd1931065e12e86c90e62451427c83ff05b211b4375826501a609c47ee8f2d04fa1e5c86c417b82e201043bc8023079e47b412988870f9e2d7404392fb2c9105d60b891ed0046094c44387cf034e019424e84a10946337c63481e903ee2944020877906ba2d7445a80868047053c0b881a708fe0194b61929506ba1ae401184a10946312c0ba8021035e021c5a088871996140c3e788b48047008c0a78171005a56dc90c846f01aa047c7ee4023829e05c4032929506ba50bc4409269110e1f3c1d196c3034e1214adb8c8100462cac01081af010e4bec0f38c8a829f053c03293ed02f6093435f8549032e085c44081a70e4656dc5f583fb010e5364586417b874605c40d380650946012c0e18beb09ee1fac0bd421782e2069c03293330e76128c126419780ca183c30a8223032d05d60b881a700ca1ce439b84a102e905c613a96c300ca085c153829502e22d041878b1f27f20b7a187c1a709ae019410b829502e209d415380e916e22d2c313851705bf0ad4534427580ca085c15391ed16b9085e03291ed034e085c2518275184631a40d783e084eb085c16f8065034e128c250847f2d860dec13a42df80ca069c10b84a309421274602819703ee05c210bc06506ce0cc410b82df08f64fe40b842df86ce0cc410b875c82f7021c000813102f60b7c21180cf070e0d74373876501aa0c3c7dd4387834e01949a392bf04990b7e04381a700ca5b0c5f58c0507fe39141ae92bf049a4a9442387f309ee0c04bb5421780ca4a541ae86b9034e021c36c95b7042e4e84944825b01c606943028735110235b493483fb06722cac0d782ab1435085eadb929506ba5b0c04380650d72069c16f8217268650ec1c38813004206bcb8a4217842e2ac21c3c21715450b7e0d3847f00ca32041bd82de866347b4611838719be01948f683cf034e2d741558a51035e31a4bee888124d20cc41f1c0e3233d0f865ae82ab14a10f3e8f680650d822d721c3c06523da04fc2608c2306ce069c5ae86c1055629440d78c69069a5f744409269090e038c1c34367834e11fc26883a3038e0d9c23484c1027e046620480d302310e8e0d384e109ae5b0cadb8c8086f701945a081af055628d20f3c0651656286c12e81e686671c8c88894d911010cbe23b82b388ba0f9c1f08031059d094e0d380652666381c0f4424d981e008413440618442018497782d88447008460741e998d2008467841a78666088c0d3824d03d20d245d641e9834e0cbc258924103d2021c11181a7065e035412984b1049a0d7433c82b308ae033c8018ffd00763e842868cd31fe90cbe1978333aaee069a197c1e9034e09341298223010e019433c8bad05660cbc06784a5096a243a197c333010d07a61af81a7849a32941118c7704a60d7404380650d7207a40d38887105e39fc59a41e984a601941268ca5044631dc1ae86b9010e07a45fc8b35055639fc5148873035e1e0c9d48c3e849b12a4b61824c8567088c0438beb05663262129c32f06be094a1a4c0ef02790cbe0a783f504a5095e18b858c84ab134424a4253810e0afc94a8cc084472d64111824da806021a111cb59044655ac55f422396b2088cadb8cc084470af404342178576021a0f4d3eb00c9069e03293332fd232bc0108c3e82eb019430784630042332a08cc449073a04620b8c217054e0aa44ea406580ca56dc2b682bf0b0901960328584828b088c0d9406580ca0afc2b696c30c22161c0a2888f06ba1ba42eb8efd10e24af4408943b0a9d051615d8576825700b49df4065a7da157202ec2c7036a02fc12593a10122019402e86a10d520d1438b4053828a0b3c33b812b00a6093405f94f10886069c0b8970d04a6095c188834901ca0e8c20e8174828b014c0a28218834f0fcc0f44175834e41aa0b8c0530256110c12b824d096e034c32183e30622102c69e93111ad2350c27884470d52468c078412b82560dec126825702e25f5c0ba4171828a0954197824d227a02fc0a2825505261244a78824d04ae05d40b883ce865f1da414982ce8257095412b812b065e00ca095c0d5025602fc23880fb032511c609584b5098213e2095c255017e014c197805f0ef604aa197c7690c820cbc16743398efe549c29f41b7867206da1d6c47109d61d5a195c29507590c960698f5c836f1aec02a40e781ce06da187d6ed095a212a04dc6eb251203ac9de82cf01360a441958031061e006a123c3251df506fe329867880af06fcbeb80b5059a0674aaf8057277a091c1e9c0bb057e0aec4e2424794263ad20dfc3d32bfa179416682d3009a06fc149402b84860f8c1234029805200ac098857d127d001e069800682ab055429844bd8a6a150c24f85d0893711a49904143a666050c5a84495a73e4722235cbff09421642216ca330bc2127c31441c7885a071c660407b814e01ea072d28901c90d0e26e80ec85cf14644fa82a7139509ee2f48519054a15120ffc4d10ff231c2060c4dd2d99000e09f81ff01820d0c164803108fa48840ff82c905ce03041a191ef04f600cc23584530062) (q (ReplayFast.packedGroup 6 0x6c0318035016a06f402982d3059a1dec02191a301a61aa402b81430849015e10f8417277a214c215404380c6014c169877b059a06f49de8853003600d41af80b50e6217bc2fb8601039a0a6c02192b308fa015c20884130872083a02bc05305a61dec16693bd10a600d400d92b308fa0d4c0de835f082e083c21d93bd10a600d400d92b308fa114c107810b06aa35acb49963309161a041bc83bd013a44d402b84a1057e166202bc33b1589010e9de81cd1426214c1a9829b0c02006c071805700be03e406e80432af2042c073404385b6034c02140dda77a214c00d873101ca101c18a80dd081d015e9de81cd1426214c1a9801b01c603f426580570216039c20384f88217101c0ff40e79d6a149c4dc83ed1369015e24e93bd039a214c1a9829b003600d4398841b05b60bbc1cc80dd09f207fc02b816a81bb1b4414280e30de2034c22484d101ba039c57489c515ae5e1456f40e78242500419d40dd8c7629bc53094f92341018e079919f054202d409f800d10a64ef414f835302b617dc2f786a1037a04ec05f835f0e62037427c81ff00760d6c0318eb507a5037642993bd053e023c35480cd81a600d40a18417080d02d642993bd252a04ac01180b50ef2033406e835f0d9200d406980f3233e0a7c150825b0d52023c2f78161021503761af80b50ef203749de8853053e1cc43648035073203ec13940dd859a08b405a877902560304011929510a64ef4350825b0d521acc047818702aa58448f180d302c213e4085805706f2179c2f680e7209e05d406e8ac482eb179cb1c904f22ce0ef467c416188da050a0aac853011e1acc35482cd016a1de494a919f04a2093c0aa827901a6050a0aac21b0849033605a877902564a5442993bd0e0a1c4c388870b07ca0b1c16480d3019a096c359808f0286017c0aa919f01fa124a0aac0231426042c265904f09f9050e18a844c819b1cc48d180cd0aad02d616780b50ac20a7c069814302760dda0a1c2cf052204ac12c80f305a502d616786a10d521acc069814305a6055405a823882ab214c04c8238828704ec001871702fa10ca095c85300a61ddc16982cf0276060c00183cd01b6052cb91869f23462904047410f8ef65c7a085c10b159a166c53c8a63137618d496686090dbe200a085c441189a3cdc06e8ac50c8e29844dc8aab0c6a53e4155863e81bb042c09094f9094219b433580dc821716645428161156e050ca7c861c81bb1b7c53a40c18182138c26887f9067503060608423005a008c2cc88e501ba2ba408584fb09ce2b1403f93871552101456f410b89a22b3426b8ac52de24e2c08740dd818213449fe40c1805a030455b84db159a037424b8ac481bb138c06e40c182ea125c06040dd89c22ada006c023005a0374268810b2576467c2b081af01c603ac354808f00320034087940f112649443c1812b084e5c12095c59b0c8e289429d410f8b322ba45668adf1552182435c86330b2a0902085c023005e0374268802d0cf204ac31a91c7112a20bc1678285021618ec35e835f247e59d427c858f284a18f2085c4d1004600bc8e388930f06225441786d30c6a00b435c9705247e59d424e858f021613e4087942505462af2095c02d025503763fc802d01b904ae0b0843c821f008c2cd884d15722b344dd8609084e1b4c27186352fb2298a06ec379004603740878121857e1732087c4dd178e0cec2508edc81bb008c2cc8ae9158a2a14537842709421b6412e87bf110e15ecb7d8ab70fd62b7a061c0d3277a468c42986a904ed02ce2cd8ab9155a4d1c54f402f80b62702016c02d24325adc05996c3005e214c9de80dd0186039600d849d001a07ec178839b01f20e32061c0dd2d8602cc09080c32b6e0354011831f252a00bc0728f8d07d6043c22b82e90b35043e3178a5f155e3a9c1e2970481cb03ec84481131fed03760618853053e1a8415086010bde467cadb80d5277a008c18f802d2432193494a873106b60554083841d1bc60372061c13b01e60404429829f011e1a8401195b7063e5b0c17080dd00924ffc07240b3a51203cc9d08853011e1acc0e9927f0c9e4a54398802301660ea41d5956b075e0b8c18f80c30016043c09584fd070a214c024412b9686091401b82cc821f214c17a808e8187158c26440b390a64e8432781d3045607840d4808f0d664ef494a8047034a0c5c00584cd05c6158cae2408f84ca006a043cb7d1736128c2e9404f87f60cca017c04f025602fc10280d3033a1d4401780fb016500be011812b000a013c9de80bf005e467c14f82a1020e1a840eb823f2c9d00be095819d0ea2008c002835f009e034c9de8205017e4a543b580eb2bfa048407c801b006a13dc023808700d60b6c18682e1011e24543679611018600bc08b810e818702fc426818f0de5021e061839b1482021a0c7c22d00d638f4180830d0e0e023c255830a81671cc41508ed30bde10da027c023009e08cc0598321057602ea090d3bd01d6006c01680188167034c0598ed3009e081401680eb277a006c00c818f0241021e04383f682431abc0898117041a3bc2059d295040a3254beb404f816604840598205005a1cc4aaf8e5f1b6203ac2f2864d24320eac1d4804f009a4ef419b801b041e07ec17a86b10536103a059c20503d202ccbeb41e981a603cc779400b8d52002a0f3c1b50d55) (ReplayFast.packedGroup 6 0xa2414384e30a6e19943338661238e182c2a58595112e4ae441f8e372cf25d5432e820707825c3a0dcc497038a16540dc41c5839e0afc32b41b9892e17640e7858f00fa0bb204fc02d006e06bc2d885750d7a182c04f85890b8a0a1cb2383192c4e166411681730139027e01680370b6202a401681af0aea182c35e84970aa219ec0e687310b8a1b6414381b90b8e21cc4388649270e165c1fd94d910d2176c33894bd0c4e48b41168383013d06e6016858f0b3e01f433840a9806e00b40d7835f015206e41d985510aea173c1a689510c160f0c2cb81c503f616242e285c710f2201441f837319fa01cc11681f903d6498a0fdc02d1f52217c41785c70b89071601685750b9e15444a885970b1e1654a128588837306bc01b835f015207343988635037216ac29c8e89112a20bc0e2858f0b2a07ec16a852e838b171c29b41b98372071216ac6270d9e0d520e2c2bf0ba506e60d7835f015215848cf88530d12038c047838f112e224c41f9251295e40142c7859f09ca0bd4bad40a9805a16c42f08629109a18d41a6849f0c160f0c2418805107e5e2cbab8073045a06cc0544037806e00b40df802d022a0b3c122947d013900de016856110a604fc08a8911048a1d642fd94a9059a51940058036822b28f457f82bb14dd01f63679483022900f60d7803d0d721af429a403d838a06bc01e82bf15dd00f60dc81c5035e0a1c29b8b7b09c6158401e807d002506e60e281af05aa07140e7859f0b1e06e40f9c2bf002506e6367807d2eb6520c279838a80fb189c0e281af039a1cc4132807d0a7214d429b8287039e165404f852e80fb07140d7807d03720594a13407d8c12099431386d30c6a06bc0f9828716f60d4c15184e3281e2df444b8115107e163c32e822d00fa533a0f9c1af03e60b5615f8b7a83e7099431386d3035e073439882a3039e163c2ca8115013e31220e7c63509c648fa0e2c02d035e07341d98b250aea1b343048b890db20a1c0e28c5b02ca189c2b08aa904ca18dc08a858f297a01f4b4441c5835e00b4592857517120a1c36c8609188a1b341d9849d0cf615242cf8d31076e0fec1728561093614fa0cccd1b1e5d024e04980c7839e4a54a2786c90996031c23c82f708c9024e0d7829d01262c249fc82b514c9024e14e8055032e132c0d785490b3e181c1bd809302ae157c41d930f10f24fe4a2781bf03322c4c53781f3038a3acc1a5967683330e4c0cc409380aa0a740cb84cb011218b41bd83bb00aa167c30381570abe1fdc42f92091d66024c2ea86310c6e08b416a969d2cba299a1bdc59f011207e4b4b8e17045a12fa0f9c63703e50046319859500210dde75a934d0e010d9e35c86bd0bc502968f48317014904be78e812e81bf037c7ef81291ea104bea708f90825b1f1c0fc93372a55046e096811b025e3bb21aec5cf09ae154208ecfcb204604747a342f389ae10a4179435b822e044c7774355a906027a1a8c62d0112132c2b3932c82fb163c1a840b9886a02ea015c17d012a03740f0802b048a0b3405c941886a7189c0d2410f821606949d08853021e002a0a2d4af2e825d52007c401001d02760e48144805f02741ed81be804700bc011412b8256008a016c653005900ae015802280a7014c011406f8ca601ba1a8d5cd00450d1e32984ee86674c6c01143318ca6132216ac65305a9052e0a58022865b194c21e4329a4b2008a175c2eb00450c861948022862b5c34011430f86a2008a184c30900450c36bda8022807300e4011430b9f36008a004c009004505c60b880228607194c36343019eea008a178c6530b6d05de0bb802285d353b401142e18ca615fa121c24300450b7e3298d7285bb53a401142db9cf2008a16cc65321650b0e2ad802285370b0c0114225844a008a10ac215004509f67d5802284eb168c0114273a186008a138d0b7004509663298f5e84a7194c9ff42518ca64f52126c6530d4508fe32991e28467194c71f42239e12008a0f7c65303dd086e16e8022842f194c682420f9522008a106c5ad004507ee329869a83ef5a7c01141f3ad36008a0f4d62300450786b0c802283af580401141bda54e008a0cec6532a35036e06d8022831f518c01141878ca651a20c1c6531229060642c802282ff4a2c011417da4e2008a0bac5b5004505ae2d9802282c31ddc011415b8cea008a0aac66f0045043e33480228217191401140e78c86008a072c64100450376310802281af186c01140c18ca60fda05ac3e9004502761ee802281331da4011407f8ca6172203dc65309f9018e341802280af19fc01140438d0a008a01ac4c109f6151c23480ad1e92105c06a8ee901ae3cd407c80411db6380c03d9207030100be029810e804b06f4016400d816a214c3988063001a0a842f785f7004a10dc0698ed2804b0b34b9080d301323b4a006c063277a214c01a835f016a038c00d8043004600b4060800d0982015c03f86cf084203e42348475004a05fc04e802f0606124c0fa409d88a61b4c8e38895105e037437f809d050a0c0c16640dd8d7a1ae431d409d8dfe1bec142858f059a5844827407f816a010c016800d0182008c071806306be01fc04e80dd0f8a137c55d80711541015e17282f505e2027402b80dd8b762b045698b71154902762cc8ac515522dc456b40579a22471c26f8abb24722a82021d3bd10a6)))) (q (q (ReplayFast.packedGroup 6 0x9402293bd01a604844298115183a003401e80ef01ee0f4c00d82ab01be10fc27c8c1f02c500360058853053e0a84354808f001a0064bbc400d804a002c0908115233e0f4c1558853183a02fc108800c808b0b3c05f800b004a034c24480650082214c2498c1d07a6078c0c44037806e1de401c813f0016009409083d3022a0aac022804981a63dfa022c045008f034c0974045801632542f2403780460cbc01c813f00165c7c16781b5047e4aa40698d8680174af402480d3006e01149d086b30d521a849de82c70496092402981d3004a002c0df84f904f22c2c226865107560fc2005c049006e011494493a10d664ef4292800b0ca2011c0358067011e0b8c17780908017012494483ab001501260698037008a4a24124824527421acc35486a1277a0b1c12580bf00a6046c07581ef043a023c0d2804704ee095c024805d04da1c7202ec0370492092c022928927421acc06980bf01d6023c08d81a5277a014c01281bf038a014c0df8047048a092c0a682e301a20bd4339404980a602fc01280490ef206140c14049837e1c3c02f830323ce0b8a022c0d3006e01141679289049603ec092805d0431011601b824b049200941679289052600c404d8479084900de01b971f0ef2074c09f8044806f01249d0825b277a4a2401b802501de027c095808d059a0b4c0e680d314261c4ca1c81ff00be127407e8eb501760afc03e89db145e28ec360861d0f7d02369d0813b0bf602340198313233102362fd93bd03a64e8435486a1011a1e5c061803a813f4ef49d0928901d6006c0778049006e074c0128039014a03d407b85fb29f6033402881ab072a06b416781bf021605dc10d8163034a0c140aa81ff013e0dda066c5fb274200941499199059e06fc08740a5a77a4a24075801b03a6009439882cd05a6079c10c81bf06ae0c142fd82c3014a0c32024c04925124e8435493bd004a03bc07580cd09f1058e1d982bf02c6021a024c1d32e3e1de42948045859a079c1494037808a00dc2758305006f4e8413f804501aa008c01b804902a609fc02292bd032a4a240338023006e012401281b9011e099435980d503fa1de464a8651008e069407c81f5059a09240e2939903520b8a0e2c39d197a14f201bc0370ef25032024c6b3032a0ea49448067011e0eac17184170d6606541d480452512019c04783ab05c61cc40e983af0982008c02481a9811e0bd403d419584fe0654022800b83a6194411583d712220b6c07593a1277a069400d80470d6606a418b800b05c65f9c1264045a57a09fc01281cf038a035402241cf839e009413f92bd251207340dc81c3038a035427c81eb03eb074c0f393a113fa4f2419a82c702a507ae012827f2512019c9d082cd0d66023c1ab8425256602420e7c0f92511073601e940c838b4ef494480eb27421aa4066c0cd0035070e344835c837302ec15f8568824304842e282bb0b3106ce16983e50599066632c80ac832b035476941899d1e04a474b41758ed61db2090c2c10241051e5f9826903862f9a05bcfcb023e408a02dcb7d171a4e945cd400380060b3a02ad5b702e60154259884d09d2016c25082f90c1200b4213811926862204934848501c603a40a3826880b700b45fd805b056a2b0202dc05527f200b45fd8173064612cc4268c41078610b4274805502e61824826813316860914a3e82cc80ab05cc016818900aa27fcbf080e9094205d41794055831205cc016805b00aa341c42683c916e5015630480e9038202dc02a4189805a2fec1588ba282eb0aa415389d682e716f401682b10c3d056609f815882d705d40b5803282b31304187411b823606620a2d08b02263fe20a1c2d705450466213873481530b240c9409f9f5a0ec4111959a80fb0afc51040778be606f4016982517e500f601e807d01e601da03ec2452bf901de01c82cd052203e419b403d81e6034c01e802d0ac21acc35493bd007203ac077801b008a050c389847303e9011663884f9033100f60b08039839a00dc14d80f9007100de1af81af008a109c01b802d00ee027c01e8ba708ce1b6412e80a92e0a0ecc03e88710fa6046463e80cf05760a0c5628173048a17ea08cc02d174e4e1c2758cbb060a591c562407d805a2e9c2e394f50b1e01f465940a9805a2e9c443882f29ea32cc1a982bb158900f68cf80e3035e01142138037005a01dc04f8145023200f43df8887110220bc93484850151046627d802d2fba128cbc98889110e2204402882f24d20dd43bf826709a204643f58b990b8e53d42c7807d1919046609f8c9308d2130408c4145805a0ecc3df8889110e2204402882f24d2121405483750efe401426881ff04ce1fac66c40a9971214fc14385c72cea198a04fc02d18da0d7c66297dd11025e4c93482f907c631b4251877f200a3ac4268884d02b2065203bc077233e091407c81b280ef011403b92bb063a0cea03bc1af284d011602285bd057e027a022c09f0152125c01b86bd008a071404f80a90b3e163c15f8144808b06e404f80370d7a02a424b81af052a076c022828b05120a1c29b80770b1e167c0a2c07d002501de27191c7112a20bc44b883f0c6a1b4c1a6860b027e199c33297550cba1bec1e083c70f160514a8a87e5270e062410282ad01aa038c03b955f031906e601b86bd013e18d40548497035e076c0dc80450516) (q (ReplayFast.packedGroup 6 0x4fc00e4069807e13dc06a404f847a01ea01fc00501e6397c0884005aaee00fc0278005005a5b0c03685c0800b1d2c016804f00ca001433e803f00da17a42f185df07f6031c14e8055095e115c36b83d104d601a2036c74b005a01949fc82b1056a173202cc0c700c9013e027929500a9013e2598005007e00b435c804f026602fc02c806d054e2ca45998093013501b635c8be717e65e4c00d93f9053a132cb3786b50002111460040598dea016403b806d093a1284252801b27f20a74b3786b5000211145fa406d8c12046444587850a2a0ef41e1801b099659ba02cc6f50c120a9c03c8059094203a408c888124d2024c19c405980f201d2027c4b30c9a001401f802d0e5a01b402c82a7009e01e626d84d7164d013e37a8609005a1cb40278075964e0204049801a809f12840748119110249a4027833880b31bd43268609005a01dc03c84a102322224440888b100a20fc9348785085e128401680770d7218240ed8927124a021c00d8339078608dc311978b00b2145431b81a700ea09043cc85a70f61021e326872d009d01e601680770e5a2f94040804f003501de26d84d717c901b6027801b00da01dc1538be709c22fca03bcb2909c22cca036c06d054e3b1a036cbe7268e2fca027c0890c5a132c1f78447020d00161ff86ef09ee488400290e8807f56dc0168051009e4a540db845701aa00fa027c02d00ed00fe016831f007e03b43b5813f02ea607c1d096a4807f00b4028831f007e06dc3b2971102a100fe0168051063e00fc9b680cf02a100fe01f831f005a014426d804f02a2033c7fc84f509961b542508ff6807f00b4028831f00da160c0a8803f019e0ac41638fc10a0e077c03c81b11f4901e6016805109b601b43a58065063e1cb49b68ff9058e1d441a783a11f8217e40ef84a6807f00b4028831f059e1d940db82b1007e178a036c02d00a20c7c09f80ed00f21d94164806d036e178c22b80d5007e054203cc02d027e03b4028831f01aa0544067936d252a06da036c02d05620542028c05104f5013e016804d00da01440278077896603b2036c02d2aee1b54377806d253203b2036c01b005a013435c97dd110249a4444883f1dfe4c4c1c88130809f013c4458785003600b402684a507863fc2028c2e705560aa4581404f805a006c9d4804c803b007405f813b09f2015401684d1006a013c028822101e601e41b582e11acd014601a804f08ae049c1938b6700d62e2a00ec0bf09f200b401a801d298e1c347ce81d100d9007601a801d01e61c32027cfdb02523d3200ec0bf09f20154326802d09a203cc028808701da3c6c00e811d0dee013c02d91af00ed02ce01680b3009a0ad40a34087805a505c1a8801b016601340619347056a2fca028c4f9005a134403c805101d901e608e86f902463d4a028c0bf089e04ec0a480790206132c0fc8253018201443f0407991220e9c05982bb010d013e1588bf317ce27e4583804f0b8101de57a8b6b00f202ea036c1271f1900de01a84f90eca01540168ed3298e0344097874f09a200dc0768077019a132c044806c819b00b400d80b3009a4d1c061c2b517cd01b6769802d07de1bcc036817b0036128c0264037806a13e4326876500aa00b476994c701a2038c2c194b309a2115c06180370aa6033406f86f30d6a006c252804c81bf00b424e84cb003601349d4888124d20ce455582b517c90336ba5833d05fe273c1be40378186160c22b812f1da600dc17380cd0a160d6c37981df09960b643da40d1825e3b4c2c18765005a219c076803708ae0b9c06180d10a160d6c37981e501fa044c08b8e8481a33b4c2c180cd819a1ed407c8e9a819b0b1c653816f0df21692061c573014601f61e1807c806b0c7c05880350186148427c40c38076030c065c0d50235030e06a80b10076002c4fd819281375e4c00d403581aa00d401d8152806b0354058831f09f2147c01d82cf1f7a11d404d82fb28ba00d204dd45d013502c605880c304da00ec0d940c3863e12a41a481ba81630c7c25481bf05a102960528297023e080a052c28f02260434100409f89522fea04dcd911e1e08e40cc405b80b6174a048c417208d023e26b806a811b02c4baa850909fe50da03ec4cb003501ae07484a108520a62032c04d00bb164415885c4809b55dc02685df0562195a026d5b7009a17a4158864a809b013400d84b300ba1d940b989510562170202ec5d312a21d942de404d8966006c02685d312a24f042de404d80360ac415d82368037006c03285368037002c026813f003614740ac404d8016006c00582692aee0134adb853f00ba0ca41e5828d00ca2e1405d815f0b1e0c82032c00b056209a202ec53f00ba019444782b5153d019639180551632109c36b825f2bae032c440405d8c12138407484a1056a0bcca9382a71052222c52e888f02310136abb826905622dea024c0e706010116816811f1fc100f6814811f1fb5006e134813923ad006626e84d702d90036188856a8017003400c919f0016009400d403794265844166401b82420f4c08a82ab009100669de800d006e002c012801901a60de4aaf85e52d7257f4090804d05a60b3419b83d3003606fc08a81690e260aac74f82270226143c7ec401b82c25c8200cc0d3004a002c090800d025e00641e982ab022900660068037007a361a006c0370016) (ReplayFast.packedGroup 6 0x442788009069e04bc00c80390112082401783a7073e39d424040198016001c00884f10012134401680190066071c03f805d0246021406684a100f102160cb808509422ebc04c80571056012a042c06701ca01b403480e903d9017603f8f37057201745fd84a10c3d017631a81972a12017203fcf370daa06dc07c84a1032e0ae402ec613011a12ba019c4f1005a114c09e86d5036e03e422886d3112a20bc08e861306ce1bea00cc0070022108c004836109a204bc01680190876458409e9587036e03e48aa8d1105720d8c17e84ae8033001c00884f1001200b40e3813d0daa06dc07c82b908a2065c31a83630c2612bc2838d77112d00260048011806a00cc02f4009803200b400d83c3000e04bc0049173074203fc0084019805a006c1e1860b000e13440978019026604ec05f80ad00ba108cb6a800901e245cc7388ee50a2a0e6c1d0823304a6029c41a91611ed6462c8aa81a30caa0d94183884f0ffe082c0ee978e80bb0064019c00701860d642b24019800e006401f800989a213c40044019805a006c1e1812f22e604bc00383a10023034c6a94009803600b4252849f021a10b48e38897107e52bc77f858f284a1762003c12f005a001c0088ee700664624004801b07860db48bb915704a60b7c09d80d31ef90026004812f0066001c079802d208e3cf419f83df059e04941694009806604bc00880072b5240ec004805d003204bc8c4836108463b9c05f800b015a029cadc87950f3e02143f59157004201fcac3918d22c61d241c68ee7073a0ad4a2a8f6e810b04bc01682fd0fd601fc8c682f10e92128415c8139019901768c48ee7005a006c1e1836d22ee455c048813b04a50026008812f006656a48c4802d006a460c005805d003610b422b800880bb00b4017813d008b014422b81b6806704bc08080fb0033034c7574011825e00b400c8033273e002c01684db09ba135c097811301ee053408f86b90c12509404386330b2a09048c5801b09fe00bc18d8010806700b426e84d7025e00cc8238453006a1fac8da8087059e03dc0a685950b16061c2809098806700b40978019896a0062003c12f005a001c26b84dd006604f402280fd00323abc8d880d4808b00b4823803f1e7a46d405e812104b100ce016800709ba135c005810301ea04f4ad4814d01620a9c04c400781fe04bc016800700360f0c8bb80bd04b201cc84b8045208d001e097802d01fe425c09a8137059e001c0f88381208d001e0448085025e39f4016814f000e3cf482083890aaa0942003c12f010a053c8c68361033a0f648ab80330362001c22d402f893a022402e824f2bc659bc063802f059d01760d78089093a017405f8107053a0dbc35b80d880bb18b4044849d0fd2091c51b886e8007000c02e414d8006070a00cc003003105260018216828f000c1a3406f800601ba017c003005d04f6001832c8273000cb1a412f800606fa096c00304a900a600180288257000c09e4129800605e2091c00308d5048600182ca823f000c0ea411d80060caa08bc0030849045600184668227000c218410f800606ea02fc00300bd043600183b2820b000c52140f980061a7207bc003134103c6001867a81df000c4bc40ed800625da075c00314050396001867081bf000c57f40d780062fc2068c0031661033e0018c26819b000c66240c3800613e2060c00314dd02de0018b988167000c5bb40b180062ffa052c003127d026e001893c8133000c59d409780062b12045c00318f9021e0018cba8103000c5d3407b8006171203cc0030b6101de001859680eb000c2c8406d800615a2034c0030aa1019e001854c80c7000c589405b8006295202bc003145d01560018a20809f000c463404d80063052025c003196501260018b50808b04cc08284150a0900fe001803500bd003e5ac8003001d00960018024807b0bac019403784ba0a1ca18402d8006002c24740258162003a00bd791285500560ab817c8013129424f85dc800b129449993a88007001404c8053000605c406b80b504860cca001c0050132014cabb831501aa06f435386990012009400a80172e960c2c01680031b0d00b6a7782d2802f001418a809900a60ba40bf81bd002a006c06a86a70d32002401b955f074200b40218017031e000c0524037800a0c5404c808a8007000c219402d800a026418a80d5001230747de4009800a009404c8053065255dc39681bd0b3a4dec34c86a70dda09f41d0800901aa05c40219039035a062c0249531298e0d042198fbc803b484c9d44015800a014c04c80e500ae018c1a283290dda56541674005800a01043b58015000a00b400e84f709ea035401b89fb1efd007600a8005003a41cc0848067005a4e7c078401d81aa12e400a8005005a1bbc069944d20e627ec0844015807e13dc18f929509ea015400282c5005a01a400e801513f602dc01e86f900890056025801d002a025c01f83ab252a02fc03f8331290a0982025c01d002a025c01f83a100d2001494a84f709ea015432684d1027e00b439685b900360134078804b0d7228541e182b100b5005601f801d07520eac1d08069000a4a5427b831f09ea015432682c509a202fc09d813f0e5a53bcaaf8c1d0be235a405b8a15007a005437c8045025a013c675801b078602ca027c331009d0076034803f000a4a5427b84f5058a))) (q (ReplayFast.packedGroup 6 0x1c00c802d00a605fc00d84a5001a076c07380130082001c1de800d001604cc029817f0036003c00c802d036e03e41a180048027001c02980ad0276010c184858f0082077cb0f8012801f001c02980250086003c13a8021059d00960078715059d008605a8030801f003c00386c900a600842068025027610cc0a5833d01b500960038021081a014c016802501a6009c0f880c31a460eac7f780c4804f001c05a4025805a084c06181f1000e0852010c007005a0084823892b018602d41094021800e1b24029813b029608941fe80da802f059c01e400d800e014c1694007802e0034003806906be003400b800700d2009c03280790049001e00b800d00ce001c017806d00b2005c0068067004200bc03686c3004e01dc2a4805d035e01ec016801b04ba1a5a017c017001a00bc0058074805f00840068017004e01dc1fd86c30a9200bc131807a805f0a940e0825f19c1009e0108017001a001c3648027001601d4033825f018e132c236806d01f215bc172815c804f005c006800b00c9008600b800d0016019401080e4802f002c00b800d01f2001c013802f006a01043bc84cb007d00d601780270016005c00680f90c12006c01c802d094a0f0c39d8881111649a48e68785006a035402380e3200a012c26d8515004a0264058977100ad012e07c805501ae49cc068404782120e840c64035807200b40058017001a03e40178035004e028401280c28073002c00b800d01f2001c3bc8040805f001c23686eb01a6350c8ef83ab002e002c00680f9008e009e013800b002e003407c813f005a0b1409d80070d923a9423683ff0b1e10cc17280c91d7a170c380804d051a5b5402540278016005c00680f9027e00b416280bf0266182401d8025025a030c87c91152282009c091904d228a132c0a340278342038409f802d002e003400386f5011e0ac4045805701de03b422a823b2415005e0308b59000e031c017806f005a00e43df888b0f0a22049348889107e201400580270c12003400386f500360f0c1b8807100fa18dc15a81a70cbe0294058823509ae188c00b81350a2901f60009313012d01c6037802d00360f0c01780390f7e22049348889100a002c00380610dd6182412280712f163d0c03983f927ee07e436485eb09d901c60068049809202c201cc00d001600e2030c027001a018400580d680c3009c00682b1016d009e013802f801201c2013c02708461824006806f005a009439a888124d2465c017800b27f2006c9c7814900930ac4040402f804e182439a8881232e49a4005842300de00b40038025001a031c00d938f005e0522019c02f0161009e35f800d0d8201242118027013200941af8165024e037a013c423004e017401640278d7e1b04006809300360124313868b0c12134c95283c3271e2174442882700e620149fb95ed01820b9431b94cb2eb5003631a803300e20044030807d03b6002403f800d0dba5eec26c866b112e225444c868b107e20543c28027012623bc00d83c3141252bcbab851101562bcc22c8455057a067a006c07f00c200340198b2680ff01c4008807d0012018400680330d8219ac0ec4009894a002203ec061001a00443048071006618d400582b917ca1b541da8b0480c301c403e800d806e01fc0388085001a132c003846d07fe018432886eb01a6112c6a1839b0756028cb7b80f3089d01860698f2c801b01fc042801100e2137400d84a506d220fca57858f284a001c375846d07fe3a941488061012a00340184085802201c4003800b006608b412482450496021475280870daa163c00d84a506fd021e13c86c9099615bc0648ea4810b00cc16386d5008101fe00880712da6006c2528635000e13741b496d5107e0e5c0d94037858200da03ec4fb004901e60038779032101be03780068067002c01986ca80e3001c016806f827e1de41d6805d800e1de401a82b280670b042718071003600cc36d800b00ba01bc01a807d005a008403c407d891a001a037c05d00661b6c005800700de01e4016813f0931017601986db09c601c400d800b08fe0174037807909d600b203cc2b902850176061813f00b901be27180710042006a02ec007006a030c3bc83db303d00ce01986df0572138c038801b001604c402e802d0546008416b405d8282001a019c03709c601c400d800700164fe405d82b902622bb40a083d50d820aac888802d0286004c4438691149900be04082af012d0026017801a800f001c00c80090066002c03793f900360c7402e809f0572002202ec009003200cc037805d000e0ae49fc801b001601f4b8281650c6a01e444b961b03e501f60058881232e01e615f8079238d01be02e8019000e0024037807d11261e0c5d7800b050101f600582bf238e0ae403cc4e309522da2037c00b0d26002202ec427003100ce0198009006f002c15b403385820026005803900120a1400581050032109c304806f054e5bfca494009806e002c082800700660064213813f2d8e03e45d788871102473401c807900ba002203cc00b00dd017615881c1282612a4040403980c60ac406f4009801202ea01bc00b00de0a5408740338252033a00cc0110007002c001401180161b2a004c6bd006d001e00381010011001e0978019064a001c004802d025e00641d0807d0021006607d80088023034c72a4009800e) (q (ReplayFast.packedGroup 5 0x58400482c9043e017c25a80c28013001400180c30256001c0298460800b002c0028009021e001c06e8053013a07248fc802a8013001c005800501ba000c00081610592035408d80a9043e5c842f2805f01fa4fda002c007000600040b080d5000a0064088802d2e8e014407c842727861b52002c00700a6001416680030076045a002c007000600040b080530592032c0028229163a053c8dd8cbd04e500160018001059200b406a812d000e000c0008161005a27f4022814480072d6400580070002058402980050006006c9fc820f0112072c0c0827103ee5ad420f4003800e001406e800d000600040b0802d001202c406693a9110e1f3c0198099022a17fcb9a4009800e00340018615005a0014004800102c2003c989882911160462007c007005a00040068003000a058406793a911124c3c402810f000e0374001805302164fdcb9a80730106055c666800f077a0134baf81d6800b00340248011000600b426b800501f201aa002c007000600b4250801b0002058406780b301d61ae430b8735110e1f3c002804d01f222d40314011801a00b402484d7000e00040b0800d000600b40248013019e4ea444092691e861a5405992a510e6001c001802d0002058406793a9110e00440754013800e000c0008161005a0a34989801d00b5004600387cf00061ae407c8063149a09bc2e38015009900360038037001a03749fb973501060784007c007002d0036003801100020584213800b005a1374006800500364dcc4409197256e0ae41068130801b001c0058011005a13740008161147e003425082b90232222444082bf261e465c57691e52d1a02e2006c2bf05722da2002c00709964ca417e815b2ca2090a000c007001e014c00c802d01ce05fc00d84a50c2a0034099813b001602b40008013004200141de80af077e010c184858f02d61c04b0f8581003e066c440888b232e1e1428991e500b6013c22f83a4800b00144ff82b900b50086003813303d20ef428a88830231004e003800b01ce135c26d84dd00420104153801305ba047cb6a80d08027015cb6a8054800300340058019005a0004261802080030064261800700260034005813b02660064029817f003600b4073800f000200dc00380ad045e08c425280cf014a026c9d48005110e222c1de83bf105e1e1402183090a26163c0b5804d08be04c429593c7257e1f62009c00700a602b4006800b027604cc00c817f0036185401684a501ce003c10284c30026008401283bd015e0efc02183090b1e05ac09880290dc60afc067809b009a1ab4b0f845f0ab100960028693019d008626b84db09ba02c4b6a80d68027) (ReplayFast.packedGroup 0 0x70046001c00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38317 : (runProg 6 (evenMask 217) (s38317,get4 s38317 0) p38317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38317 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7288,(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),Z5113,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5566,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2751 117),(R Z6490 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,Z3873,Z7475,Z264⟩,⟨(R u31 Z1358 31),(R Z5219 u91 91),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2299,Z5798,Z2299,Z2299⟩,⟨Z2908,(R Z6710 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z4324 u91 91),Z7676,(R u78 (R u74 Z691 74) 78)⟩,⟨Z1765,(R Z5328 u90 90),Z1765,Z1765⟩,⟨Z2458,Z5867,Z2458,Z2458⟩,⟨(R Z3077 u64 64),Z6914,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z941,Z4655,Z7846,Z941⟩,⟨Z1965,(R Z5449 u91 91),Z1965,Z1965⟩,⟨Z2658,(R Z6253 u94 94),Z2658,Z2658⟩,⟨Z3321,Z7184,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7342 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1176 u95 95),Z5164,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2183 106),Z5582,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2783 117),(R Z6549 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4127 u90 90),Z7510,(R u4 Z340 4)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5252,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2351,Z5817,Z2351,Z2351⟩,⟨(R u121 Z2934 121),Z6785,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4368 u91 91),Z7721,(R u15 Z718 15)⟩,⟨(R u4 Z1822 4),(R Z5360 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2486,Z5998,Z2486,Z2486⟩,⟨Z3104,Z6935,Z3104,Z3104⟩⟩,⟨⟨(R u4 Z987 4),Z4712,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2012 103),(R Z5484 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2678,Z6318,Z2678,Z2678⟩,⟨Z3384,(R Z7201 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,Z7405,(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z5180,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,Z5684,Z2223,Z2223⟩,⟨(R u117 Z2834 117),(R Z6626 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4180,(R Z7565 u64 64),(R u68 Z378 68)⟩,⟨(R u31 (R u15 Z1573 15) 31),Z5289,(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5834,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u57 Z2953 57),Z6831,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4420,(R Z7760 u94 94),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),(R Z5399 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2503,(R Z6062 u94 94),Z2503,Z2503⟩,⟨Z3205,Z6976,Z3205,Z3205⟩⟩,⟨⟨(R u53 Z1032 53),Z5070,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2042,(R Z5500 u91 91),Z2042,Z2042⟩,⟨Z2706,Z6370,Z2706,Z2706⟩,⟨Z3530,Z7233,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3829,(R Z7433 u64 64),(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),(R Z5200 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2264 u42 42),Z5700,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z2884 u64 64),Z6678,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4247,(R Z7622 u64 64),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z5307,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2414 15),Z5850,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 Z3013 57),(R Z6877 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z887,Z4604,(R Z7829 u64 64),Z887⟩,⟨Z1924,(R Z5416 u90 90),Z1924,Z1924⟩,⟨Z2585,(R Z6193 u94 94),Z2585,Z2585⟩,⟨Z3295,Z7027,Z3295,Z3295⟩⟩,⟨⟨Z1088,(R Z5093 u91 91),Z1088,Z1088⟩,⟨(R u103 Z2061 103),Z5530,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2731 53),Z6434,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3595,(R Z7255 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7292 u64 64),(R u1 Z11 1)⟩,⟨(R u31 Z1131 31),Z5132,(R u31 Z1131 31),(R u31 Z1131 31)⟩,⟨(R u121 Z2126 121),Z5570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2755 53),Z6510,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3877,Z7479,(R u78 Z274 78)⟩,⟨Z1409,Z5226,Z1409,Z1409⟩,⟨Z2320,Z5802,Z2320,Z2320⟩,⟨(R u57 Z2914 57),Z6717,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4345 u91 91),(R Z7681 u64 64),(R u15 Z706 15)⟩,⟨(R Z1788 u39 39),(R Z5334 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2465,Z5871,Z2465,Z2465⟩,⟨Z3087,Z6920,Z3087,Z3087⟩⟩,⟨⟨Z966,Z4664,(R Z7850 u64 64),Z966⟩,⟨Z1970,(R Z5453 u91 91),Z1970,Z1970⟩,⟨Z2662,Z6270,Z2662,Z2662⟩,⟨Z3351,Z7188,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R Z7357 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1180 u95 95),Z5168,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2196,Z5586,Z2196,Z2196⟩,⟨(R u117 Z2787 117),(R Z6557 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4144,Z7518,(R u4 Z347 4)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R u106 Z2375 106),Z5821,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 Z2938 121),Z6790,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4388,(R Z7729 u64 64),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u4 Z1831 4),(R Z5383 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2490,Z6014,Z2490,Z2490⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6940,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z1002 68),Z4724,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2018 103),(R Z5488 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2690,Z6330,Z2690,Z2690⟩,⟨Z3427,Z7212,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,Z7411,(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),Z5184,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2237,Z5688,Z2237,Z2237⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6642,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4188,Z7576,(R u1 Z401 1)⟩,⟨(R u96 Z1651 96),Z5295,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u106 Z2391 106),Z5838,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6843 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4488,(R Z7766 u94 94),(R u65 Z840 65)⟩,⟨Z1865,(R Z5403 u90 90),Z1865,Z1865⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6082,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3209 u94 94),Z6988,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5076 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2047,(R Z5504 u91 91),Z2047,Z2047⟩,⟨Z2713,Z6386,Z2713,Z2713⟩,⟨Z3548,(R Z7237 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3835,(R Z7448 u94 94),(R u65 Z213 65)⟩,⟨Z1289,(R Z5204 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2269 106),Z5704,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2896,(R Z6688 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4256 u90 90) u91 91),(R Z7631 u64 64),(R u15 Z615 15)⟩,⟨(R Z1734 u42 42),Z5311,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2429 103),Z5855,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 Z3027 121),(R Z6883 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4620,Z7834,(R (R Z911 u66 66) u90 90)⟩,⟨Z1937,(R Z5423 u91 91),Z1937,Z1937⟩,⟨Z2605,Z6210,Z2605,Z2605⟩,⟨(R u96 Z3299 96),Z7031,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z1099,(R Z5097 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2066 103),Z5554,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2738 117),(R Z6448 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7297 u94 94),(R u65 Z24 65)⟩,⟨(R u31 Z1137 31),Z5137,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R u106 Z2173 106),Z5574,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u53 Z2759 53),Z6526,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3881,Z7483,(R u15 Z295 15)⟩,⟨(R u96 Z1438 96),Z5230,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2336,Z5809,Z2336,Z2336⟩,⟨(R u57 Z2922 57),Z6748,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4355 u91 91),(R Z7687 u64 64),(R u15 Z710 15)⟩,⟨(R u103 Z1796 103),(R Z5338 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2475 u64 64),Z5966,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3096,Z6927,Z3096,Z3096⟩⟩,⟨⟨Z970,Z4679,Z970,Z970⟩,⟨Z1974,(R Z5476 u91 91),Z1974,Z1974⟩,⟨Z2667,Z6284,Z2667,Z2667⟩,⟨Z3357,(R Z7192 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,Z7386,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1185,Z5172,Z1185,Z1185⟩,⟨Z2210,Z5675,Z2210,Z2210⟩,⟨Z2806,(R Z6562 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4163,(R Z7528 u94 94),(R u68 Z361 68)⟩,⟨(R u31 (R u15 Z1565 15) 31),Z5281,(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨(R u106 Z2379 106),Z5826,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u121 Z2943 121),Z6800,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z727 15),Z4401,(R Z7745 u94 94),(R u15 Z727 15)⟩,⟨(R u4 Z1837 4),(R Z5389 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2495,Z6034,Z2495,Z2495⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6944,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5058 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2024 103),(R Z5492 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2697,Z6340,Z2697,Z2697⟩,⟨Z3472,(R Z7217 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3801,Z7423,(R u68 Z173 68)⟩,⟨(R u96 Z1222 96),Z5189,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2241,Z5692,Z2241,Z2241⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6656,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z517,Z4220,Z7582,Z517⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5299,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2401,Z5842,Z2401,Z2401⟩,⟨Z2999,Z6860,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z851 65),Z4499,Z7809,(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R Z5407 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3245,(R Z6998 u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5082 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2053 u39 39),(R Z5508 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2717,Z6402,Z2717,Z2717⟩,⟨Z3568,Z7244,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z225,Z3858,(R (R Z7452 u64 64) u94 94),Z225⟩,⟨(R Z1311 u10 10),(R Z5208 u91 91),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2274,Z5789,Z2274,Z2274⟩,⟨Z2900,(R Z6697 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z4284 u90 90),Z7641,(R (R Z651 u73 73) u79 79)⟩,⟨(R u106 Z1743 106),(R (R Z5318 u90 90) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u103 Z2438 103),Z5859,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 Z3039 121),Z6904,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z4636,Z7838,(R (R Z916 u66 66) u90 90)⟩,⟨Z1946,(R Z5427 u91 91),Z1946,Z1946⟩,⟨Z2610,Z6222,Z2610,Z2610⟩,⟨Z3304,(R Z7036 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z1105,(R Z5101 u91 91),Z1105,Z1105⟩,⟨Z2072,Z5558,Z2072,Z2072⟩,⟨(R u117 Z2742 117),Z6462,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3635,Z7280,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,Z7303,(R u65 Z33 65)⟩,⟨Z1158,Z5160,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5578,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u53 Z2763 53),(R Z6541 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z7488 u64 64),(R Z328 u79 79)⟩,⟨Z1472,Z5234,Z1472,Z1472⟩,⟨Z2346,Z5813,Z2346,Z2346⟩,⟨(R u121 Z2930 121),Z6764,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4360 u91 91),Z7708,(R u15 Z714 15)⟩,⟨Z1805,(R Z5356 u90 90),Z1805,Z1805⟩,⟨Z2481,Z5982,Z2481,Z2481⟩,⟨Z3100,(R Z6931 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z980 4),Z4699,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2007 103),(R Z5480 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2673,Z6302,Z2673,Z2673⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R Z7394 u64 64),(R u4 Z152 4)⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨Z2217,Z5679,Z2217,Z2217⟩,⟨(R u53 Z2817 53),Z6606,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4172,Z7558,(R u68 Z371 68)⟩,⟨(R u31 (R u15 Z1569 15) 31),Z5285,(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨(R u78 Z2383 78),Z5830,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4412,(R Z7756 u94 94),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1853 68),(R Z5395 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2499,Z6050,Z2499,Z2499⟩,⟨(R Z3181 u64 64),(R Z6961 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),Z5065,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2028 103),(R Z5496 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2701,Z6354,Z2701,Z2701⟩,⟨Z3498,Z7225,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,Z7429,(R u1 Z180 1)⟩,⟨Z1231,(R (R Z5193 u90 90) u91 91),Z1231,Z1231⟩,⟨Z2249,Z5696,Z2249,Z2249⟩,⟨Z2878,Z6664,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),Z4236,(R Z7593 u94 94),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),Z5303,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z5846,Z2407,Z2407⟩,⟨(R u57 Z3003 57),Z6872,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z875,Z4512,Z7819,Z875⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5412 u90 90),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2560,Z6178,Z2560,Z2560⟩,⟨(R Z3261 u95 95),Z7022,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1070,(R Z5086 u90 90),Z1070,Z1070⟩,⟨(R u103 Z2057 103),Z5526,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3586,(R Z7251 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3862,Z7466,(R Z253 u14 14)⟩,⟨(R u31 Z1346 31),(R Z5215 u91 91),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R u106 Z2282 106),Z5793,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2904,Z6704,Z2904,Z2904⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z4304 u90 90),(R Z7649 u94 94),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1750,(R (R Z5323 u90 90) u91 91),Z1750,Z1750⟩,⟨(R Z2450 u79 79),Z5863,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩,⟨⟨Z930,Z4647,(R Z7842 u64 64),Z930⟩,⟨Z1954,(R Z5445 u91 91),Z1954,Z1954⟩,⟨Z2634,Z6234,Z2634,Z2634⟩,⟨(R u96 Z3309 96),Z7180,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R Z1123 u94 94),Z5108,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z5562,Z2083,Z2083⟩,⟨(R u117 Z2747 117),Z6478,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R Z7289 u64 64),(R u1 Z7 1)⟩,⟨(R Z1128 u94 94),Z5114,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5567,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2752 117),(R Z6492 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3874,Z7476,(R u78 Z268 78)⟩,⟨Z1365,(R Z5220 u91 91),Z1365,Z1365⟩,⟨Z2316,Z5799,Z2316,Z2316⟩,⟨Z2909,(R Z6712 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z693 78),(R Z4336 u91 91),(R Z7677 u64 64),(R u78 Z693 78)⟩,⟨Z1773,(R Z5331 u90 90),Z1773,Z1773⟩,⟨Z2459,Z5868,Z2459,Z2459⟩,⟨Z3084,Z6915,Z3084,Z3084⟩⟩,⟨⟨Z950,Z4656,(R Z7847 u64 64),Z950⟩,⟨Z1966,(R Z5450 u91 91),Z1966,Z1966⟩,⟨Z2659,(R Z6254 u94 94),Z2659,Z2659⟩,⟨Z3331,Z7185,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7343 u94 94),Z88⟩,⟨(R Z1177 u95 95),Z5165,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,Z5583,Z2189,Z2189⟩,⟨(R u117 Z2784 117),(R Z6550 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4128 u90 90),(R Z7511 u64 64),(R u4 Z341 4)⟩,⟨(R Z1498 u94 94),Z5254,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2356,Z5818,Z2356,Z2356⟩,⟨(R u121 Z2935 121),Z6787,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4376,(R Z7722 u64 64),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u4 Z1825 4),(R Z5361 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2487,Z6002,Z2487,Z2487⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6936 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z989 4),Z4716,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2013 103),(R Z5485 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2679,Z6322,Z2679,Z2679⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,Z7407,(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),Z5181,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,Z5685,Z2224,Z2224⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6630,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4183,Z7567,(R u68 Z379 68)⟩,⟨(R (R u31 Z1575 31) u32 32),Z5290,(R (R u31 Z1575 31) u32 32),(R (R u31 Z1575 31) u32 32)⟩,⟨Z2388,Z5835,Z2388,Z2388⟩,⟨(R u57 Z2955 57),Z6833,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z811,Z4480,(R (R Z7762 u64 64) u94 94),Z811⟩,⟨(R u68 Z1862 68),(R Z5400 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2504,Z6070,Z2504,Z2504⟩,⟨(R Z3206 u94 94),Z6978,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u53 Z1036 53),Z5071,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2044,(R Z5501 u91 91),Z2044,Z2044⟩,⟨Z2707,Z6374,Z2707,Z2707⟩,⟨Z3531,Z7234,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3830,Z7438,(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R Z5201 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),Z5701,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z2885 u64 64),Z6680,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z599,Z4248,(R Z7626 u64 64),Z599⟩,⟨Z1706,Z5308,Z1706,Z1706⟩,⟨(R u15 Z2417 15),Z5851,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 Z3014 57),Z6878,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,Z4608,(R Z7831 u64 64),Z888⟩,⟨Z1928,(R Z5417 u90 90),Z1928,Z1928⟩,⟨Z2598,(R Z6194 u94 94),Z2598,Z2598⟩,⟨Z3296,Z7028,Z3296,Z3296⟩⟩,⟨⟨Z1090,(R Z5094 u91 91),Z1090,Z1090⟩,⟨(R u103 Z2062 103),Z5531,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2735 53),Z6440,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R (R Z7256 u64 64) u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,Z7294,(R u1 Z14 1)⟩,⟨Z1132,Z5134,Z1132,Z1132⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5571,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u53 Z2756 53),Z6514,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u66 66),Z3878,Z7480,(R Z277 u66 66)⟩,⟨Z1410,Z5227,Z1410,Z1410⟩,⟨Z2321,Z5803,Z2321,Z2321⟩,⟨(R u57 Z2917 57),(R Z6721 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4347 u91 91),Z7682,(R u15 Z707 15)⟩,⟨Z1789,(R Z5335 u90 90),Z1789,Z1789⟩,⟨Z2467,Z5872,Z2467,Z2467⟩,⟨Z3091,(R Z6922 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z967 u91 91),Z4668,(R Z7851 u64 64),(R Z967 u91 91)⟩,⟨Z1971,(R Z5473 u91 91),Z1971,Z1971⟩,⟨Z2663,Z6274,Z2663,Z2663⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R Z7359 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1181 u95 95),Z5169,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨(R u117 Z2788 117),(R Z6558 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4156,Z7520,(R u4 Z351 4)⟩,⟨Z1518,Z5277,Z1518,Z1518⟩,⟨Z2376,Z5822,Z2376,Z2376⟩,⟨(R u121 Z2939 121),Z6791,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4392,(R Z7731 u64 64),(R u15 Z723 15)⟩,⟨(R u4 Z1833 4),(R Z5386 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,Z6018,Z2491,Z2491⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6941,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z1004 68),Z4728,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2021 103),(R Z5489 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2692,Z6332,Z2692,Z2692⟩,⟨Z3460,Z7213,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,Z7412,(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),Z5186,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2238,Z5689,Z2238,Z2238⟩,⟨(R u117 Z2845 117),Z6646,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4196 u91 91),(R Z7577 u64 64),(R u15 Z500 15)⟩,⟨(R u96 Z1652 96),Z5296,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5839,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u121 Z2977 121),(R Z6845 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4491,(R Z7802 u64 64),(R u65 Z843 65)⟩,⟨Z1871,(R Z5404 u90 90),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6086,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5079 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2050,(R Z5505 u91 91),Z2050,Z2050⟩,⟨Z2714,Z6390,Z2714,Z2714⟩,⟨Z3550,(R Z7238 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3837,(R Z7449 u94 94),(R u65 Z214 65)⟩,⟨Z1293,(R Z5205 u90 90),Z1293,Z1293⟩,⟨(R u106 Z2270 106),Z5705,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2897,Z6690,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z633 78),(R Z4268 u90 90),(R Z7632 u64 64),(R u78 Z633 78)⟩,⟨(R Z1736 u42 42),Z5312,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u103 Z2432 103),Z5856,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 Z3028 121),Z6901,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z913 u66 66),Z4624,Z7835,(R Z913 u66 66)⟩,⟨Z1939,(R Z5424 u91 91),Z1939,Z1939⟩,⟨Z2607,Z6212,Z2607,Z2607⟩,⟨(R u96 Z3300 96),(R Z7033 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z1100,(R Z5098 u91 91),Z1100,Z1100⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u117 Z2739 117),Z6450,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,Z7299,(R u65 Z26 65)⟩,⟨Z1141,Z5157,Z1141,Z1141⟩,⟨(R u106 Z2174 106),Z5575,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2760 53),(R Z6530 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3882,Z7484,(R Z304 u39 39)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z5231,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2342,Z5810,Z2342,Z2342⟩,⟨(R u57 Z2926 57),Z6749,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z4356 u91 91),(R Z7691 u94 94),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u103 Z1797 103),(R Z5339 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2477 u64 64),Z5970,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3097,Z6928,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z973 4),Z4684,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R Z5477 u91 91),Z1975,Z1975⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,(R Z7387 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨Z2212,Z5676,Z2212,Z2212⟩,⟨(R u53 Z2807 53),(R (R Z6565 u64 64) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4164,(R Z7529 u94 94),(R u68 Z365 68)⟩,⟨(R u31 Z1566 31),Z5282,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u106 Z2380 106),Z5827,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 Z2944 121),Z6801,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4403,(R Z7746 u94 94),Z758⟩,⟨(R u4 Z1838 4),(R Z5390 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2496,Z6038,Z2496,Z2496⟩,⟨Z3158,(R Z6945 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1012 68),Z5059,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2025 103),(R Z5493 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2698,Z6342,Z2698,Z2698⟩,⟨Z3489,Z7221,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3803,(R Z7424 u94 94),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u96 Z1223 96),Z5190,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z5693,Z2242,Z2242⟩,⟨Z2859,Z6658,Z2859,Z2859⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z4224,Z7584,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5300,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2402,Z5843,Z2402,Z2402⟩,⟨(R u57 Z3000 57),(R Z6862 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4500,Z7812,(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),(R Z5408 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6170,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3258,(R Z6999 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5083 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2054 u39 39),Z5523,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2718,Z6406,Z2718,Z2718⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z228,Z3859,Z7462,Z228⟩,⟨(R Z1312 u10 10),(R Z5210 u91 91),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨Z2901,(R Z6698 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z4287 u90 90),(R Z7642 u64 64),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1744,(R (R Z5319 u90 90) u91 91),Z1744,Z1744⟩,⟨Z2439,Z5860,Z2439,Z2439⟩,⟨(R Z3050 u91 91),Z6905,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z917,Z4640,(R Z7839 u64 64),Z917⟩,⟨Z1948,(R Z5428 u91 91),Z1948,Z1948⟩,⟨Z2611,Z6224,Z2611,Z2611⟩,⟨(R u96 Z3305 96),Z7173,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z2073,Z5559,Z2073,Z2073⟩,⟨(R u117 Z2743 117),Z6466,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3637,Z7281,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3725,Z7304,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1161,Z5161,Z1161,Z1161⟩,⟨(R u106 Z2179 106),Z5579,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2780 117),(R Z6542 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,Z3926,Z7501,Z334⟩,⟨Z1490,Z5249,Z1490,Z1490⟩,⟨Z2347,Z5814,Z2347,Z2347⟩,⟨(R u121 Z2931 121),Z6779,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R Z4361 u91 91),Z7710,(R u31 (R u15 Z715 15) 31)⟩,⟨(R u103 Z1808 103),(R Z5357 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2483,Z5986,Z2483,Z2483⟩,⟨Z3101,Z6932,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z982 4),Z4700,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2008 103),(R Z5481 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2674,Z6306,Z2674,Z2674⟩,⟨Z3378,Z7198,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R Z7396 u64 64),(R u4 Z153 4)⟩,⟨Z1198,Z5177,Z1198,Z1198⟩,⟨Z2220,Z5681,Z2220,Z2220⟩,⟨(R u53 Z2819 53),Z6614,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4175,Z7561,(R u68 Z372 68)⟩,⟨(R u31 (R u15 Z1570 15) 31),Z5286,(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨(R u78 Z2384 78),Z5831,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z2948 57),Z6824,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4416,(R Z7757 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1854 68),(R Z5396 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2500,Z6054,Z2500,Z2500⟩,⟨(R Z3182 u64 64),Z6967,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1018,Z5066,Z1018,Z1018⟩,⟨(R u103 Z2029 103),(R Z5497 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2703,Z6358,Z2703,Z2703⟩,⟨Z3500,(R Z7226 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3826,Z7430,(R u1 Z182 1)⟩,⟨Z1235,(R Z5194 u90 90),Z1235,Z1235⟩,⟨Z2252,Z5697,Z2252,Z2252⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4240,(R Z7617 u64 64),(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),Z5304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2408 15),Z5847,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 Z3010 57),(R Z6873 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,Z4592,Z7821,Z879⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5413 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2576,Z6182,Z2576,Z2576⟩,⟨(R Z3263 u95 95),Z7023,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1076,(R Z5087 u90 90),Z1076,Z1076⟩,⟨(R u103 Z2058 103),Z5527,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2726 53),Z6422,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3589,(R Z7252 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3863,Z7471,(R Z254 u14 14)⟩,⟨(R u31 Z1347 31),(R Z5216 u91 91),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2285,Z5794,Z2285,Z2285⟩,⟨Z2905,(R Z6706 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R Z4308 u90 90),(R (R Z7651 u64 64) u94 94),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u106 Z1752 106),(R (R Z5324 u90 90) u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨(R Z3073 u64 64),Z6911,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z935,Z4648,Z7843,Z935⟩,⟨Z1961,(R Z5446 u91 91),Z1961,Z1961⟩,⟨Z2635,Z6238,Z2635,Z2635⟩,⟨(R u96 Z3310 96),Z7181,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R Z1124 u94 94),Z5110,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5563,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),Z6482,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3644,Z7285,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7290,(R u1 Z8 1)⟩,⟨Z1129,Z5130,Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z5568,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2753,(R Z6493 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),Z3875,Z7477,(R u78 Z269 78)⟩,⟨Z1394,(R Z5221 u91 91),Z1394,Z1394⟩,⟨Z2318,Z5800,Z2318,Z2318⟩,⟨Z2910,Z6714,Z2910,Z2910⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z4340 u91 91),Z7678,(R u78 (R u74 Z696 74) 78)⟩,⟨Z1779,(R Z5332 u90 90),Z1779,Z1779⟩,⟨Z2461,Z5869,Z2461,Z2461⟩,⟨Z3085,(R Z6916 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z956,Z4659,(R Z7848 u64 64),Z956⟩,⟨Z1967,(R Z5451 u91 91),Z1967,Z1967⟩,⟨Z2660,Z6262,Z2660,Z2660⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,Z7351,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,Z5166,Z1178,Z1178⟩,⟨Z2191,Z5584,Z2191,Z2191⟩,⟨(R u117 Z2785 117),(R Z6553 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4135,(R Z7512 u94 94),(R u4 Z345 4)⟩,⟨Z1505,Z5255,Z1505,Z1505⟩,⟨Z2362,Z5819,Z2362,Z2362⟩,⟨(R u121 Z2936 121),Z6788,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4385,Z7727,(R u15 Z720 15)⟩,⟨(R u4 Z1827 4),(R Z5362 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2488,Z6006,Z2488,Z2488⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6938,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2014 103),(R Z5486 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2683,Z6326,Z2683,Z2683⟩,⟨Z3388,Z7210,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,Z7408,(R u4 Z158 4)⟩,⟨(R u96 Z1210 96),Z5182,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2233,Z5686,Z2233,Z2233⟩,⟨(R u117 Z2836 117),Z6634,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z384,Z4184,(R Z7568 u94 94),Z384⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2389 78),Z5836,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z2973 121),Z6835,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4484,(R Z7763 u94 94),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),(R Z5401 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2505,Z6074,Z2505,Z2505⟩,⟨(R Z3207 u94 94),(R Z6981 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u53 Z1038 53),Z5072,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2045,(R Z5502 u91 91),Z2045,Z2045⟩,⟨Z2709,Z6378,Z2709,Z2709⟩,⟨Z3534,Z7235,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3832,Z7442,(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z5202 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z5702,Z2267,Z2267⟩,⟨Z2891,Z6682,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z612 15),Z4249,Z7627,(R u15 Z612 15)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u15 Z2420 15),Z5852,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 Z3015 57),(R Z6880 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z897,Z4612,(R Z7832 u64 64),Z897⟩,⟨Z1931,(R Z5419 u91 91),Z1931,Z1931⟩,⟨Z2599,Z6202,Z2599,Z2599⟩,⟨(R u96 Z3297 96),Z7029,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z1093,(R Z5095 u91 91),Z1093,Z1093⟩,⟨(R u103 Z2064 103),Z5551,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3603,Z7268,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,Z7295,(R u1 Z16 1)⟩,⟨(R u31 Z1134 31),Z5135,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5572,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u53 Z2757 53),Z6518,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z3879,Z7481,Z281⟩,⟨(R Z1415 u32 32),Z5228,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2325,Z5806,Z2325,Z2325⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z4352 u91 91),(R Z7684 u64 64),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u103 Z1792 103),(R Z5336 u90 90),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2469,Z5954,Z2469,Z2469⟩,⟨Z3093,Z6925,Z3093,Z3093⟩⟩,⟨⟨(R Z968 u91 91),Z4672,(R Z7852 u64 64),(R Z968 u91 91)⟩,⟨Z1972,(R Z5474 u91 91),Z1972,Z1972⟩,⟨Z2665,Z6278,Z2665,Z2665⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,(R Z7360 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,Z5170,Z1182,Z1182⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨(R u117 Z2789 117),(R Z6560 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4159,(R Z7525 u94 94),(R u4 Z352 4)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5278,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2377,Z5823,Z2377,Z2377⟩,⟨(R u121 Z2941 121),(R Z6792 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4396,(R Z7732 u64 64),(R u31 (R u15 Z724 15) 31)⟩,⟨(R u4 Z1834 4),(R Z5387 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2492,Z6022,Z2492,Z2492⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6942,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2022 103),(R Z5490 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2693,Z6334,Z2693,Z2693⟩,⟨Z3470,Z7215,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3795,Z7421,(R u68 Z169 68)⟩,⟨(R u96 Z1217 96),Z5187,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2239,Z5690,Z2239,Z2239⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6650 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4200,(R Z7578 u94 94),(R u15 Z506 15)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5297,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5840,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6846 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4492,Z7805,(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),(R Z5405 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6090,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3232 u64 64),(R Z6996 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5080 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2051 u39 39),(R Z5506 u91 91),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2715,Z6394,Z2715,Z2715⟩,⟨Z3563,Z7242,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3840,(R Z7450 u94 94),(R u65 Z218 65)⟩,⟨Z1299,(R Z5206 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2271 106),Z5706,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2898,Z6692,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z634 78),(R Z4280 u90 90),(R Z7633 u94 94),(R u78 Z634 78)⟩,⟨(R Z1738 u42 42),(R (R Z5313 u90 90) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2433,Z5857,Z2433,Z2433⟩,⟨(R u121 Z3036 121),Z6902,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4628,(R Z7836 u64 64),(R (R Z914 u66 66) u90 90)⟩,⟨Z1942,(R Z5425 u91 91),Z1942,Z1942⟩,⟨Z2608,Z6214,Z2608,Z2608⟩,⟨Z3301,Z7034,Z3301,Z3301⟩⟩,⟨⟨Z1101,(R Z5099 u91 91),Z1101,Z1101⟩,⟨Z2070,Z5556,Z2070,Z2070⟩,⟨(R u117 Z2740 117),(R Z6453 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3632,(R Z7277 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7300,(R u65 Z29 65)⟩,⟨(R u31 Z1146 31),Z5158,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5576,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u53 Z2761 53),(R Z6537 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3883,(R Z7485 u64 64),(R u103 Z317 103)⟩,⟨Z1447,Z5232,Z1447,Z1447⟩,⟨Z2344,Z5811,Z2344,Z2344⟩,⟨(R u57 Z2928 57),Z6761,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4357 u91 91),(R Z7694 u94 94),(R u15 Z712 15)⟩,⟨(R u103 Z1802 103),(R Z5354 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2478 u64 64),Z5974,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3098,Z6929,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z976 4),Z4688,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,(R Z5478 u91 91),Z1976,Z1976⟩,⟨Z2671,Z6294,Z2671,Z2671⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3761,Z7389,(R u4 Z144 4)⟩,⟨Z1189,Z5174,Z1189,Z1189⟩,⟨Z2215,Z5677,Z2215,Z2215⟩,⟨(R u53 Z2808 53),(R (R Z6566 u64 64) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4167,(R (R Z7530 u64 64) u94 94),(R u68 Z366 68)⟩,⟨(R u31 (R u15 Z1567 15) 31),Z5283,(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5828,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 Z2945 121),Z6803,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4404,(R Z7754 u94 94),(R u15 Z765 15)⟩,⟨(R u68 Z1848 68),(R Z5393 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2497,Z6042,Z2497,Z2497⟩,⟨(R Z3179 u64 64),(R Z6949 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),Z5061,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2026 103),(R Z5494 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2699,(R Z6346 u64 64),Z2699,Z2699⟩,⟨Z3491,Z7223,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3806,Z7426,Z175⟩,⟨(R u96 Z1226 96),Z5191,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2247,Z5694,Z2247,Z2247⟩,⟨Z2866,Z6660,Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4228,Z7586,(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5301,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2404,Z5844,Z2404,Z2404⟩,⟨(R u57 Z3001 57),(R Z6868 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,Z4504,(R Z7814 u64 64),Z859⟩,⟨(R u117 Z1907 117),(R Z5409 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6174,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3259 u95 95),(R (R Z7000 u64 64) u94 94),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5084 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2055 u39 39),Z5524,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2721 53),(R Z6409 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3583,Z7246,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3860,Z7464,(R Z249 u14 14)⟩,⟨(R Z1313 u10 10),(R Z5213 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 Z2279 106),Z5791,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2902,(R Z6700 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z680 78),(R Z4288 u90 90),(R Z7646 u94 94),(R u78 Z680 78)⟩,⟨(R u106 Z1746 106),(R (R Z5320 u90 90) u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u103 Z2441 103),Z5861,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3052,Z6906,Z3052,Z3052⟩⟩,⟨⟨Z924,Z4644,Z7840,Z924⟩,⟨Z1949,(R Z5429 u91 91),Z1949,Z1949⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,⟨(R u96 Z3306 96),Z7176,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z1115,Z5106,Z1115,Z1115⟩,⟨Z2076,Z5560,Z2076,Z2076⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3639,(R Z7282 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7305,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,Z5162,Z1165,Z1165⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5580,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u117 Z2781 117),(R Z6545 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3938,Z7507,(R u4 Z335 4)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5250,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2348,Z5815,Z2348,Z2348⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4363 u91 91),(R Z7717 u64 64),(R u15 Z716 15)⟩,⟨Z1815,(R Z5358 u90 90),Z1815,Z1815⟩,⟨Z2484,(R Z5989 u94 94),Z2484,Z2484⟩,⟨Z3102,Z6933,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z984 4),Z4704,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2010 103),(R Z5482 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2675,(R Z6309 u94 94),Z2675,Z2675⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R Z7397 u64 64),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),Z5178,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z5682,Z2221,Z2221⟩,⟨(R u53 Z2821 53),Z6618,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4176,Z7562,(R u68 Z373 68)⟩,⟨(R u31 Z1571 31),Z5287,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u106 Z2385 106),Z5832,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u57 Z2950 57),Z6826,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4417,(R (R Z7758 u64 64) u94 94),(R u78 Z799 78)⟩,⟨(R u68 Z1857 68),(R Z5397 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2501,Z6058,Z2501,Z2501⟩,⟨Z3183,(R Z6970 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z2030,(R Z5498 u91 91),Z2030,Z2030⟩,⟨Z2704,(R Z6361 u94 94),Z2704,Z2704⟩,⟨Z3503,(R Z7228 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3827,Z7431,(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R Z5196 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5698,Z2259,Z2259⟩,⟨(R Z2881 u64 64),(R Z6670 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4244,Z7619,(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2411 15),Z5848,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 Z3011 57),Z6874,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,Z4596,(R Z7826 u64 64),Z882⟩,⟨(R u117 Z1914 117),(R Z5414 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2581,Z6186,Z2581,Z2581⟩,⟨Z3293,Z7024,Z3293,Z3293⟩⟩,⟨⟨Z1079,(R Z5088 u91 91),Z1079,Z1079⟩,⟨(R u103 Z2059 103),Z5528,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2728 53),Z6426,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3593,(R Z7253 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3866,(R Z7473 u64 64),(R u78 Z262 78)⟩,⟨Z1349,(R Z5217 u91 91),Z1349,Z1349⟩,⟨(R Z2293 u76 76),Z5795,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2906,(R Z6708 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z687 78),(R Z4312 u90 90),(R Z7672 u64 64),(R u78 Z687 78)⟩,⟨(R u106 Z1755 106),(R (R Z5325 u90 90) u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2455,Z5865,Z2455,Z2455⟩,⟨(R Z3074 u64 64),Z6912,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z938,Z4651,Z7844,Z938⟩,⟨Z1962,(R Z5447 u91 91),Z1962,Z1962⟩,⟨Z2639,Z6242,Z2639,Z2639⟩,⟨Z3311,Z7182,Z3311,Z3311⟩⟩,⟨⟨Z1125,Z5111,Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z5564,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2749 117),Z6484,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3647,(R Z7286 u64 64),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3677,(R Z7291 u64 64),(R u1 Z10 1)⟩,⟨Z1130,Z5131,Z1130,Z1130⟩,⟨(R u121 Z2123 121),Z5569,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2754 53),Z6502,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,Z3876,(R Z7478 u64 64),Z270⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨Z2319,Z5801,Z2319,Z2319⟩,⟨Z2911,Z6716,Z2911,Z2911⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4344 u91 91),Z7679,(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1787 u39 39),(R Z5333 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2463,Z5870,Z2463,Z2463⟩,⟨Z3086,Z6917,Z3086,Z3086⟩⟩,⟨⟨(R Z964 u91 91),Z4660,Z7849,(R Z964 u91 91)⟩,⟨Z1969,(R Z5452 u91 91),Z1969,Z1969⟩,⟨Z2661,Z6266,Z2661,Z2661⟩,⟨Z3341,(R Z7187 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R Z7356 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1179 u95 95),Z5167,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2194,Z5585,Z2194,Z2194⟩,⟨(R u117 Z2786 117),(R Z6554 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4143,Z7516,(R u4 Z346 4)⟩,⟨Z1507,Z5256,Z1507,Z1507⟩,⟨(R (R Z2374 u14 14) u42 42),Z5820,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u121 Z2937 121),Z6789,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4387,Z7728,(R u31 (R u15 Z721 15) 31)⟩,⟨(R u4 Z1828 4),(R Z5382 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,Z6010,Z2489,Z2489⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6939,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4720,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2016 103),(R Z5487 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2684,Z6328,Z2684,Z2684⟩,⟨Z3422,Z7211,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,Z7409,(R u68 Z160 68)⟩,⟨Z1212,Z5183,Z1212,Z1212⟩,⟨Z2236,Z5687,Z2236,Z2236⟩,⟨(R u117 Z2843 117),Z6638,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4187,Z7574,(R u1 Z398 1)⟩,⟨(R u96 Z1650 96),Z5293,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u78 Z2390 78),Z5837,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 Z2974 121),(R Z6842 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4487,(R Z7764 u94 94),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z5402 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2506,Z6078,Z2506,Z2506⟩,⟨(R Z3208 u94 94),(R Z6982 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u53 Z1039 53),(R (R Z5073 u90 90) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2046,(R Z5503 u91 91),Z2046,Z2046⟩,⟨Z2710,Z6382,Z2710,Z2710⟩,⟨Z3546,Z7236,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3833,(R Z7447 u94 94),(R u65 Z212 65)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5203 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R Z2268 u42 42),Z5703,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2893,(R Z6686 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z614 15),Z4252,(R Z7629 u64 64),(R u15 Z614 15)⟩,⟨Z1724,Z5310,Z1724,Z1724⟩,⟨Z2428,Z5854,Z2428,Z2428⟩,⟨(R u121 Z3026 121),(R Z6882 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z903,Z4616,Z7833,Z903⟩,⟨Z1935,(R Z5422 u91 91),Z1935,Z1935⟩,⟨Z2602,Z6206,Z2602,Z2602⟩,⟨Z3298,(R Z7030 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1098,(R Z5096 u91 91),Z1098,Z1098⟩,⟨(R u103 Z2065 103),Z5552,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2737 117),(R Z6446 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3609,Z7269,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7296,(R u1 Z18 1)⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5573,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u53 Z2758 53),Z6524,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3880,(R Z7482 u64 64),(R u15 Z289 15)⟩,⟨(R Z1419 u32 32),Z5229,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2334,Z5807,Z2334,Z2334⟩,⟨(R u57 Z2921 57),(R Z6730 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4353 u91 91),(R Z7686 u64 64),(R u15 Z709 15)⟩,⟨Z1793,(R Z5337 u90 90),Z1793,Z1793⟩,⟨Z2472,Z5962,Z2472,Z2472⟩,⟨Z3095,Z6926,Z3095,Z3095⟩⟩,⟨⟨(R Z969 u91 91),Z4676,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1973,(R Z5475 u91 91),Z1973,Z1973⟩,⟨Z2666,Z6282,Z2666,Z2666⟩,⟨Z3355,Z7191,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R (R Z7361 u64 64) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1183,Z5171,Z1183,Z1183⟩,⟨Z2207,Z5674,Z2207,Z2207⟩,⟨Z2805,(R Z6561 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z353 4),Z4160,(R Z7526 u94 94),(R u4 Z353 4)⟩,⟨(R u31 Z1564 31),Z5280,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u78 Z2378 78),Z5824,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z2942 121),Z6798,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z4400,(R Z7742 u94 94),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u4 Z1836 4),(R Z5388 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2494,(R Z6026 u64 64),Z2494,Z2494⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6943,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5057 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2023 103),(R Z5491 u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2694,Z6338,Z2694,Z2694⟩,⟨Z3471,Z7216,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R Z7422 u64 64),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),Z5188,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2240,Z5691,Z2240,Z2240⟩,⟨(R u117 Z2847 117),Z6654,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4208,Z7581,(R u15 Z512 15)⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z5298,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨(R u78 Z2394 78),Z5841,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6847 u64 64) u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4496,(R Z7807 u64 64),(R u65 Z849 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5406 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6094,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3243,(R Z6997 u94 94),Z3243,Z3243⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5081 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2052 u39 39),(R Z5507 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2716,(R Z6398 u64 64),Z2716,Z2716⟩,⟨Z3566,Z7243,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3854,(R Z7451 u94 94),(R u65 Z219 65)⟩,⟨Z1310,(R Z5207 u90 90),Z1310,Z1310⟩,⟨Z2273,Z5707,Z2273,Z2273⟩,⟨Z2899,Z6694,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z635 78),(R Z4281 u90 90),Z7637,(R u78 Z635 78)⟩,⟨(R u106 Z1740 106),(R (R Z5315 u90 90) u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u103 Z2435 103),Z5858,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 Z3037 121),Z6903,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4632,Z7837,(R (R Z915 u66 66) u90 90)⟩,⟨Z1945,(R Z5426 u91 91),Z1945,Z1945⟩,⟨Z2609,Z6218,Z2609,Z2609⟩,⟨(R u96 Z3303 96),(R Z7035 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z1103,(R Z5100 u91 91),Z1103,Z1103⟩,⟨Z2071,Z5557,Z2071,Z2071⟩,⟨(R u117 Z2741 117),(R Z6454 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,Z7279,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,Z7301,(R u65 Z30 65)⟩,⟨Z1156,Z5159,Z1156,Z1156⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5577,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u53 Z2762 53),(R Z6538 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3884,(R Z7487 u64 64),(R u103 Z323 103)⟩,⟨(R u31 Z1450 31),Z5233,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2345,Z5812,Z2345,Z2345⟩,⟨(R u57 Z2929 57),(R Z6763 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z4359 u91 91),Z7706,(R u31 (R u15 Z713 15) 31)⟩,⟨(R u103 Z1803 103),(R Z5355 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2479 u64 64),Z5978,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3099,Z6930,Z3099,Z3099⟩⟩,⟨⟨(R u4 Z978 4),Z4692,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2005 103),(R Z5479 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2672,Z6298,Z2672,Z2672⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3762,Z7392,(R u4 Z146 4)⟩,⟨Z1192,Z5175,Z1192,Z1192⟩,⟨Z2216,Z5678,Z2216,Z2216⟩,⟨(R u53 Z2810 53),Z6602,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4171,Z7555,(R u68 Z367 68)⟩,⟨(R u31 Z1568 31),Z5284,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2382,Z5829,Z2382,Z2382⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z767 15),Z4408,(R Z7755 u94 94),(R u15 Z767 15)⟩,⟨(R u68 Z1851 68),(R Z5394 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2498,Z6046,Z2498,Z2498⟩,⟨(R Z3180 u64 64),Z6957,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),Z5064,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2027 103),(R Z5495 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2700,Z6350,Z2700,Z2700⟩,⟨Z3495,Z7224,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3808,Z7428,(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),Z5192,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z5695,Z2248,Z2248⟩,⟨Z2869,Z6662,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z551 4),Z4232,(R Z7587 u64 64),(R u4 Z551 4)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5302,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u15 Z2405 15),Z5845,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 Z3002 57),Z6871,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,Z4508,(R Z7816 u64 64),Z864⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5411 u90 90),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6176,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3260 u95 95),Z7010,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5085 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z5525,Z2056,Z2056⟩,⟨(R u53 Z2724 53),(R Z6410 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,(R Z7247 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3861,Z7465,(R Z250 u14 14)⟩,⟨Z1343,(R Z5214 u91 91),Z1343,Z1343⟩,⟨(R u106 Z2280 106),Z5792,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2903,Z6702,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z682 78),(R Z4300 u90 90),(R Z7647 u94 94),(R u78 Z682 78)⟩,⟨(R u106 Z1749 106),(R (R Z5321 u90 90) u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2444 103),Z5862,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3068,(R Z6907 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z926,Z4645,(R Z7841 u64 64),Z926⟩,⟨Z1950,(R Z5430 u91 91),Z1950,Z1950⟩,⟨Z2623,(R Z6230 u64 64),Z2623,Z2623⟩,⟨(R u96 Z3308 96),(R Z7178 u94 94),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z1118,Z5107,Z1118,Z1118⟩,⟨Z2082,Z5561,Z2082,Z2082⟩,⟨(R u117 Z2745 117),Z6474,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3641,Z7283,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R Z7306 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1167,Z5163,Z1167,Z1167⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5581,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u117 Z2782 117),(R Z6546 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3970,Z7509,(R u4 Z339 4)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5251,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2350,Z5816,Z2350,Z2350⟩,⟨(R u121 Z2933 121),(R Z6783 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z4364 u91 91),Z7719,(R u31 (R u15 Z717 15) 31)⟩,⟨Z1818,(R Z5359 u90 90),Z1818,Z1818⟩,⟨Z2485,(R Z5990 u94 94),Z2485,Z2485⟩,⟨Z3103,Z6934,Z3103,Z3103⟩⟩,⟨⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2011 103),(R Z5483 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2677,(R Z6310 u94 94),Z2677,Z2677⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R Z7401 u94 94),(R u4 Z155 4)⟩,⟨Z1205,Z5179,Z1205,Z1205⟩,⟨Z2222,Z5683,Z2222,Z2222⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4179,(R Z7563 u64 64),(R u68 Z377 68)⟩,⟨(R u31 (R u15 Z1572 15) 31),Z5288,(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨(R u106 Z2386 106),Z5833,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u57 Z2951 57),(R Z6828 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4419,(R Z7759 u94 94),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1859 68),(R Z5398 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2502,(R Z6061 u94 94),Z2502,Z2502⟩,⟨Z3195,(R Z6972 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u53 Z1027 53),Z5069,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2041,(R Z5499 u91 91),Z2041,Z2041⟩,⟨Z2705,(R Z6362 u94 94),Z2705,Z2705⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3828,Z7432,(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5199 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z5699,Z2261,Z2261⟩,⟨(R Z2883 u64 64),Z6674,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4245,Z7621,(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z5849,Z2413,Z2413⟩,⟨(R u57 Z3012 57),Z6875,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,Z4600,Z7827,Z885⟩,⟨(R u117 Z1917 117),(R Z5415 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2582,Z6190,Z2582,Z2582⟩,⟨(R u96 Z3294 96),(R Z7026 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z1087,(R Z5090 u91 91),Z1087,Z1087⟩,⟨(R u103 Z2060 103),Z5529,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2729 53),Z6430,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3594,(R Z7254 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3868,Z7474,(R u78 Z263 78)⟩,⟨(R u31 Z1352 31),(R Z5218 u91 91),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2295,Z5796,Z2295,Z2295⟩,⟨Z2907,(R Z6709 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z4316 u91 91),Z7674,(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z1761 u66 66),(R (R Z5326 u90 90) u91 91),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2456,Z5866,Z2456,Z2456⟩,⟨(R Z3075 u64 64),Z6913,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z940,Z4652,(R Z7845 u64 64),Z940⟩,⟨Z1963,(R Z5448 u91 91),Z1963,Z1963⟩,⟨Z2649,Z6246,Z2649,Z2649⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨(R Z1126 u94 94),Z5112,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5565,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2750 117),Z6486,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3649,Z7287,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38317 ok38317)
