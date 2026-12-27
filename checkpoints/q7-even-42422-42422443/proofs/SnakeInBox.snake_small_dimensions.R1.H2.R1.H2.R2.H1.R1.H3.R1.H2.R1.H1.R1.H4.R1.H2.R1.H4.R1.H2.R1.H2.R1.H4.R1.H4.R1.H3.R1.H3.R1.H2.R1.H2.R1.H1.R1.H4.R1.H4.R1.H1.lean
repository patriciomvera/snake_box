import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s37752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326223) (lf 8117504244514963456060) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 846761398985261082) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746396616225063072) (lf 7674701296663068655630) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1646745) (lf 3178821) (lf 1646745) (lf 1646745)) (node (lf 130854635831462) (lf 9371972909123995729972) (lf 130854635831462) (lf 130854635831462)) (node (lf 122609573945487) (lf 1022424879364341808) (lf 122609573945487) (lf 122609573945487)) (node (lf 909387) (lf 1153049057888632852) (lf 909387) (lf 909387))) (node (node (lf 10182981044251920580612) (lf 3457393) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1144052857642664014) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 140754334384208) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007219) (lf 7969741125347505913888) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1008906381149601846) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 17181728780) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 122057602236428) (lf 1810651) (lf 1810651)) (node (lf 1007675) (lf 1153024869840420902) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204359) (lf 3277083) (lf 8117504245614475083838) (lf 1204359)) (node (lf 11342766243) (lf 1144013272002838580) (lf 11342766243) (lf 11342766243)) (node (lf 7047028805) (lf 846764697520144416) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 1044957168870948878) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1215980696489771014) (lf 3490127) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959857203) (lf 1144014369366638646) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1044959920468590648) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 7674638250666331865110) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 1144046255204073556) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 792711602964119564) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 8560118000500578123808) (lf 2072821) (lf 2072821))) (node (node (lf 120958896783508) (lf 1080966174210916410) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200551866527) (lf 1130517865209397262) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612375) (lf 972881979022753804) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 7010609521500759752752) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3326247) (lf 999913479773749318) (lf 1613957)) (node (lf 3825606697) (lf 131951999451220) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 140752723378208) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 7010501419716539875348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3211609) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1135020368277913658) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206729) (lf 140750105632828) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 999913476552523798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 119857371734106) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 9371972933313251541088) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210304249880) (lf 747680004065902604) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023639) (lf 1153029267484344352) (lf 2023639) (lf 2023639))) (node (node (lf 122606218076303) (lf 126452897726548) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010400) (lf 1022424877485293588) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332555800657) (lf 1044956066809085964) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249067233) (lf 1153049059767681072) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 335897) (lf 3277113) (lf 1044957173837004888) (lf 335897)) (node (lf 12685025445) (lf 8486322028001467220020) (lf 12685025445) (lf 12685025445)) (node (lf 13960298692) (lf 1022420480646676518) (lf 13960298692) (lf 13960298692)) (node (lf 132506789404901) (lf 1153024868632461332) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1144052856300486714) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 1044959921273897028) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804336) (lf 1153030366593335322) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1270064574753816586) (lf 963869285364187188) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124558541550665754) (lf 124804904730636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 972865486348091404) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443580633) (lf 8560081973902582349860) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805829785) (lf 1080983766396960858) (lf 10805829785) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 846759199962005526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025113761) (lf 6789122473134578204686) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211529) (lf 999917876880801848) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 999917877149237308) (lf 155659)) (node (lf 12148088997) (lf 138553901228134) (lf 12148088997) (lf 12148088997)) (node (lf 7896134315035445444742) (lf 1022431474957811738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811043) (lf 7674737325460087685134) (lf 811043) (lf 811043))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 7600896327959819272246) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 1044959919931719728) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007659) (lf 6789122477532624715798) (lf 1007659) (lf 1007659))) (node (node (lf 12147957909) (lf 3391859) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 1008926169741606996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110882003) (lf 1130531064315183192) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 7231916398394055458848) (lf 2023603) (lf 2023603))) (node (node (lf 14832378011) (lf 1080963975187660854) (lf 14832378011) (lf 14832378011)) (node (lf 16980091061) (lf 1022401787338113038) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 936849882931986444) (lf 2072797) (lf 2072797)) (node (lf 2056379) (lf 999907980068044838) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335435) (lf 3277089) (lf 999917877283455038) (lf 1335435)) (node (lf 12282290339) (lf 1144014371514466358) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1130507970812559392) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 6789077440436839301140) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10671497359) (lf 3260753) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 1135026965079343158) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 1022421581634715708) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 7674674279463350894614) (lf 8523735119) (lf 8523735119))) (node (node (lf 7895918115861830975622) (lf 3506559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 1135030265761759318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 122055320256524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 1153024869437767712) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 138550948454458) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 124809469083662) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 990899676335603724) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 8560145030894435418160) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 319495) (lf 3375413) (lf 1153042464174211142) (lf 319495)) (node (lf 11879653543) (lf 138552827691094) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 1022418281489170468) (lf 1794251) (lf 1794251)) (node (lf 9076870067985174806694) (lf 7674638249566820237332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3342681) (lf 3288604689) (lf 3288604689)) (node (lf 64325524299797) (lf 8486466146488078221370) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948497) (lf 1022424880303865918) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488242360368) (lf 999920073622388758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780631) (lf 126454441500774) (lf 10805780631) (lf 10805780631)) (node (lf 12416639145) (lf 1135033565236215908) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 738675003700232204) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 7969930276531855818784) (lf 17114783927) (lf 17114783927))) (node (node (lf 122608365592727) (lf 16912121863) (lf 122608365592727) (lf 122608365592727)) (node (lf 4765294659) (lf 1022438071625023508) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 7010429358823966933006) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248952545) (lf 7231979461982978293816) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1187975) (lf 3440955) (lf 1153049062720471132) (lf 1187975)) (node (lf 1540272) (lf 8265069185507607035956) (lf 1540272) (lf 1540272)) (node (lf 1695823) (lf 1022425978204897318) (lf 1695823) (lf 1695823)) (node (lf 15638257865) (lf 7969849205141493235732) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 138552290213966) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076869) (lf 1022435875957178438) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 8560262112390119358490) (lf 958515) (lf 958515))) (node (node (lf 10671579275) (lf 1026919680147488820) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 124806381305868) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245001371) (lf 828752495148040204) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248886969) (lf 8560118002699601379364) (lf 17248886969) (lf 17248886969))) (node (node (lf 15100813457) (lf 138553095938138) (lf 15100813457) (lf 15100813457)) (node (lf 13490495683) (lf 1022425977131155478) (lf 13490495683) (lf 13490495683)) (node (lf 123709890961569) (lf 1153009475066789902) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 1044957171689521208) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 140752388063292) (lf 548883)) (node (lf 8412526037914533249156) (lf 138554572144647) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1044959918455324698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 999913476015652878) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3227975) (lf 13624270987) (lf 13624270987)) (node (lf 1450153) (lf 1135009372893036598) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125297862) (lf 140754334122032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056431) (lf 7969714098252183502870) (lf 2056431) (lf 2056431))) (node (node (lf 10256632912558071889926) (lf 3539315) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 138553498271828) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 140754334482524) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 8560081971703559094304) (lf 1859795) (lf 1859795))) (node (node (lf 12684894357) (lf 927843786880041018) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 1022408384407977998) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 140749836845068) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345000124) (lf 1153035864956862502) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597603) (lf 3227941) (lf 140752388079678) (lf 1597603)) (node (lf 1384489) (lf 1080966175754420282) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022431475360464928) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1153006176934510612) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113810124955787) (lf 3490133) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550856883) (lf 9371972910223507357750) (lf 12550856883) (lf 12550856883)) (node (lf 15101206735) (lf 1130512370738184252) (lf 15101206735) (lf 15101206735)) (node (lf 1974511) (lf 8117414151631694954518) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 16912539653) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1135039061854912598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 828743699054886924) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 8117423164328507850784) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606352326807) (lf 1035941173053407310) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228325425) (lf 1022401787740766228) (lf 4228325425) (lf 4228325425)) (node (lf 140202699514015) (lf 140750776483852) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099734106334) (lf 1153030368069730352) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1368199) (lf 3506485) (lf 999917878491414608) (lf 1368199)) (node (lf 12416524453) (lf 1035953269224816740) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022425978070679588) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 7010591491709087449108) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456911) (lf 3473755) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 1135026965347778618) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 140754334236734) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 6493974574551758274586) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416393365) (lf 16912728071) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 1144052859119059044) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191374922) (lf 936833390257324044) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249001689) (lf 8117540257918819696672) (lf 17249001689) (lf 17249001689))) (node (node (lf 8191210140627843104918) (lf 981902375571374166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 140754333892628) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 6124994650483552600078) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195139) (lf 1153025970560024632) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3350935) (lf 1187973) (lf 1187973)) (node (lf 16040468647) (lf 1008905279020630068) (lf 16040468647) (lf 16040468647)) (node (lf 12322920481182758551566) (lf 1130522264866586662) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15638241449) (lf 1153029266679037972) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8412724217184495861838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 140754334302278) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 140752387784730) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 138550545121285) (lf 14698111123) (lf 14698111123)) (node (lf 1126004373065261210) (lf 124807320944652) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 846767993437601804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153056760913526968) (lf 6789194543922755797030) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3422871587) (lf 1144037459110920197) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 999890386271125518) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260685) (lf 999903583497863228) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 999906882167013438) (lf 1204357)) (node (lf 10847144904496058220550) (lf 139654889193479) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022408385615937568) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 1153040261392826382) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1206973497100812292) (lf 3359055) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 1135020368009478198) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 1022424879901212728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 137454927233226) (lf 7674593214670058078230) (lf 137454927233226) (lf 137454927233226))) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 1144039658134208596) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 140753059471464) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7674674284960909033504) (lf 2007157) (lf 2007157))) (node (node (lf 103364831690900) (lf 1008908580172857402) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015911309471) (lf 1022420479036063758) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862863) (lf 990895278289027084) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884832141422) (lf 140752387883046) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 303109) (lf 3211559) (lf 8560226106682844512324) (lf 303109)) (node (lf 7046766631) (lf 1035941174596911182) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 124809469231136) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288167) (lf 7674566191972782178324) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9372026953419035902006) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 990895278759051324) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 8117423158830949711894) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 102265185689658) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 1135033564565127258) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 122055722958860) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 7305793446681575456800) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421577519247) (lf 138552290631758) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107681) (lf 1022413882368851988) (lf 4094107681) (lf 4094107681)) (node (lf 9371954918371161129118) (lf 140751447654412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9408965512754617893054) (lf 1153040263674527792) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204805) (lf 3424567) (lf 140752388227152) (lf 204805)) (node (lf 15637881001) (lf 138553901432934) (lf 15637881001) (lf 15637881001)) (node (lf 14832771275) (lf 140752723410980) (lf 14832771275) (lf 14832771275)) (node (lf 108807456308923179341512744) (lf 7010609506107596963860) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202705) (lf 3375457) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 8855473085556978401338) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022435875822960708) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 1153022670011826202) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14564139161) (lf 819754097153851444) (lf 14564139161) (lf 14564139161)) (node (lf 33539064422427) (lf 138001326563388) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350227) (lf 792721498568917004) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577667257) (lf 140752387833888) (lf 16577667257) (lf 16577667257))) (node (node (lf 1318945) (lf 138552827502678) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 5903651735997144842254) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 999913478834225208) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 3473729) (lf 1253521) (lf 1253521)) (node (lf 12819161231) (lf 1135026964945125428) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945543) (lf 140754334040102) (lf 122609573945543) (lf 122609573945543)) (node (lf 909421) (lf 1153035863748902932) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1135032464248176718) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 124809469624400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 6789149504627947126816) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 1144013270325116980) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124085) (lf 124809065988108) (lf 4094124085) (lf 4094124085)) (node (lf 53332555817045) (lf 882802288551657484) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153055660596461752) (lf 8117396146029278461990) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1017911383462019235) (lf 1035953267681312868) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217785703672605851654) (lf 1022407285701640218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191888) (lf 7674674275065304383502) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 999913479102660668) (lf 90119)) (node (lf 12148056227) (lf 1144039658134208519) (lf 12148056227) (lf 12148056227)) (node (lf 118211393151171) (lf 1022420479841370138) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 8117423154432903200782) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3195205) (lf 1646761) (lf 1646761)) (node (lf 130853696225422) (lf 1135033562014990388) (lf 130853696225422) (lf 130853696225422)) (node (lf 131405666967695) (lf 1022425978875985968) (lf 131405666967695) (lf 131405666967695)) (node (lf 909355) (lf 1153006177068728342) (lf 909355) (lf 909355))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 1008923970718318676) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788998) (lf 1022438076188426328) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056439) (lf 8560036935707285307424) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 1026920779524898870) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 17181925388) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 140749299908620) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 7674701309857208188966) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3178785) (lf 999913479236878398) (lf 1335431)) (node (lf 12282306727) (lf 837769596852715574) (lf 12282306727) (lf 12282306727)) (node (lf 5973352521) (lf 1022420480244023328) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 140752387686414) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3178833) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 8486466144289054965814) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412305) (lf 140752723574840) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 8117360108436166410262) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 139654889193556) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 828740400519954444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 1153022670414479392) (lf 2007269) (lf 2007269))) (node (node (lf 120958896832660) (lf 138550947823621) (lf 120958896832660) (lf 120958896832660)) (node (lf 12819292319) (lf 1022435872199081998) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 990896377800671244) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358953183) (lf 8117414165925346115632) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1105927) (lf 3211569) (lf 999917877820325958) (lf 1105927)) (node (lf 7046832169) (lf 16912728148) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 140754333990944) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394278) (lf 1153011674492731412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3227993) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 1008908577555513402) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948553) (lf 140752723607612) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 8560226081394077073430) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 123155906601056) (lf 5972959257) (lf 5972959257)) (node (lf 101717107974313) (lf 1135033564967780448) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272279) (lf 936831191234035724) (lf 15101272279) (lf 15101272279)) (node (lf 2023607) (lf 7674737335355692335136) (lf 2023607) (lf 2023607))) (node (node (lf 122608365592731) (lf 131950455947348) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969645944864) (lf 1022425976996937748) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332555800609) (lf 140752253059084) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358904033) (lf 7010609525898806263864) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 598041) (lf 3326265) (lf 140752388292696) (lf 598041)) (node (lf 12617908388) (lf 1135007173735530548) (lf 12617908388) (lf 12617908388)) (node (lf 14765654218) (lf 1130506871703568422) (lf 14765654218) (lf 14765654218)) (node (lf 15638257893) (lf 7231979442191768993812) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1008919572671791182) (lf 103916265447589) (lf 103916265447589)) (node (lf 981902380672499858) (lf 140752723673156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367650955440) (lf 999913476820959258) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1270064576834265106) (lf 981883683873701940) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124558541550600218) (lf 124805307432972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 990879885126008844) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443580601) (lf 1153018272636338212) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805829777) (lf 138553095569413) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115941660810297348) (lf 1022420479572934678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490593) (lf 7674566188674247294990) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227913) (lf 1153040264211398712) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 1153040264479834172) (lf 286731)) (node (lf 15369314469) (lf 138553901244518) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 1022435873004388378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 999907978457432078) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 7896044233139708969014) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 140749300326448) (lf 131406606491847) (lf 131406606491847)) (node (lf 614443) (lf 7010483406417541988374) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3424627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 138553095569492) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748167) (lf 140752723837016) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 7305703374689027883040) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 138550679355397) (lf 12684845205) (lf 12684845205)) (node (lf 2072765) (lf 1022405085873045518) (lf 2072765) (lf 2072765)) (node (lf 123710025195735) (lf 972878680487821324) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224522429) (lf 1153030367398641702) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3326241) (lf 1153040264614051902) (lf 1597579)) (node (lf 15503515811) (lf 927843788423544890) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1022424878290599968) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3342673) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550840499) (lf 1135030263614275638) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632502259728) (lf 882808887701962812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 8117396137233185439766) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1135032464785047638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 140747017928716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 7231979448788838760480) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 1144016568994218042) (lf 122606352326811) (lf 122606352326811)) (node (lf 1144019321196298398) (lf 1044959917650018318) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699579599) (lf 122058944577548) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358756543) (lf 1153025970023153712) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 581639) (lf 3391797) (lf 1044957172629045318) (lf 581639)) (node (lf 12416524455) (lf 1080983767940464730) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 846766896543399972) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 8117360107336654782484) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3359067) (lf 5436088337) (lf 5436088337)) (node (lf 93089501971846011145191444) (lf 8855401027962940342330) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 1022431477373730878) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 1153042460952985622) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393367) (lf 131951999639664) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 9371981942711529554020) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 747682203089190924) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 999913477223612448) (lf 16577781975) (lf 16577781975))) (node (node (lf 122608365592719) (lf 16912539732) (lf 122608365592719) (lf 122608365592719)) (node (lf 97322144410151951708749891) (lf 124809469132820) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401323098144) (lf 999880490666328078) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1157564759124345056) (lf 7674701319752812838968) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1253511) (lf 3473723) (lf 140753059430504) (lf 1253511)) (node (lf 1540260) (lf 8486430114392524308532) (lf 1540260) (lf 1540260)) (node (lf 44535523106831) (lf 1022431475763118118) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257833) (lf 8117423157731438084116) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 8855401038958056620110) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672078421) (lf 124809469542470) (lf 64327672078421) (lf 64327672078421)) (node (lf 974947) (lf 1153040262198132762) (lf 974947) (lf 974947))) (node (node (lf 12550660251) (lf 1035926877187244037) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 124806918242316) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 855774093314916364) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248755897) (lf 7010609514903689986084) (lf 17248755897) (lf 17248755897))) (node (node (lf 1008894837821472912) (lf 1035951066443415557) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543875) (lf 1022431474689376278) (lf 15369543875) (lf 15369543875)) (node (lf 141302345474257) (lf 1153011674090078222) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178765) (lf 140752388030520) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 1153049060572987452) (lf 548899)) (node (lf 1368103) (lf 138554572333168) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 140752723329050) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8560226076996030562318) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 1450129) (lf 8265069186607118663734) (lf 1450129) (lf 1450129)) (node (lf 8191291231262545068174) (lf 846777891659677752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958091) (lf 8560009908611962896406) (lf 1958091) (lf 1958091))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091735) (lf 1144037459110920276) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 127558584352872) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1153018272367902752) (lf 1859763) (lf 1859763))) (node (node (lf 14832378005) (lf 102263641767994) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 1022413881966198798) (lf 8523341879) (lf 8523341879)) (node (lf 123710025162959) (lf 882808885621522444) (lf 123710025162959) (lf 123710025162959)) (node (lf 1153060609606779068) (lf 999917875672842278) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 138550948642874) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1130517866417356832) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 6493974571253223391252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892706443) (lf 3539285) (lf 13892706443) (lf 13892706443)) (node (lf 12282388643) (lf 1135033562149208118) (lf 12282388643) (lf 12282388643)) (node (lf 16174948559) (lf 936852083230507068) (lf 16174948559) (lf 16174948559)) (node (lf 17114718439) (lf 999902481436082198) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 98966650806324) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 1144052858179534934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 855765297221763084) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800631) (lf 999903581618815008) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282383) (lf 138552290164741) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325409) (lf 1022405086275698708) (lf 4228325409) (lf 4228325409)) (node (lf 9371954918371161194702) (lf 990906273405468684) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 8560226095687728234544) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1630343) (lf 3522869) (lf 999920077514702928) (lf 1630343)) (node (lf 15637749925) (lf 138553767215204) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022431475628900388) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243881) (lf 7231952420594004721684) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940559) (lf 3490139) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 8486511182484352008250) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1022425980218163268) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 7674566195271317061658) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563877013) (lf 16912728199) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1135039062928654438) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 140747823333388) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249001657) (lf 999917875270189088) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140627843104910) (lf 1080981567373705302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 1022405086409916438) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 7674521152677973508110) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227907) (lf 1153029269094957112) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3375425) (lf 1253509) (lf 1253509)) (node (lf 12819243151) (lf 138550545383476) (lf 12819243151) (lf 12819243151)) (node (lf 12322920480632667160590) (lf 124809469280294) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175145161) (lf 999907978860085268) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8855446074954330406990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1022435876628267088) (lf 64327135043605) (lf 64327135043605)) (node (lf 811059) (lf 1153049058291286042) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 138550545784884) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450842) (lf 124807723646988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224362949183415074970) (lf 936839987327189004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153056760913395896) (lf 8560081975002093977638) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 11208532131) (lf 1144037459715145824) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 140752723296278) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 1153012773601722382) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 1153025970828460092) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 8117459209618201296958) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 139654889267326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1130494776672829472) (lf 7047028807) (lf 7047028807)) (node (lf 107598382910851810972958756) (lf 999920073085517838) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 147335430619140) (lf 3408207) (lf 147335430619140) (lf 147335430619140)) (node (lf 16174686353) (lf 1008906378532257846) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1022425979412856888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194661) (lf 8117315072439892623382) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 138553900974164) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 140754334580840) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 7969822190140798730272) (lf 7852564565) (lf 7852564565))) (node (node (lf 120957017735316) (lf 1026922978682372154) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866551) (lf 1022424877082640398) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025097375) (lf 140750105313292) (lf 123710025097375) (lf 123710025097375)) (node (lf 14093884496544902529086) (lf 7674674293757002055728) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3227943) (lf 1153042464039993412) (lf 565253)) (node (lf 3288670245) (lf 1080977170870698062) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 138003608764448) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 8560009907512451268628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3473751) (lf 1140973581) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 1144052856032051254) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 122058407960636) (lf 132506252353743) (lf 132506252353743)) (node (lf 2089199) (lf 8560145016600784257046) (lf 2089199) (lf 2089199))) (node (node (lf 2214797333) (lf 113260301967438) (lf 2214797333) (lf 2214797333)) (node (lf 3825655849) (lf 1135039062123348058) (lf 3825655849) (lf 3825655849)) (node (lf 103971162662587912732344344) (lf 140747420631052) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13798732086115580952630) (lf 7674728328156437577760) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 105014032031895) (lf 123154362794068) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094042145) (lf 1022418280415428628) (lf 4094042145) (lf 4094042145)) (node (lf 9371954918370892693662) (lf 122060286918668) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249067261) (lf 999920075367219248) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 204817) (lf 3178809) (lf 1153049061915164752) (lf 204817)) (node (lf 8560118009301034123428) (lf 138554572521584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832722117) (lf 140754334023716) (lf 14832722117) (lf 14832722117)) (node (lf 13282128667113555558440) (lf 7231970434992514236436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936845490254913678) (lf 3408225) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 101716973740181) (lf 1135033562417643578) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 1130522266879852612) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 8117414153830718210074) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 819754097288069172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576050203) (lf 124804099325964) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 828750296124751884) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248985321) (lf 1153049058693939232) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509830169) (lf 1008926172358901850) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1022413882503069718) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 1153006176531857422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 3522881) (lf 1384593) (lf 1384593)) (node (lf 16040583335) (lf 8855446060660679245876) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967751) (lf 1022418282294476848) (lf 131405666967751) (lf 131405666967751)) (node (lf 893003) (lf 1153042460818767892) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 9371972923417646891086) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726246480931749908) (lf 1044959922079203408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 7010510433512864399392) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1144013270459334708) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107381) (lf 15235530764) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 891809487940616204) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 999900283486535718) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 138553766739973) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022408385213284378) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8302034753247350751392) (lf 1153022669206519822) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244303) (lf 8117459208518689669180) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 1153035866433257532) (lf 155655)) (node (lf 15369281699) (lf 1144039658738401380) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 1022424877887946778) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 1153025967741452302) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3227973) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130854635831438) (lf 1135039059573211188) (lf 130854635831438) (lf 130854635831438)) (node (lf 122609439695047) (lf 1022431476434206768) (lf 122609439695047) (lf 122609439695047)) (node (lf 811083) (lf 6125039690877872898070) (lf 811083) (lf 811083))) (node (node (lf 10182981059645284720644) (lf 3539313) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93694038668630720082395158) (lf 1080981565829988436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419557713788950) (lf 124809469689944) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 1153012774809681952) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 1035927978779656246) (lf 10805797013) (lf 10805797013)) (node (lf 1548469) (lf 1022398488803180558) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 882806686598234124) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 8117423167627042734118) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3211553) (lf 8560226103384309628990) (lf 1597575)) (node (lf 15503532199) (lf 1080963976731164726) (lf 15503532199) (lf 15503532199)) (node (lf 7047094345) (lf 855771896774901792) (lf 7047094345) (lf 7047094345)) (node (lf 1099005867797004484) (lf 1153049057485979662) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1216014781417381894) (lf 3211601) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3959873587) (lf 8855401025763917086774) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434513) (lf 140754334187576) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 999895884366217238) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 8265123247394833252438) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 846754799297871884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 8117414157129253093408) (lf 2007221) (lf 2007221))) (node (node (lf 88521357615255) (lf 138550948438074) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325175) (lf 1130522263255973902) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612367) (lf 140750239547404) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 1153024870511509552) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 122887) (lf 3260721) (lf 1153040265150922822) (lf 122887)) (node (lf 7046897705) (lf 139648580960340) (lf 7046897705) (lf 7046897705)) (node (lf 1695947) (lf 1022408385884373028) (lf 1695947) (lf 1695947)) (node (lf 8781695141208057757862) (lf 6789194534027151147028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3277145) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1035930175722389562) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079633) (lf 140750105829436) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 1153035863883120662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 123155906617440) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 1135039062526001248) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 122055857192972) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 8560181050895361425440) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 16912121861) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441184869865881632) (lf 1022431474555158548) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332555735073) (lf 17181687820) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050865) (lf 8560136028093227171896) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598057) (lf 3359035) (lf 1153049062452035672) (lf 598057)) (node (lf 12617908388) (lf 8486340042399976734772) (lf 12617908388) (lf 12617908388)) (node (lf 14765605060) (lf 1022421580158320678) (lf 14765605060) (lf 14765605060)) (node (lf 16175145191) (lf 7305766418486741418004) (lf 16175145191) (lf 16175145191))) (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 1035941170838667342) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 140754334285892) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731607728) (lf 1153035864151556122) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1270064576834265098) (lf 1026919680013271092) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94905178115550791936065562) (lf 124805575901196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066955) (lf 122056528363532) (lf 122610245066955) (lf 122610245066955)) (node (lf 16443449529) (lf 7010591500505180471332) (lf 16443449529) (lf 16443449529))) (node (node (lf 15100813471) (lf 138553095921754) (lf 15100813471) (lf 15100813471)) (node (lf 11953940565910645915652) (lf 1022421579084578838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709890961617) (lf 7969714093854136991758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 999920075904090168) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 999920076172525628) (lf 548875)) (node (lf 125906229469349) (lf 138554572144645) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 1130522264061280282) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 1153030365788028942) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3162439) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 8486340043499488362550) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 140752723509296) (lf 122609439662223) (lf 122609439662223)) (node (lf 109412288176133264657432618) (lf 7231844335302459260950) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1026943867054456916) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 140754334449752) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 7674638256163890004000) (lf 2056403) (lf 2056403))) (node (node (lf 14832328853) (lf 138550680002614) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 1130491476929937422) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 990893079265738764) (lf 123710025195727) (lf 123710025195727)) (node (lf 1153060609606975708) (lf 999913477626265638) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3178789) (lf 999920076306743358) (lf 1335443)) (node (lf 15503646887) (lf 1008908581716361274) (lf 15503646887) (lf 15503646887)) (node (lf 14564270279) (lf 1130511269347491872) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127239) (lf 1153003977911222292) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13892722831) (lf 3375445) (lf 13892722831) (lf 13892722831)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540187664) (lf 1022424880169648188) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 999900282412793878) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026205551489900678) (lf 98965106622469) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 9371972927815693402198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 720657306387382284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7674701306558673305632) (lf 2023543) (lf 2023543))) (node (node (lf 88521357582479) (lf 981897977524863054) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 140752723230734) (lf 4228358201) (lf 4228358201)) (node (lf 122609976598687) (lf 140750642249740) (lf 122609976598687) (lf 122609976598687)) (node (lf 140204310257855) (lf 1153029268558086192) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3424565) (lf 140752388145222) (lf 1171591)) (node (lf 15637749927) (lf 138553096126554) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1022420480512458788) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243941) (lf 999895884231999508) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3391835) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 1135024766324490298) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 122058542178366) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363561) (lf 140752387751958) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563877015) (lf 16912728069) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 1135039062794436708) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 792718200033984524) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 8560226086891635212320) (lf 16577781943) (lf 16577781943))) (node (node (lf 7010483411371519295630) (lf 139646903238740) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13356277955) (lf 1044959918052671508) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401323032608) (lf 1153002877996924942) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162371) (lf 8117423177522647384120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3506491) (lf 1384583) (lf 1384583)) (node (lf 12819243175) (lf 8855364995867386429492) (lf 12819243175) (lf 12819243175)) (node (lf 12322920481182758551622) (lf 1130517866820010022) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175145189) (lf 999903580813508628) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161191059) (lf 3178857) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1135024767666667598) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1044959921408114758) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 8560280126788628873242) (lf 974931) (lf 974931))) (node (node (lf 14698143899) (lf 1035926879268028468) (lf 14698143899) (lf 14698143899)) (node (lf 103916399648923) (lf 103360737280012) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 936838887815544844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 15638143161) (lf 1153024869706203172) (lf 15638143161) (lf 15638143161))) (node (node (lf 1335331) (lf 138553498574944) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 1130522263792844822) (lf 15369576645) (lf 15369576645)) (node (lf 123709890896033) (lf 7305658328797149446158) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 7969849227131725791292) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 7969876249829001691198) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 139654889193477) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 140754333941786) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1153035863346249742) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 111061010333835) (lf 3293511) (lf 111061010333835) (lf 111061010333835)) (node (lf 1974449) (lf 8486430115492035936310) (lf 1974449) (lf 1974449)) (node (lf 8781587041621250719886) (lf 1022420481854636088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 1153009475603660822) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 3277175) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 1035953265466703956) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 17181728990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 7010591498306157215776) (lf 1728691) (lf 1728691))) (node (node (lf 14832607393) (lf 963872583899070522) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705591) (lf 1022418280012775438) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 936852081955274764) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054572732) (lf 1153040263003439142) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 106501) (lf 3309861) (lf 8560181070686570725444) (lf 106501)) (node (lf 3288670247) (lf 1144016570537721914) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1022435873407041568) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 6789122476433113088020) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13892837519) (lf 3359063) (lf 13892837519) (lf 13892837519)) (node (lf 12282388627) (lf 9371981917422762115126) (lf 12282388627) (lf 12282388627)) (node (lf 14027448465) (lf 972880880249536572) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 1153024868766679062) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 100066162434102) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1135030266030194778) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 882786895388639244) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 8560145022098342395936) (lf 7986798679) (lf 7986798679))) (node (node (lf 122606352326799) (lf 138552290615374) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228259873) (lf 1022407285298987028) (lf 4228259873) (lf 4228259873)) (node (lf 8265145767599913156766) (lf 122059749982220) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099733975230) (lf 1153035865627951152) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 204807) (lf 3359031) (lf 1153042464845299792) (lf 204807)) (node (lf 12416589993) (lf 1144039660281905252) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022435873675477028) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 7674674278363839266836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587985) (lf 3539291) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 1135030263882711098) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107603027) (lf 1022431477776384068) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 1153009475872096282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 139648581017726) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 1144052859253276774) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191309338) (lf 738678302235164684) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16577798361) (lf 999920074293477408) (lf 16577798361) (lf 16577798361))) (node (node (lf 8191210140627843072142) (lf 138552827101189) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 1130491477466808342) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490653) (lf 999881590177972238) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260675) (lf 7969930289725995352120) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384581) (lf 3408193) (lf 1384581) (lf 1384581)) (node (lf 16040583345) (lf 8855401024664405458996) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300615) (lf 1044959919260631078) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175145129) (lf 1153030366190682132) (lf 16175145129) (lf 16175145129))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1135030265224888398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130522267685158992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 7674584212968361459744) (lf 679987) (lf 679987))) (node (node (lf 14698111115) (lf 138550545121287) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078618) (lf 124807857881100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 122056931065868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1108019664322756792) (lf 1153018272770555942) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013838499) (lf 1035953265466703877) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 140754333909014) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345441441) (lf 8117360104038119899150) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 7969876248729490063420) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1153030369009254462) (lf 1597573)) (node (lf 10847144912192706764806) (lf 98966650388532) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416069) (lf 1022413883174158368) (lf 5436416069) (lf 5436416069)) (node (lf 107598678058756990325784612) (lf 8560280120191559106574) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 147335631970308) (lf 3440975) (lf 147335631970308) (lf 147335631970308)) (node (lf 1466419) (lf 1080963973643927606) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1022431476971077688) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6789194535126662774806) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 1144040757645852756) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 720654007852449804) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 8117396142730743578656) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282853200020) (lf 1035930177802911802) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325087) (lf 1022425976594284558) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862815) (lf 882809985133166604) (lf 140202833862815) (lf 140202833862815)) (node (lf 1720444884832141374) (lf 8560118009296671146032) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1220741) (lf 3260711) (lf 1153049061109858372) (lf 1220741)) (node (lf 3825541157) (lf 138552290820174) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1044959918857977888) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1153009475469443092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3490135) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 8486430117691059191866) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 1044938474623098940) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 999907978994302998) (lf 1958095) (lf 1958095))) (node (node (lf 3825410069) (lf 10604306516) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 1144052858447970394) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 693636807732150284) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089207) (lf 999906880153747488) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076311) (lf 125351037140999) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825606689) (lf 846758100450377748) (lf 3825606689) (lf 3825606689)) (node (lf 9371950412022486253726) (lf 140751984590860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002353) (lf 1153042462697816112) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 335889) (lf 3211577) (lf 999920078051573848) (lf 335889)) (node (lf 3959775267) (lf 139654889455742) (lf 3959775267) (lf 3959775267)) (node (lf 14832771269) (lf 1022418281623388198) (lf 14832771269) (lf 14832771269)) (node (lf 13282160193960348811304) (lf 7969840197942238478356) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 9371981919621785370682) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 1022438074846249028) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 1153024869035114522) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 927840488345157684) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 124804502028300) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350171) (lf 882793492458504204) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248985305) (lf 7674593222366639472676) (lf 17248985305) (lf 17248985305))) (node (node (lf 6509830161) (lf 1035947767908483077) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 1022418280549646358) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 6125039686479826386958) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3547567) (lf 1646737) (lf 1646737)) (node (lf 16040386703) (lf 1135030263480057908) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 846773493613166640) (lf 114912858267791) (lf 114912858267791)) (node (lf 892971) (lf 1044957169273602068) (lf 892971) (lf 892971))) (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 1135033563759820878) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130531063778312272) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7231871362397781671968) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776331) (lf 837769595309211702) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107381) (lf 127558583386124) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 936845484885409804) (lf 15101305051) (lf 15101305051)) (node (lf 1040507) (lf 8560118003799113007142) (lf 1040507) (lf 1040507))) (node (node (lf 10773132748219717271556) (lf 138553767010404) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768226848774) (lf 1022413882771505178) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397716005191840) (lf 8117414147233648443406) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260687) (lf 999907981544439868) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548871) (lf 3227925) (lf 8117540273311982485564) (lf 548871)) (node (lf 125906229436579) (lf 138553900974085) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1022425977399590938) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 1153029266276384782) (lf 811075) (lf 811075))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 130854635749518) (lf 1144052855897833524) (lf 130854635749518) (lf 130854635749518)) (node (lf 113813078204559) (lf 1022435874480783408) (lf 113813078204559) (lf 113813078204559)) (node (lf 811051) (lf 6493974572352735019030) (lf 811051) (lf 811051))) (node (node (lf 12147925139) (lf 3359091) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 138552827101268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 1044959922616074328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 6789194540624220913696) (lf 2023635) (lf 2023635))) (node (node (lf 12684894363) (lf 1035927978913873974) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 1022399588314824718) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 891813885987192844) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 8560145025396877279270) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204363) (lf 3244321) (lf 8117540274411494113342) (lf 1204363)) (node (lf 127005875314855) (lf 138550680207414) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 1099005867797004452) (lf 5903633724897170210836) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9731956875) (lf 3244369) (lf 9731956875) (lf 9731956875)) (node (lf 3959840787) (lf 1135024766056054838) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192777) (lf 855787289937690684) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 1153018271696814102) (lf 7449927759) (lf 7449927759))) (node (node (lf 6715326495144419672198) (lf 3473791) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 1135026967226826838) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 936826793187459084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 999902482107170848) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 138550947823623) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 1022438071222370318) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245034143) (lf 936856480001851404) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304358887647) (lf 7674701315354766327856) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 188423) (lf 3309873) (lf 999920076843614278) (lf 188423)) (node (lf 11342766245) (lf 1080981568917209174) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1022413883442593828) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 7010555462912068419604) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3293529) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 138550948036666) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206673) (lf 140754334220348) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510795824) (lf 1153040261929697302) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 126454441230343) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 1144052858850623584) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 140747554865164) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 1153030366995988512) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218043535) (lf 16912523348) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 1022435872601735188) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 140753058463756) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249050849) (lf 1153024871048380472) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 140752388325468) (lf 79791760605869320014184452)) (node (lf 1441956) (lf 1135009372758818868) (lf 1441956) (lf 1441956)) (node (lf 14765654212) (lf 1022424878693253158) (lf 14765654212) (lf 14765654212)) (node (lf 132506789404841) (lf 7674701299961603538964) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1080977167783460942) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1022431477910601798) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011328954544) (lf 8117540254620284813338) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10671579283) (lf 1026919677798285319) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124557991190806554) (lf 124805710135308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 140748226035724) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248887001) (lf 7231952429390097743908) (lf 17248887001) (lf 17248887001))) (node (node (lf 15100813465) (lf 138553095569415) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565910847266820) (lf 1022424877619511318) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 141302345474265) (lf 999887087736193038) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293449) (lf 1153042463234687032) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 1153042463503122492) (lf 286739)) (node (lf 15369412773) (lf 138554572316784) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 124809469181978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 8117504219226196017166) (lf 1859779) (lf 1859779))) (node (node (lf 10403045515) (lf 3211591) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 8855274924974350483510) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131406606491791) (lf 140749300523056) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958115) (lf 7674566193072293806102) (lf 1958115) (lf 1958115))) (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 1080987063388209236) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 140752723869788) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 999895885037305888) (lf 2056371) (lf 2056371))) (node (node (lf 14832607387) (lf 138550680018998) (lf 14832607387) (lf 14832607387)) (node (lf 4228341815) (lf 1022407284896333838) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862875) (lf 1044936275599491084) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606975676) (lf 8560226090190170095654) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597587) (lf 3195173) (lf 1153042463637340222) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1035930179480633402) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 1022425977802244128) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8559982885914686996500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671480971) (lf 3424597) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 1135032462637563958) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 891816086956720188) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194319) (lf 1153022669743390742) (lf 16175194319) (lf 16175194319))) (node (node (lf 7896026205551422750854) (lf 100064618266629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1135033564296691798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 738671705165299724) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7969849211738563002400) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282391) (lf 1026933973798649934) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358177) (lf 140754333843470) (lf 4228358177) (lf 4228358177)) (node (lf 140202699579551) (lf 122059078811660) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 7674737344151785357360) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3473717) (lf 1153049061244076102) (lf 1237127)) (node (lf 11879653541) (lf 138553498779744) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 1022424878559035428) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 1153018271562596372) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715087) (lf 3440987) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 8486484160886587736122) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 140750239850558) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074417) (lf 1153049058022850582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780629) (lf 16912728197) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 9372026978707803340900) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 828746997589819404) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1153035864554209312) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191075032088930599054) (lf 139647037456468) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13624713411) (lf 140752723279892) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 5903633721598635327502) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3187075) (lf 8560145035292481929272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 3522875) (lf 1646727) (lf 1646727)) (node (lf 11879637135) (lf 1135020367875260468) (lf 11879637135) (lf 11879637135)) (node (lf 100949364581849158054887438) (lf 1022435873809694758) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15638241481) (lf 8560145015501272629268) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403111059) (lf 3211625) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1135026966689955918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 140752723689542) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 1153042461221421082) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 1126004373065261234) (lf 124807186710540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 140748494503948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153056760913527000) (lf 1153030367264423972) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 2617548835) (lf 138553498591328) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 124809469149206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474209) (lf 7674593210272011567118) (lf 141302345474209) (lf 141302345474209)) (node (lf 3244301) (lf 8117423179721670639676) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 8117450202418946539582) (lf 1138821)) (node (lf 10846928731713944436742) (lf 139654889250942) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436416071) (lf 1022407286104293408) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 999917874062229518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1206973497100812292) (lf 3342663) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686353) (lf 8855364996966898057270) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 1022421581366280248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056395) (lf 7305658333195195957270) (lf 2056395) (lf 2056395))) (node (node (lf 10256777044238889312262) (lf 3449251) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 138553766740052) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 17181925598) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 7231952427191074488352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607381) (lf 981886982408585274) (lf 14832607381) (lf 14832607381)) (node (lf 12819325111) (lf 846754801915494414) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162911) (lf 972880879511109644) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 999920074696130598) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3162407) (lf 1153030369411907652) (lf 172037)) (node (lf 3825541159) (lf 1008919576832639054) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1130522264463933472) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 7010483405318030360596) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600770206283894702214) (lf 3408215) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 1135039059707428918) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 1130522266342981692) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958119) (lf 7674701301061115166742) (lf 1958119) (lf 1958119))) (node (node (lf 3825410071) (lf 102265185673274) (lf 3825410071) (lf 3825410071)) (node (lf 3825655861) (lf 1135032465053483098) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 990873288056143884) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 1153025968949411872) (lf 7986798647) (lf 7986798647))) (node (node (lf 122608365609119) (lf 138552290164743) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094107697) (lf 1022408384810631188) (lf 4094107697) (lf 4094107697)) (node (lf 9371954918371161194654) (lf 1044949469739221004) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099197104318) (lf 999917876343930928) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 335879) (lf 3408183) (lf 1044957173300133968) (lf 335879)) (node (lf 15637815465) (lf 1080990365010231398) (lf 15637815465) (lf 15637815465)) (node (lf 14027415749) (lf 1044959919126413348) (lf 14027415749) (lf 14027415749)) (node (lf 62129454227497) (lf 1153022669609173012) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 1135032462905999418) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 1130517868833275972) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314385) (lf 1153018271965249562) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563942553) (lf 139648580960263) (lf 14563942553) (lf 14563942553)) (node (lf 33539064487963) (lf 1144052859924365424) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388194831515674) (lf 747685501624123404) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577798329) (lf 1153042461624074272) (lf 16577798329) (lf 16577798329))) (node (node (lf 8191210140077751713934) (lf 138552827486294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161633475) (lf 1022407285433204758) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1153003977508569102) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 8117504242315940200504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646725) (lf 3440961) (lf 1646725) (lf 1646725)) (node (lf 16040468623) (lf 1135024765921837108) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300559) (lf 140752723427366) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855486620552901755048) (lf 999913476418306068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161240211) (lf 3342697) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9371954909019137376334) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1022438075651555408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 1153011675298037792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698373275) (lf 138550545801268) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 124808529051660) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 140748628738060) (lf 1810525) (lf 1810525)) (node (lf 1153056760108089528) (lf 7674674288259443916838) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12013854883) (lf 1035953267547095140) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1022405086678351898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345375905) (lf 1153018271159943182) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162383) (lf 8117450201319434911804) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 7969930293024530235454) (lf 1138823)) (node (lf 10847144912192639614982) (lf 138550545989684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286981) (lf 1022418281220735008) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 1153042460416114702) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 138550679601206) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 124809469427768) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 7010555464011580047382) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 138554572144724) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 747675606019325964) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 999900283083882528) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896832666) (lf 1035930177937129530) (lf 120958896832666) (lf 120958896832666)) (node (lf 17114325179) (lf 1022431474152505358) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099727) (lf 936853181466918924) (lf 122610245099727) (lf 122610245099727)) (node (lf 1720444884832075838) (lf 1153022671488221232) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1351813) (lf 3309863) (lf 7969930297422576746566) (lf 1351813)) (node (lf 7046766629) (lf 123155906297940) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1130531060557086752) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 6789140490831622602772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3178841) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 8855364999165921312826) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595473) (lf 1130531062436134972) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 1153030366324899862) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 117658348478550) (lf 5972893717) (lf 5972893717)) (node (lf 3825639449) (lf 1135032465456136288) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210438467608) (lf 720658405899026444) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655))) (node (node (lf 105014032031887) (lf 126450682986501) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 1022420479438716948) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1843297) (lf 122060555386892) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 140752387964976) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 598033) (lf 3227961) (lf 1153042465382170712) (lf 598033)) (node (lf 3959775243) (lf 819754093865517108) (lf 3959775243) (lf 3959775243)) (node (lf 120960239354052) (lf 846767996055027750) (lf 120960239354052) (lf 120960239354052)) (node (lf 13282160193960214593576) (lf 8117414150532183326740) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 1135039059975864378) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 124809469526084) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731804368) (lf 999903581216161818) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1270046982567772170) (lf 98961684070407) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 124804636262412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 936836688792256524) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985273) (lf 6789194542823244169252) (lf 17248985273) (lf 17248985273))) (node (node (lf 1297089471455625232) (lf 1035947770123173978) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953868501719538221060) (lf 1130504671606538262) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345490641) (lf 6493974567954688507918) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178761) (lf 8117540271112959230008) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384601) (lf 3457347) (lf 1384601) (lf 1384601)) (node (lf 104465417158798) (lf 1135032462503346228) (lf 104465417158798) (lf 104465417158798)) (node (lf 131406606508239) (lf 1022420481317765168) (lf 131406606508239) (lf 131406606508239)) (node (lf 909411) (lf 140752387735572) (lf 909411) (lf 909411))) (node (node (lf 10182836929063844724740) (lf 3441009) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 1135039061318041678) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 140752723771472) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7674593220167616217120) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820747) (lf 927841587856785462) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548475) (lf 17180680204) (lf 1548475) (lf 1548475)) (node (lf 16980353243) (lf 990888681219162124) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 8560136018197622521894) (lf 1007707) (lf 1007707))) (node (node (lf 10773348921001831055364) (lf 138553767026788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 1022418280818081818) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445746397716005126304) (lf 1153024868229808142) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293455) (lf 1153030368875036732) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p37752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1341434831922620c28d4ca01140a02128d3c70b0d221bec33686e104c2189a475c8eb14a5468e069808491d71e145a8878915ae0e443c38b370ef61c0c37d91a70ee21dcc325866516921814352872f23462be421f87a1124e248c481891d11d623348b88b2b0a862cfc58b84d50af215428d1d1a30d221dec3c28b510f122b5c1c887030df6469c3b987710c9619d43398665169246a437289ff13fa46ac8d6c297010946ae4ff86970d22151c68b81cb092a11841e6840ca35346ac39786a50c0a27fc4fe87a1124e240c47591711656151c2648084a34f468c3c28b510f122b5c1c889ff13fa0ddc34891a70dca1b8424e864b04b219cc332876d169246b404284bf15f246a40e48d16a35b1a441bb91a70dc219945a4876d0c961b9424e878516a21e2456b8391029646a48d5c4b315f146a63c28b510e5e1a943028787166e1dec3868703087e1e844938903113e23ac236917107e214a459551a793fe27f438186fb051209548d386db01b21dbc21b88d2a34f0cd43c28b510f122b5c1c88787166e1a4436f866516921a943cf91a5a0f20efa8d1c78516a21e2456b839119a1234e0ac808486c71cc426b855311a6237c436892906c61a0c3d051a1852a467e3588284a33b04dc0a28504a33713641ea8408a3330ccc19580ef029604a28cbd1730d31465606b81eb0102133a8c9c16b06e30dfc1b8519185720adc897513d8f0a1aec89e486f90de21f446a518f8f0a1d1435987b2a31b1e041ca88dca153173485488ca8f3f1dfc3cf518b81aa07aa45cc9171171462646f88a0a30f056412a918581b202128c1c87d10dd460648188eaa21b1e041ca910c8f3f0e443cf517f880e19023cdc77d0f361bbc1af517d8d8a0a24140517b8f020e3c886517989ae1542895c789073e1aec34c856908aa114c8958374a223181488851778e5e1a943cc5175845a0a0a895c2b7225545ce34a87110ae545c61fa8630a2df12cc24a516d886a0212898c78906e641d415b82b92261206e48c881aa2d743fc033485f9226217a8b4c4d70a09459e08c808491f31ac4372468d91f21a328b2c6ad0f61458e3588280a2c31d1c3d8515f8f1215bc38a8374a2bb44bc34c515b8f120e7c35d87b90e120dd28acc0b5092d455e3c4839f0d760dbc38487b8a2ab0dfc13451539242232a8a8c77d0f3d453e2039070a29b1aa43cf514b8f120dc244cd0a911312376399879c8fb71f6c46e514981de04ba887c7890562443a8a3c5310a0945163c4839d06e914ae3a781250665149629587070a491136228844d0065450e3be872f0d4a1e6a31ac6050c69450630686b5080e1d2c324513f888a436289ec39f0f6544ee1d287b2a27309341238626a26f0a5413251358fb6234a899c91d119944c622a8453006544be225844700651f663ec88cca25b024c1eb80f7006544ae15c8032a253444c49251278c1e1844019512589b2168c2ba51238e621e623e7c7cf0fee028a890c245047e3d9247ec91f11f9447e350911d8efa1e6a88dc60b0e4e189a883c789220d446630590d8a22f1d3c092832ca22b1c542965113922e23a2888c3f50c6922ee47589031175443e1cc836ea21b0a941af510b89a6140a884c4d90e9e168c092852c8f331df43cc510782d60dd2882c6b7045d440e073810aa2031adc85f50ff91f61f9287ec2b50e2e03cc19650fb879a102a87cc03f048e07cc10850f786260d4287ac80521e7246c412416589b215ba0b1c1650012058a878c0ed01d61c5a877c2ab06dd43b6093874f025143ae154832ca0e31d3483850e98a12144438b50e7a1ce3c1c1228f10a1cf09041218f20a1cb03dc2b384e2a1c700f40a88084a19b18ec21790cca1c31c9417850df80a60f4c22284089e8b436434c878703053cfe124824704c93cee79d8f3f083a3d3279ccf391e8a105479f4f398836108479c4485890a0f4c2044f3b884a108479d50dd885210ac22f50db890a41ba86cc7890d31435e0ac843b21a5435622286988003003400084ef07bd433602890cca1a701441258084a1a31aec1d550cf88921a62866c22f00621032865c42b08f2133a864c053085e02127adcf5b0d823d3a863c72505e943160c2818705e9430e1718350905f246c41750bf848e42fa860c15503d542fe02881f3045d42f600680030002019c1fb87df111b246444650bb8982021285cc1e50b3a17f285bc7830e4e1e3a85ac439010942ce03c854ca1630fc4857c4d30a62140a856c6bd093505fe3a085450a4505ee0bd817f006541f626c878720fa15d4229840a90cb248443250aba10a1722854c92111b11f663ec8922a14f04940eb5073a0e615d2852c4030065428e05a8284a14304942934b53a13a2d4a84fc20f04d54276390909ca1371e0c84d509d8f060e2c84dc5890f2942660e88273039d425e3c1838b0e421e3a84ac60b0c49424e40989130ff542463a78716a11f1e1c2248572a11b1624844508b8f0611243ca86ff0ae542263c187210f2921ee49583c30fbb1f7443d508788661dba842c91f11b1420e1f580328b3f1e1c26c859f089e15b2840c78709b2167c2278574a0ff248c433c91d10cd41f622784d90ae941ee1e684290e460fba83cc873123f248448f50778fb624a283ac5730e2a0dca839c4df09c200ca838c60d0d6e08b4324506f87a61042836c7490f71) (ReplayFast.packedGroup 6 0x43ca911c785244548063c29200a45f12cc91748eb8f0623aa8cdc05323350dc63c48370a3271e248c951658f0a45928b0c78522c143b602790eca20b014488251398c1644e2881c03d220543ee02990faa293013c8a4525f8d52448a892c787224905963c38164a1df1e2487750db80a6436a242c0530909433612690cc845f0144117440d80a61032208c0530821102e029840a8813014c204440f80a6103a837c05320dd1ed63c287b48f671e143d947b78f0a1eda3d8c7850f611ee63c287b8a0db1e1483645718f0e15c22b7c7870add0dd63c483748aeb1e1c2ba456d8f0e15b22b9c7870ae5422e2bf908a8f231e0c3c841f98c2207e21ecc60f07b1192630686488253013c094412b809e04aa097c04f025d04b6027812c816f013405b410b807a042a093c04f024d189e30586268c8f183432346458c1a1912321c60d0c8519063068640842300fc10843ef80820fba1b7c78906dd0dce3c483728c53182c31447958f061e523c9c7830f251e3e3c1878e8f1b1e0c3c6524f809a493a732c03f1cc945ce3c39172a0f7010483d47cd8f9a005292ec5dd0a99496e206860f07aa1c5a92cc71701f2494a92bc4db09ba00ca92acf29200a171c80551eb827e00ec8f552538d2a494604a9126a0ef0cac0e4832e91433ca47e383bd1f4918ce35286328f431df435484710f4241dc450524f81a611dc048524d81a60a0c85f826688eb11d4925c3d30815492637e87050edd024604880b6a3ff183411691fea48f1dfc3c08ad0a48b1c8c30586270ee2094491852438e4619b43b752418efe1df459e517f8e821abc306866522fd1de63bc80530a4948fe308821104cd48f63018605169112fe14d84bea4773fac1de8f58a4731cbc3988b2ea143165c850522b869648aa843c34b023a0cba312c723210e18923bcc7410a4a149c1ea840a8eef1ddc37c8778a46f114405880949a1b15246865235829a052c3b952338e121c04918c76f0ee205641a8522f8d5e111424b522d8a8e1492915c3490109399e3a1867506921dc2732c06d004608426e4cdc91cce11ac7325229809e014419952278d5e12cc37244bf8d5e12fc37241198e860d2c08c832c89731abc33984b90dbd489630691fea4471cf490052218e7a44f290fcf6d1cc20b147e3521d807a00fc5df8c4d058a325283cd079078147fe332873f23fd486e33286ab0dc1486626b8552913f240c44f5217807a006400b81a3033215740c151eb89de47aa90ac2bb0e2d484e0ca8464a42300fc907c29504cd483614f8337060d3f2673182c51f91482e1198c74a3cb4794033520984e60dd2903c06723ca0272902c6af09761b7a901c6b10dc1480635687b2a3ff1aac32151fd8b5e4592465c8cb124223642e451fb8e82150c3b751f9898a1b7a4bbc60b12ed23a64748917113925de391866d0c4923ae47580410d2e1184475803f12ee1b6c13348e5920623923e7c0450f9d029602280a4a3ef1a9431847e392261f8c033482b9156077c438882aa36f46dc03348eb91d61a448fac2950dc9469e03391a703f947ce1d98cd0a3e3052c04251ef8a1e14540ea51e3a36614fa8efc34b0109472e6588c630ee522fe45f880f9232203a686c54b010933968c088d098c705546314909923a242437b48eb91d625dc8e584c90e061bec8f187730db6199433a8613192234348ef808521c604c41a7815502960d2c5e88c4317ea00dc06f80c9008e47bc11790f90062316c1f7823b19ca107c27787e58fca019a8f7c7850d221e2414182810756072c68b51ed83be46b68d68812a3d7479c08091e99182201648d8804a3cf107c2a0409780ce025c8f2ccbf0fc1478e36d876d23c6035c8f0cca523c232428f1c76d0db619d46528c9123be02140ab91e1877a310a8efc69123b5477606f8112a1e7053409347eda1e61fb2266c54b099a02128edc04d00a20a0a8ecc0d30509475e1c78abaa3ab1cbc39b8abaa3a70a841528a62a3a30c244928859922e21628e7c71d1217245c48586f69097247442548c39226230a8e6c8230fef24643fb51b3918646b648988269a370e441c98a909a031cbc352852907e21e84894863099e31cd428188bb0c6122964528cbf92361fb2658c15718c7035404249af816a16da4bbc8eb23961c2c38186910df61b8436f87711a02095406c89af010a434c029864312ee282a4d7c03f0082346c62d861519c925de68d8c790c5e33c2475d1cb0e161c0c34886fb11d646cc4d7866d0dc21b7c31287710c4e095406c8041010a434c348870b0e06190c0298789141626a46318379041e25da631ccbf18c618bc65849afa3961a444d791ad04aa19d437051cb8e061a4437d86730dbe472621b876ea35b23ac8d68268a38f035c04251ada36627f44ff91ac935f46cc47587030df61dc433a8673198e32941dc83b71886324436d89aea36723ac38187890df6340466391b30ee632940ab83b9188546ce336834f15ae0de453f4d018e061bec3b781590ee126be34b86910dca34048d980d5010a43240268cf1092a2ebc23589aea38b1a5c23151c38fda246c40851c187b613d28dfc06703fe469e41787e091d7469c47547e58fca040447d8808a37b150487fc06721fe23128ddc067095e46de8db87e2a373230c8dbc913114d46d634b8460a3671a5c8d8c04108c146be14a86e0a357)) (q (ReplayFast.packedGroup 6 0x111498e84b30d5e1da4371827309661abc3b486e30f562f5422291b10d7e125402987c9185a43543c484ad26520ffc14b922b075512b61368445092a16b486184ac985b09b49124c1b81c604425f6c08d01452f563b486af09661b8c305860f088a2fb45ea4c0d884633ea5f6c46108520fba5eac44504e612525d2cce918de18bc6834ba18ed21b8a5c6c4ed020112b62228469092e07240e181b7095a2e946068cf519b631c45f68c371a120114060808d014600ec20e8239026a4b1a256c4ad083e109c2119038895b2e842568bd5183630b45c68c3f008e04e411c803b01824b1c0524ba1986631b45d08cd719fa050c0248239017a029401d92c6a6531e1c13985b7092d4c9e189812c8cbf1f8446b865e895b032c0a185c7105612b2992c5850bf54c8e92b8526a6431cbc8a191291219430e21490c2a63f07bc0fe531d84e6125a98dc2950dc54c1e1589306a63308bc1415317829204b298ac0ff26272014408531185620cb2987c7db0b954c3611f916aa6171fc4404530985420de41b05307872e0dd2981d16b26054c1645f853ca607231429e438187021e3a971c74325c54b4e158839725a54c06398879ca5ff08b419952fd81de04a297dc6ed0d02154297cc34715094bde19b829f06114bd61a392e8a5e70dfc1b752f185621c5a971c72525c54bbe35a874b080e1902976c68b06cd4bae3ce86830dde0d9a974c2a921c14b9e8a68abea5cb1eac14349138e921aec48952e3868e1dca970c2a9068e0bba96fc0c301394b7626a8552a5b71aec1cf87b885eb083c17a52d986fa0aac1b952d786fa43ba93ac72b24e94a9e35a92a6a5ab1a142a852d386ea063c1b752d18e7e1922967c147024d4b361078626a5971d2c32152c98c0a1cdc48552c78fc61fea8a3c4d3228d4b161528360a587053409652c190a61bda95fc4450b694af63a387b8a5770dfc1b952b98292049a858c73121614ade2248462a56b05dc95652b387161e52958c6bd0d31421639885310f3a42142e552af86d60eaa956c4490b0215ca955c2ab0e2d46de8db84aca55344d4494879ca433112490c529f8e7e4a7a953c40709214a963a286b30f614a8e38f890aa543247c2a886810f314a7e331929aa53b44d42a9529b8d6e190294cc3cd08114a5e3598745085a10ec32052958b0e1e327a3cf4708d637a2949d1330aa14a463b7928f8e4a0d42946c3df10e2019a945c7270f194a26216842f0edd18963378624a50f0fb484a52859212248a941c0ef0296049a940c2590ced49fe12a8350a4fb1f8493dc83f042d49e628188b9119d49de11c87e2a47748ec7df5275841e0bba939c245046e18ca938c7d10ff149be08a880f0fa949b62c38790a4d7023c05b5269888a1242933c6bb24cb1cf43d852638d764582930c57f0f19493635c9160a47f16243c952298b121e322ccc6b90b321ec290cc57d0ad948263908770a3fb095c33b51f789aa477621f8550a33313d48cbc8af119d45e60778126a2e3149429184dd024d44ee26c856ca1ef1cf435c87b0a1cb227445c850289271a4c24950c3879a1032850d1350aa1421e3e687d49a031df4680507d806a481a83ac787232d41ce149924c99e3182c91f44cd8c0a33c2265c4cb0999318e914919886c71e041b149218f0e41ca312c60b0c49247639a91709237014c83e49198f1241d2319c6050c65245e3a790a0922b1d0484349138f0a44ea488c7892411243e02391dc921b18148fb49078f0a47f2481c25518c524063be921891f71dfc8bc48f7829643da46ec77d11b9000620f800091e7142487248f184a2430a30bc6030c2d03fe01b80fe8c63181431841ff807207fa100c039040107f601c81fc87cb00ec1f243e180760f821efc03b07bd0f8e01d83e2813700d404d4099806a026204ec0350139045602381148227011c0894117808e045a088c0470221040e01b81028143011405040a3808a028a10cc0490431086e024821a842f012410b421f8092087a082c03702090f9e01d83e6843b012410e4101806e04021fcc04b07f10fee02583fa87ef012c1fb43fd80960ff23cec77d0f391f9e49087e691cf248447348b5924222d242ac92110a9005647d8014910f23ec443483d91f620f2419c8fb10651fc647d87f091bf23ec479484591f621123fec8fb0ff922a647d88a8912723ec44947d392261f4a448c91311e1221648988849077244c41d48139226204a403c913100d21f6489889090a721f442948bd91be22f2458c8df11611a36481868c8797240c1e548e392062402426c917109922be48b88ae9117245c471487190e2222a47ac87111ed232643888c8915721c4455489790e2225a46bc8d711e9211e46b8846907f235c41f483591ae20d23e8c91b0fa1220e48d8882903b246c40e47cd92321f3241bc919106d1cee48a873a8def244437b487f921e1bda3f4c90d0ded1f9e48386f6879721fc1e540678fd2019a3f0c7e700cd1f7e3f080668fab1f7c03340158faa00523ebc7d700291f4e3e980148fa31f4400a461f83f6187a466c923123a23342ab514d8efa45321afc78106bd0d9e3c0836686c31e041b043658f020d922aac77f0aa9155e3bf85568aa31dfc2a845538efe154a30cc6030c311876301861c8c37180c30d461f8c06187a925c053249511d602984748123013404850f3809e) (q (ReplayFast.packedGroup 6 0xa02a1cc25104cd50de33986dea3931c1437e843923914a2638286fd251150d61288210a867310465183bd19192fbe6758d0509fe2fbaa18c60b0c1a020403f8676a85f10e436d942d81b2133aa15c38b0f2b1c9c3ca542782ea05c401952cd8e564b32982c35105ee4c1408a463d808e18f46eb50ffa1fe14ea4b3c53d112623124afd09521f118fe0a68515025518f631f8725009237cc31e83171bf618fc0258e0d220637344af8e1920f61c8c3b08e0721f2259c712495fa20637340248df30c7a0c5c6fd863f12be13bca138e0692bf01246f9895f058a37ac39190f8a84f18fc025907b1c19508e3929102a83b0f341f7463d8096383431e851d1c4526f644388c48c7b18fc0248df3009638348668e25284638644de8081010604ac01680e70c7a08ba4ded4231c32012c70680491be6433471289bd284e04aa4dec63f00963834017802d01ce103431ecdcd009638340248df30c7a1be4392907b0e4650747038deb09de18544de5423809638340248df3219a389431f814d0256039c392907b0eca1c8c6e68e071bf643e44b3cdeb058a18544b3463f809237cc0258e0d175e2eb4a11814d0a2a10b4a15812b005e4eec31f840ca857013c1938321062e1dc431d925aa847508c6f480491be6012c706942b283e01246f9804b1c1a2ebc5d6942d005e00b4078822f0a42020c206542d829201246f9804b1c1a2ebc5d6812b024e14840d781f71c0a08bc124824b1bee0ec46fd542ba84637a40a480491be6012c706804f175e2eb4191832706420c5c70290fd0e2e14846fd83d509c604a41d881b11bee50ac92d84110856113c1388496a85701241168df2a847012c7068baf175a50ac290942300963834024941f1be5148628d85210e2d50ae0248df32856012c706832103ee507c117542b8492092ca14cdf7077a37eaa12c825100a03faa11c0491be6012c7069425219a508ca13c14b0eed509619383170ee5508e09590cd005a1ddca10c24b045d507e31d863f0edd4d36876934d024d440e0a39102a83b084487c82530c85506e15b836ea833036423054178ea61d7c38b513182ee16048985415809e01340eb5413889215ec2b8541189ae155aa07c73322395036224856ca81700b410843818e420e02a04c6ab0cca1b7aa03c743065950162ab91351252497a48ec6051239500e0a48128a8031c542b38374a7ff232c8ee53fd853e1ce43f353fb8e421eec93053f99e1a3cb41d88f18a5e31d0c978418183020dd2978c78925e14fde8c1892b22394fd62249124a7e70e4c88e53f18b1648629f7c5ad024a14929f6d11d0d060d7a9f5c74b0c814fa6158836ea7cf1a1c1ae8908a7cb1ab48b053e399ea0a7c96053e18b1e1ec23cdc6a107221e6a9efc6630ee94f761fa925f124e227c23644cd87ea13329edc7850e924f661548716a7af055c9eac0d703d54f4e157810705e14f463268616a79f1d0c1a390eaa79b23f43cc53cb82a615329e4c177278f136495653c582520e9c09553c38cea484404253c181e203cc3aac7610eaa1c5a0fec2c503f94efe0a5876d0eca1d643218317277b04ac9ddc0f301e21c5a9dcc4452561200644b8800a76f1adc14053b5805a06b40a48229024d4ece9ce87d4a763053428a81288207037c08153af8d261182968d2d10ced20ae065882b09554eb615682b306a14eae15b8372a75310541e4810126f20f7a9d3c27d0d314e963178218a747081431353a181964e7e41381de87fb18bc10c83fd112e21029cec80f02214e6e01a80c70fa94e660618035008e037c3f2539785ce042a9cac8971031126627783c907bd124e2498498a7271acc3dc48478fc2211c14751bf8b8e418a32ac239009200e40f791bf043220dc41687d50caa07fa9c8d36110594e3e1ef938d90e21fd2948c439086e020c0409290a7173f741dc9004a713020c03f854ca70f04440078216a70b4de408053838b024ada9c0c42f081d4dfe35d83a90f6d4df63498462a6f70ea40f5537990e220329bbc87307814dd6360906aa37f00e4328864d237d4dce041807b099d4dc632683e08f9f02343e7536f88361f8a9b6c2a919b544563a78125222a14aa9b5c74d0d6e08b432143318e521e52194c3310e120ca29b4c13f01be13fc08a53678a1e15329b2c6bd092d4d8e8c087e8a6c320dc10c535f8a9a12c420440f581ea1c5a9aec0df02014d6e0fa8210a6b317942a653578c4208429aad33d01fd4d4e3918626a6a313f42a6534f86360c3c38b534d86421c5a3f9c8350fe54d2e3f78098a6934c2c08053478c460fba9a2c0e102014d0e23c851d08114d06408933f900a040299ec00901314cee06f93398202200c407890ea66f080499ac21b266720dc416480b906a202a998c2fd03de086a997c3cd2186198c1f7532b81124caa996c0ff2626044a995c0a326534b1c3fc531d81c605840898813103d4b1e65f8098a363022c04c816110361faa8b6c7130e0a0cba3cdc7810dd61a3443589270f351bae37586f3214b447483f835ea073113c2d385749a13495c99185230242429267ec24f042133d614f83370599336e3a1832a99af06dc638c0d5218131b609a8bed01c61fec4098112974301048b642978d5e12cc14b8ba0987f111461bc58508c530ce05a83aa985b13642934bd589ae134c58544ad8dde0d7a14bc6af0966) (ReplayFast.packedGroup 6 0x95446949bd82720f2427f83e3137a14f2ae3c517025557164848857060d570e31383eeab83108c06687d4ab7f10ac23c840eab7b1d2c32355bb808e04e43f155b984721854adbc1ef03fd56d62d68524ab671cfc320538d80ca017404e938d07c156c61fb95af801a028aad6c0d3090256ae0e0926aab53150c29255a78d7a1252ad2c62304212e36070813f1719568e12295a1828a1f8aacfc1450a81567601d88850fc6001c1ef559b997e54baaccc15701ae2e82acbc7410a5942d612b90b4ab2b18dc23d840aab270ab401950d58d5e43528e3c149238d54f6a9e83dea2cb1efc8b252ab8f124aaaac8c6bb07521eca198c5890661436695d90d92b1f05cc0b79126ab1b1c8494a558b8dfe1c1c3b955898856102aa9fcbed01c654faac3cb5515762d44ac2c66326d5560e4959150ab03248c43392c4aaff15c42b984d90b754f4634d93d0aafb033c93550438e020cb20c0c7150301385e70b905108d6410aabdc6ab0c8155e635586e2a277168c89d55779036200aa53c0df294d4d76099935caaeb43b4a6a8716aae71474094557182960c4c093556f901a23242a0556d997e525a1fec0b708d20ff2ab5c7fb298955a620494ff081903d607b80f4aa5f0224a97527ba4f6205aab3c01303fd55960f78216aac700ec20e916aaac311a45f6555f885a0212aaec08d29ed556e0458035019604d40238096aab31d643b290f0aaaf20940ef5555885611f42045553918a14faaa8c89700cd553e8b5882903bd55363ae87512775552e2e281dea4bb10b40ab850f24b955269b7934aaa8f022caa2c0c723ca54aaaa1c1152a834e541fd553fa126044299fc53d267e2302a9ec9bd0a7554ee31d822ea84b50940ef5539886a0fbaa9bd095042154d601080190862471a310c7250c4154ce04480a0aa63055c06781b503d554be05d8098aa5b10cc2a6552b818e0262a94c0c7292d549e3a385ab29d9549609a91ed0225548e12c8084aa43055c06781eaa94f04cc9a094a6aa3f092c1a852fd834a4bf2a8ec1ab03d5546e04480bb0145546633686e0aa2f4eec09452238f7e488a241c42d08110c560dc848286170c541858716aa2b094c8645511997e220ca8855138e921ed23dbc6b90f6d54461ef800d01314dbe025936eaa1f00640108084aa1b07d415d550b802e007c04242e985d20b6438b54fb837a53ea9aaccbf26a9542603c807b06160b5c1a85507886e11e42878408aa0b012c1e4928caa070b6410842eb82160b6c1758716aa030f34861840929ff1ad432154fd82764d12a7dc513090553e621b814d0a2615329a3c435268d53de23580a28fcb00dc3f254f5806e04fc21187e4a9e7022404c4483829a4bf223bc47709061a62a78c3df29df220c44754ed8d721ee2a75c4450d7a1242a74c5ab25b549362d5924ca9cf1ccc1c98337234a44721c3c387066109de13b8698a9cb06f497e47f389fe044a04dc09b0fe64c7aa71c0e1058a03faa70c5c309da46ce0ef91b30a75188631090f8a9bf05342898128a9bb20fc10d54db806200b41f780810215536603e807b07de00c410854d7826a038c8f68110a3d304048f4853aa9ab14640798128a9a7122404850f381de43caa68c48d081142ce03e90b2a99f08cc0f78200a99b09641288626a9971234935533b82664cea87ac1df21ea0402a64c429091a4a6285ac0d92169531e01d841f22d5531604680a08e4f1ca43938210a98752fc1d98ca8a98313fc5f84c7fa98231fc1de8c94a9830ee41dd8c7aa97f0ee41d78c9698e7344c3178c72a97b023c89354bb89fe31b605e8c6ca973302c2e38c08a96f0d1ca1a54b5809e01448b653ff89aa4ffa514c0af0129288e5118a35071e28a2511c3910726288a624c04f01de449c0b48126977f2efc6248c95058e2eeaa59c26b292a09a2a58cbb3027e30d2a57c38b0dfa426aa56c0c7013952ae161813d01fd52a609994a781be0442a52c7050e2606cc0d68332a9471fbc0ed87e2a91b09cc5cd5489a912338420e8cfaa41752349058c56a9430b1c98f549f828604ec5e3549d862e08baa4dc03f04d55266061949781160262a4ac60b0c2233f2a49c0cd017e2e7aa48c1b5050d523e17e8a5e977f523c5df82c11769523e16182c51899523611f82391889522e01d8039189d5226212842119a9521e0f791a6a907520c3ef54858186032c5bb5355900a4d52a41c8050209520601b803b178151fe1739434a8fb33ec2e38d06a8f7014c306860f085610341358269007e094406c943f28be0212423c6c1108d5136216944ca8f333e42e38d04a8ef1b6c940547581c247aa45fc113117e14eaa39c0bb22d551c64628540a8df030c045809928db1fb40ef546b882e1f7aa1ac60b0c2250d2a34c47d0815519e30a8c2aa8cb04d40895463910e2052a30c04b008e2fa2a2fc14b28bb1c14388860d0c1e14a429384790815125e0558496a8b71c14389860d0c2208bc1d2832ca8b3182c30882530421515e67184ef1a15515661584ef1869514e14d86e4a8a3182c30783eea89f182c306928123fa50caa26c60d0c1e143c206544b9a1633fc2e38c40a893315c5e682c519412c86305860d16322c843268b1c86c3248c4338360a88f182c306806f00da19daa22c1ad0659510e65083bd191151066248615193150fe0ac8085287b0954a1c543ba1f2)))) (q (q (ReplayFast.packedGroup 6 0x1a8c1df83c3066e076455d83a308df17ec599966316aa561c34d917c86b71f1c61f8b01087e1a8c54382a10b0a1e043f3867d08de0e341c7835b14ba2aec0f285fb1666155c46888cf11c6598c8be8b548bf7150c0928597122e17ecad4871509b6130497f840a88df2a1c1bc82a10b0a286c50b930902ba11bc52e80fb220607944258335066e2aec3a183a3065a0ca40e6870f0e260acc15a912f274d1f9e61f8b01087e2a1c1bc82a10b0a1e048bd835f06ca297455d838d02ba11bc0f2967122062ccc0e681d1013e177c23184472bde2d54b3183f5113a11ca182c4d52c6a1f04b4287c7003e2a1c1bc82a10e3e5a342c28289051a30fc58082670d4610fc0fd830510d221b4426913505a603ec2ab846f82ba58ec0cd4305960210fc1448379054216143f38687060a2aec237930907620b3442491530aad11be150878102ba29740f283a30336587cb3880fb16aa2ccc169873525810c1621f837905421e042df838f066e59ec67a93e3109e2124426872d0e721cdc52e889f10aa21dc5998b5503ca0c142a185970d6e084c2fd86490506127423747e785120de4150878122f60d7c1b28a5d15760e341d8815d03ca59c4b0f82cd16662d5442486050e6a1f9a00fc7c10f8e286c50b8385003d0fa62ef84c12bf60fba00fd6570e4a1614b2c826904d6007c1488293040642ec042846308ce0fa434b8695225a44bc15787170ea64f4ab47c2892cf9598e3029662ad1b1f1c5ab568b907e1f5ab01c2b32c051636227858d0ae15a260178031242921464588850a5c31c9497056878ea60baab42c7c715c15a0e1d192fead03118c2338267088e4d1a88bc3a3222d59fe05480daacfb0e14134567b871e4b1284cd103213159e600a8814a2cf074c0e880a922cd59de1d19670aceb136438b5673aa220f02b38c597024a0742b37c2b5006559b63a68646acd71af42278698acd30fbc233566781965442b32c28904d1504e2c8816d282511be04f83f108dd598e39a890a81271614b2b8092acc31614b0355f7855a57dab2fc6b30e8a190ab2ec0e90215596e07e82cea7431f8c9d05659870a1614135949b033e068410782030bee041c61b8467088e44bc03783eeacaf0e140f381092c81024e9be826b2936595a00fc01f012609acb2bc209217559561078266aca7568c34c5613ac26060ab28c03f04c5593e35d83a520d9593626083eeac971114231472b805e060a17ac72b05e95926101826aac6b1f04b1a564785ce098ab22c0ef2ae1590e15892f2ac8316140d1563f887e155ab1ec39f2295081e39582069cd313c473456358f8e58d41bf87c722960e7452e563b83ca2972425c3bf10960b3ab1cc44522b158de35b8648ac6b05ac52e563399ea212c1df563188660fbab17c6632c5b1cfc3214207a12a081c31353e9872e4fa2b15d13310e958a603388ab0955589e39186630c4d212e4258874ac4b054c085562380a6101401956218c9a2d52935c28104fe1af4935561f845a4eda97fc74d25fd024e0498462ac3b013c02681d4ac370f5c2715619a27208bab0bc051235558562338463008244bab09c02b09c558463bf84d51211420e2cd80b503a5081e1039082ac1f05ac98351598d7a4562b06c3932bd94a4e89184d72526248ab05c14b025102ae0558492ac13039c09452638b2a498ab03c1e5033d5816399891f10ca4474341917aac0708a40fc56018d064472affc4490ae115f62be95fc860b0f0418283070e725442afed5fb284e15be2b7857109c2115401955fb89be114c2b655f988921192afbc20303f157d63888698abe705ac96c50bb898e42eaaf8c7c10e7a1eca8bec6b726d608b4325917cabdf41c49b595d9885e102261fc4b1187d4fc626c93f099fb09ac67e8268a78719cc9e14d098b5a3422680c6051a01568e34b95d8aa7b107ca9e54e18286538299fc13f267d541620a9504813708cc04d42eb82a20baa87ac13b21e94d7e215935ea77f18349df525b80a6496a9fbc73327ed427e1c2909e937b10644de5525884e568aa88c0e32a494f9e0619510a73304d49cc53dd8d524f72344c68927cd1bae33f86eaabdb1a84a0753938e8e4e4aacfc4272b3d471e02791c6a9c704f4a71555d81825572af5c0c5013153de06094f6aa0310a4a8047f382721fcaaf4c0c129e5528611994a0a9870cd4a6155e782760402af2c0bb2655126620c8498a74b08e49d241fd847a07f2af1c37d213d4cbe21a932e8797181c1e555c7829a571aad2c2532b495656217959486630e24198535784a64d5aaf0c44b0129540e1289502a9f31764a7c553b849a54eaa74c74729d14c7e119931ea9970704a65539782a24e5a9b6c34726d92476353891ca68710ac9a1532782964c9a939c72f24e518ce3978632921f04cc487490d8e5e2432483c747120d23ce1e888f2abbf1f1cac6463d808a18f2a0ec429283957762199450a53310a494c4475885611d287dc42921f5576e35e80b5050d4fde1ca93f72219576607a80930305564e1cd93e8855f0abcac955d7a25e46440b78372abab5754587869b161a2c44a15c58928555756ae8838b162147a609f91e8aba7182c86755d1852a09a23c9c38b0f7a1e4aae7c38b0f25459639e9164ab9b078c0f08084ab9711242c08570ab931f6488e50a58cf219f485253938d664e4c28e864891a7) (q (ReplayFast.packedGroup 6 0x2b643e2878cad7713642d1971ea7e70a7c38f8908a7df2af422296bb15b50ffe092874f0b5a1af405a83a303aa4fccbcd82232f3a4fbc29383ff0e2a0a14481832caf3b055c042842d086e124abcdc3a32bb54fce05a86bd01aa0a12917c73327e52a2e5458ad90d425ad456e4a8bad6a2b743548abd016a16b491749af892226bc24a4a8995124bbc54557998e7a1ee2a43c233290d4e1e409883b270d5e5e09681270e824eea8d6c1df235a52a2bcac4330082013406888d2af271d942868716af233ee472784ef1f595e3e1bf914a9fa30ed47e8578d8c0a4f8abc5c0151042057a8a5c16b229546468a2871323225dfabc4c4b30d5e1b7abc3c4d723b95e168f29498af07037c3f25781852a59529c8c23327215dfe3c496e4aefb1084b48566b8f0e59aa867c787219d5b66398974a8c6b1cbc31a4c2d8e8e5b622c5c58b1859540e0fa9502aef701249d9530582724c121fec23907f9458609d87e48b2b16548b056bd8e8a5af28fcc4c508c6119c9be84472a7247e2bbcc6b123f11ed626286e486cb233c46a890b23061a1c1b247298f6243443da45878712161c3945777816a42b2bbac6a309421b0abb9c69f0d854f96046931c8faf235c3eb47c38f864f92bb8c13326595dbe0b681cead4b180c3028b372d4a2ce29f2c59527c94cb606f932ca6ff16749bf573982da5ce2ba7c74b2e9d5db614a8282aed721649f6576986f20b32976c86722664bb2a48c1b7292146be35891aeaecf1274371576589421b1abb1c7870c1a1adc8675761893a172245fc139117d5d7e4648840aebb129423652eda5da155a3c8c69308c91ca63948790acf304e4b3c513b854a1e042bc84d522755aee3c196baade35bc4ba5575b870a287aba8c6bd2ea15d6684994c4aeaf109c3f157558d620a541405753a30624ac436913509ae44743408556a72307bc9c88200aea302d4141574f880e14b2ba6c4a10b915d2e354911cae9303a4b1257478d561912ba2c6a10d5228eaba1c169015e074aba0c169033d5cfe2258462ae7b051c09556bb8d7a5aeab9ac0212e695cee085807f04215ce62c0819eae6f4df42328431099d5cd6035810aae67095487157318d421aa4579572f809e01340e64b2589aa134c592572d829604aa89dd18d25aa249433f890a8aff11242bf913aae571f6489157298d42448a96ac77f0f32249496a8922ae4f440c194572584ee42b28cbc90b119e154227bc4f7232e1542b91c09f050d5c863d987b50d7216d2b8fc58128195c7624e84708aeb1c54b3784530ae95c6e1f583d8ae3305d422a85748c6b1a9431a55f98b0257e2b8bc69b0d195c5606780b6ae271d3c26c81250b46149ab37c2b32cdd5c4605e81deae1f114c22a949b00655c362c18386ae171d1c38b5709889e5c223dec7bd0f195c262d3857082cb168c0b242dd85ba1c5a2b6c56d031e15d2b83c5a12c9d5c16296842d249558260a39608ae070e748175701830e0752b7fc66125dd429e1d190a6add75bac56a503b9cf6417c277903aa1df0e3487752d5921644cc96a56fd8d5e12cc37156ef8efa5bbab6ac78110ce5b52954d2a912015bee22284b322b15be61d1902aadef05dcae556f5874643aab79c7870d62433ab78c7d923b94fb643493ecaddf1bac37b890b23064fb649293ec8dd71a1c37556edac22248ab75c37914f95ba68058ff909de3982b73c43528a15b963588698adc710bc29256e18a4e149426d840aabeb1c34afa56df8f0a5b7635d8698a0db16a483656db8f0a1aec86756d98b5e1ed2b6bc5a122c148063a483a724015b563798908ada70e14ae856d18b525b0e0b695ca86fb0aac1be96c2ad9f12ccb66c44508c15b2e259964aa1b30e1415590d904d6080caeb506d874e41b2b64c1cd0f56073a260c0df02661302b63c3a929db16c4a7656c582ae07aab61c39f06dd5b062bc91f6ad7f0aa4084834505e15af63598640ad7752bc34c5679acf2044a95ec6bb07524af2b5cc041007e18a2b5bc1d90331464e1d09192ad6b1d1c2d796b38d760ea43dc56b180d200cab57c1f304cd5ab60a8810aad5705dc1be819ead53112461b56a78246137407c56a58cc24b32b51c807114d5a66121954eac9b118cb26846499eb0cdc67a838f2d3145f61d1917cac0f16141c29606ac73166cb1c56a1859e5a7e07d819aa4eb0e1493a569d855e1c5ab31c4d32cc51bce34386f306bd5a6e3e687eaad330efc0fd96978512099a616c5430e8230b2b4ac10d04260ccab49c7430e4a0d1c3ba56918c2a0f82b46c03d03355a16212954e923305dc2248918ace30814a6d5659884a12aab1cc4b12c71452e1ce914aac770aac8a2563583f633d2ac3c1fb04cd50961bb966491470e7484147cf818212ac3e788a2a5e70ac41cb92f2a58320ec10d4845851e211440a5219866e0b3a8e6c64b26d5229602880530c9120f641e881490cb2294255485583e60cba427c6bb0f71212e05187e7a39a077a2fdc82303bd130698a811088df038407f435b81c204eca124305806e00ec27d401f8f921f043e38a1b142e007c59e84490f0e1614afc84630bbe130490c95fd2bf60fbc38a82052ba6099c13881f8803f0c1426a96350f825a143e3801f150e0de4150871f2d1a16143c08c3f16021a8c1ad886b10d22194471887314ba17ec0f2838d071e11bc55d45fb9602) (ReplayFast.packedGroup 6 0x1db4bee807708725f44a258d0b19fe07ac2e08d151a1e06240d881b503264962be8d4af168d5ef60bf8d192492182ca2794af16a1513ea5b8c590c2a5774671417f8e0a1c4c37e97d1286205fcbee97d90ee65ef421d832b065e5f8ca2797e5835e07aabf1c7050dfa1dcca1985dd1a295f86a5787caafbf1c1438887130e161bf40d781a924b15f66a5797d8afbb182c30697db80fa01ec33b57d98d3e1f2abebc37704d11a7e00f8b2282ff183430597d10c965f0c382868f0d2a1bf414491fd2f9610e42178435087612543b994af0f96117c388860b0c1a17540bf8b5116aa1a6c34f86c511fe444c580891d166545cea139172a88b055c06787050e2607ac0d99444afab0e0c15157d38d823232be7c7050dfa5f3abe8c7050dfa52bcbe7c7710eea1f2c2ed8b211a255f363b887750a861f2abe5c7050e2609cc137832aaf93039c9294c7f98fe308c60f83b718395f1e34a843108c55e166158b73180a030c09d9784af8b0024af357c3a95e2d5abe0c773087647f2a5ec0ef29795efe28a8490af7b1c14305860d0dfa09343b997b9887619da590c01f16415c7600f87caab7b10dc26755978d625c728d1c437234518d68bb91290c69503639796a8a7c31d9487452ed85ca0d42848d66f212145be39e87c127c1446e33986750109191e4d486472bbe2662823d0531c3611ac8234993a0b241342358e228c8f16fc035806f0a9a191c4d489930e825ecc38a85890c8e014402790671f2e3b243b58fe5065e0bf44be49938aee446c4cb85791325446e26c940ca117014c02784d92b2d416e3a384d92f6526ae22792ec933b1ae4222849a933701bc035854c8f7b1abc029804d088a45ba323c64713225ee4035806f0a9a16b449c46479352191cbdc899900d601bc297854d13261ef44cd85c911b644ccb6089970b4624e24cdc7230aee4aca3dec49d0942268433687c522361b9c13090b68c8f11a4bdc806900de191c26789a90f8a425c4d446479352266cbdc899900da01bc32389ab2f760a8c3dd87bd134219dc250864d20b51ef639085890f79191e4cd909712725ee4323899900a601442d1899713261d9cb5495bd0e5e2672323c99900a601444ca925f0ece1f143a889270c8e268447182a30d36422abdcc5db0ba25ee2bddc6b30e8a2292bdcd5cf135115be2168437092105eeafd817b0add5ede33295b2ae3b0a548d086e5013e5c72a8ac03f2a295ed6399839324195ece02780530a59028e93880a2af631d3c1598716a24b05b489257af89fe3b32425c08910955eb61dd83b51fe55eae17e821aa59f039c967555f80a6557abd4c17706e15c8e109972299cb10fc47d8ce522213fde0a594e49cbf3fdc72f84ef200d5e9e4618540ab5f019c3f188970ff656bc1fc55c5866e5712ba9c15d2ced58062c7857ca5db1ae424d436789ae5d4c9768367124658029b2c44526c95e968a191290c655e8e42693ecaf4310ac20651118e6a4442b4ec7250f0e1a5422a969caf3f134c39896eeaf3b41fcb6c52a389aa4a8abcdc4510162126ab41c1252d055c5e3019716abdb0e54af6578ba26a24a446a91832a450f4e324864307a6576215bc2b706e95dce1f584648aa715542a986810dda4472888c6a722215d8621f8554aceb1e1cb3a574d8e4a00fc01e82f2892f12d424b4ff59cba13c47fa437b86f60992b94c38504c51bd637a8556ae3f0f6c230557d834e55f2884c3f12d79246eb899109085a246a950d15325415aa6b6087d90f315a569b58aa6ab930e4c46e5523872212b68a8879d0d0612b2841c1e521055466b4a8506aa2716a4b5953fb810207aa9f7d41d2d9d4c560b692aca4c3037c0999314a2771ccc89d52298d4245428fcc64d1239461e0ae8556a1ef1934bb9508b8c9a5dd256ec09321b12b6e02580490c692b662c291f88f331aa43cc4901ab9224023c6c43f0f19267e2ce899e95a71c8c356873d158928be2c0859e8af71ae424843e98af65aa4afc909f07d10a8e1518a2e959f10b42064ac98e821dd2562c66d2a32490c31286df230e1dc255ed30b26b9299604781828f2710e4a9142a395b60a8caef8ad28f1b1aa494944f58d424a4a221c7c50e424982220c5b121ed0a8e27a915308822b644ce8ac9123e5ca456e8adb0e421eec9fd878d24ce2b3c2bb8ac50b620a8a220c4f5123e454c56d899d15922b1439087c50f1a49842bb8acf23ee23ec55e868122462b742d89164854747dc55e40e581ca0a8c22084432f1513d656d8ac509ea15e4567816d0716422a27ac99d15922b1429884d311b222b456d8a6509ea0f6c2c49229159e172424e845f087a111447d8abd226a12844948ad924be1e4c56e522995b61624224976108bd299656d871f0662299281cc16d20712a361d48a8b8e7a213a4cfc3a72a25267656d8721133e267494a8ad2933f26743e38ad2933b2b6c4ce857f159d26764ce852f158a4fbc56d87212d8215e48a988d92e9a2b643e29228933b2b149f78adb0e825ad456e8a8b133a267cb8f871509b6136426e8acf2d8215e489a9153125223648a68799071a1ccc5468125066608a401980af02d207340ec85cd093a1624b9f571f958a4fbc56d87412d6a2b743908a8b2f3a2b3c21f96c12f36234489a889f12521e643998a8d024a14a41f8846d09425c7abcec57f15b55e6e2c48adaae3f))) (q (ReplayFast.packedGroup 6 0x57743b7465d93e205fcbb687b50cba482c0be95dd28a2104c21887c9164231d462b8d0719f6012401c8d130b7e178c61e8143019645ac00f9470974b165c9674b4b8102020c1a849f193e205fc606808101060cc41a849f18f6a05fcbb6860d16aa05f460684310852340c5a595dd174a104c03e86bf168e286432e920b0e0a1c445918531166614a429189f1168206c48604d03969e339a5a0cb41185d3036a28817c96972d5c3e58b4b1a312f265e48427084a33ca5e4cc0d1a0d27c60a185c7019627c48dd4b4f99f618bc6354b41983218bc61e4b1980de5142501cb4f1a3119760be95dd0cba4a224e6c08128a119760be945102fa10c494a8251295e50d4171817d0f6a1a3c3e5834f14364564218931a82fb50f40be82e3286905f6a1e817d0f6a05fc347860b0cba273458e82550dc21f145a849cda3521dac8d4817f0c161974501976d0f6a482ca45943d139a05f435f8b19003e2d04976944717922f1c2788d030f162d425e4c4ef09d214e45e4865f03ba06545d95447a5da2f0466c84ed027e337432f81dd032a30aa976c421084e336232ed1a9139a05fcbb6945f287a5ef458e956f252218bc20d817d0d7e197258ec15125d91976306817f2eda517c3da920b163a1dac32e944711da313c41b81ef04315ef64e6817f2eda517cab792910c5e18343da817d0d1e095437087c516a95db63068611284155be0be94758d2a18343078461085612cc205529199a6185462851a9a87a1ed40be868f0dc2098436f80d904aa05fc38292910c1649240ac8a052351519ea3f826aa8ab1b7413254478c2a31542778bb4a87b57440be52d196e62de42778b5ca5131ed49244b4f98ee18bc67749cd8f6a34643b5817f287a27340408351070a2d3a89bc17922892d3ea1e817f139a02041a88b4f0f6a341c670817d226e0b9c96849cd8f6a3384683841f007605f40bf860d0c2208bc63a8049169e4a24a2a944706a24bb415e82e3179a315c09f84ef290e273405c8084a88f1ed4a2354558c1a05fc308822f0f6a4a248ac944782a24b465e684ef16454a26347804d2ed94566a4d8085053609a25a7c7b51a321f140bec17d295e50d415e82e70f6a2d3c6708bcd1a321f2c3b585bf1a0e107c09f84ef2ade04125a7d4af2f862d2e305860d25a105f6135817d0f6a2d2c3c5818f032e1f2c3b585bf164233846838c1128ea2f325a5c17d295e1f2c34a860b0c1e593252ad4551765281668c8ce30c2a31620bec17d0c1a05fc3088255045e1ed434a860b0c1e34646718c5918ee18549248b4b0c5e33bc52a9289140a102ca2691589403519c61e417d8f6a05fc382868f0c1618343078d1919c63164646861514022d3c5a586c1249233fc0ac929120e6434c63b82830c5e51a4677417982f205f489347b584b21ed4a18860b0c1a4a0421c94472fba477e5d09456990f5ef46434cd78e26477a3dac2950ed2335c34787b499af335cbe854778c161834a3b4cd78ed21db4306817f0c220964117868f0c16335c140828701a25fd4860944b28ef10e4a3b57f58d1e0a04aed942f2fea512a66bc7690c1a05fc3088259045e1a3cbfb8cd70db60a0cbfc81cb1a295fe6347860d02fe184412c822f2fee335c36d828301a619cc3b4876d2ff2517468a84810b755fe60a5950f2ae15ac60d990c099af5fdc3b4876d28965ac466b8d14afef1da43b6860d02fe184412c822f0e0a1a3c30592812fba4a44a2590c12feb524468a417fa95e05fabf9c3bb19595fc665f92deafdf0de457056b18d1e1b8c3b486e4a8af1a54230432ba8ae2f3a0bfc17f065652dc907567d86964f0ab10c6110c1e01c4b58544585c609a25ffcbfd17fe0ef45fb432b82fe0a5419582669ccf2e2c5ca83b917310cae0bf87050dfa0cac3b987750db259f4a2c432b865600fca5a817f0e0a1a3c37e8e670ee21b8c3e4949504c25112733c03f296a1c1434786fd0ce619d43b394530dca021491a916c865705fca218e670be60caaa21c7050dfa1dd436b87729ccf05fc73397ef0e0a1bf4b1087710dba510abf7cc3d2c431b6c36b9432865700fc21b94b50e0a1c4c06b8157010a091cb10832aafdb0e1417857eb98ba18bc64d57e98c1a183c28a840cafcf0354bf2545f988a1854633544f88625142502c60b140a280406c82550e0a1c4c385860d0dfa10ac8d488d328be496a8efd58f06e5399e325817f0e0a1a3c37e8a1b142e513c36f86e11cce1dc48e480d923bd513e0bf864b142e286c3e4944f150e0e14a2257e3870a2a1a8b6c7050e260cb4136916ca8cf519c60b5445ad260d1c14a87130dfa0bc463f944527a65f660c29252ac435f94197544f8c160af40bf87c90dfa192c38287130c22513c3ba9621042243e4041807f065e15340928a5cac43483c0bf544f82fe0af4a1a920ea5a358845a851738d2a1192685c2532a2a10ec9684afb8c22183c8b9417f8c1618340bf8d0b15f64a0421c92958d2a30da596c6fd25292bee0bf8d0b0e0a1bf457d8b2d0ede1f1c34f4b2d8ed6513c68c4afb86921c1434786950e261c2c305860d0dfa28045028b4b1632007c92485490a86343492d8b2d19de0fd457d84bd015a1252685d7e11a155ef65dc84ef1901343e03b806f0e0a1c44389870b0dfa064c0c492589a1705fc38287110e261c2c305860d0dfa5ef4a2394312502) (q (ReplayFast.packedGroup 6 0x337c510c5d90a990a3e5f3860d0c1e104c1478a210eda338420d8cd3081a325e27e890e9443104c38287130e16183437e8cd908325174510428f992e335210ec21d19920a3c6408b73291a31963fc8843817654ca147c21d1992052c6328c67009200dc347860d0c1e0a2411a8283038a04b4093802719520a3c03e80ad019e034c2058c2b19aa334c09d946a851f31940a5821d19921a3c1448283038a04b409380271952319c11a8049108600dc6898c2b02760a3c3ef4d138296319410e8cc90d1e0a2414181c5024e009c05b812d1952319c11a8049006e1c140f585931a2633648b8813f08fa1f7c2118cd49a27164c34786950be65efa654c7050172033406480b719aa30ac240847d03d617cc8b8428f8c1618342098c0d19c24a0435f828e992f108ca44876d19b108761c6868f043a0a02626c1ad03d508761c6814b18ce012401b87050d1e08740bc87b30f721da46268ce10ed608e4af88cd9027e1f7c64a8cd5050e071cad6918b2f0908766718255071a052c6328c67009220e401b860d0ed2313467083510ed608e466c813f0fbe02e464a8cd5192e4b5c669862f043a0e541514c978c1a183c215950f0816576c0934c95818e2dca632cc6518cd322606581de98cb319455ac239156a3382632c2f7107252dcab28c4e98c30c5c17b94a917cd2f8e02482390fbd2c86024804718ce0c5c5f34ab58ed2338a0bec1b1025902966718be3014a04c40a08145026e30ac66c8be70bea013c073817d035a462a052cb21156a029411b804916e600d43ef87d5197e20dc10b800b0131315e0248c4f291607bc93e4ab597c600f434a82f705fa0be45f38cc9009e039c9679127038a06ec04a40a5846e182c306841319c631345f382fd156a31345f3806300be104c670948925da106c06c86dd0be2334c267846908fa2e6c05293870ff52f8e19a82f117c60bf45f38bc1189e0b1409e948100922c846719487189b182c3068413181a2ad46704c0d88264bb420d8c03afd2334a178c7130dfa0984178949497c72f0409e8237189e216e0f782c5042e20dc42d8340964308dc02f805b1642313c0f78be31902300c6068c2b106e255410b8be705ee0be462681491992039c07797e7035e2f0460285bf025a13f4a71880d119214fc66c82730be62e6c0608cd4981b30345cd80bb16e5313617b82fd05f22f9c6648149035e049a606cc031856216c5908c4f00b608dc1398cc905f20eb41a08cad058a06445e04c03876602f4a468cc896432c846408be3818a2dca590c3350e261bf41309495195a2dcc17883b9075a031c05d8c2b19c6332466a8b9b029e17dc0d9918a956b095c36c8676956304ec07f4aa1aeda2f9464c8a35877a3202510d25b19a5255611b82fd042d24460b4912682ff52fca618c9482fb00f4bec4179922205e41c6817f156a05f45f2826682fb05e41c6868f15620a1c55c8911154205f43898a3512aa28841ba8337297a2f741808c5c95731a3cb0b4ab58d1e183485f949505012ac60bc8aa1156252bc1c78ae0956305e41c68713220d24460be87132e9a52bc0bc838d02fe1a3c3068911217e0a04143829505220a4c0268b21286242d48ef491182fa1c4c37e82f32e9a2a840bc838d02fe1a3c488805117ca0a144bd8375156124460be87130dfa0bccba68aa102f20e343478281050e01344bd89111563041c89380af146b0e3c51a4aa1954252bc558829516412a860bf94af15622ad436c87cb003e2a8255acc03156305fc3068ab50c162ac40bc817d17c6303455c8ca107623222606c179071a05fc34787b505012f8e0be8179071a05fc382868f0dfa0a043da87709573193455c87c5157505e60bf8179295e2aea0bcc17917c6300e601817d0e0a182c30786fd0ee21b6ca9c9456980705f45f4c7050c16183437e97c10ee12f963068611049208ba4f8c9f100a21a3c1ce91ab13e12f8e5f1801f295e2c8a5f1c179295e05f438286fd0f961b7436c87752bba515a590c17d2f9d27c6389913692f356743f7417982f252bcbf194af02f225e41bf8ae092f700f4308860f011e03a40194979857a25e40be8337194605f432594af12f61c1437e87cb0eea0cdca57817d02fe182c30695dd16aa2d44a2090bf28ea5faa4bdc35302fa05fc4bd8337192e0eac0f294330f922c824bdc2bd12f30cdc0be8ca128b2099a3dac60d0c221976126822e82f325ec654817d192a19744f88179243a335a0bcc17f02fa05e464a865d12f2335a0bcc71306e6325432e860d0dfa5d3417782f102f242fc3da49f193e22f945f1817d192a19740bf83ab037606bc0e28c0318fe308c733808d04da02f463080a10ff620c45f49495263e31325f4c7130dfa5d34be482f097cb05f464a817f0c1a184417e8c611e7e08ba4f8c17d066e325232ec04f00a219724bdc17d0c1627c45f2802100d639944bd810b177d2f964f894af142e2a1c1bc8cd715c12f662c287ca94532f645f8862f17d127c60bf860d0dfa05f438982ef217e1a3c30589f100de013414194af052a47f4be749f193e205f4389974d0dfa4f4c893817f0c1a0bbc85f82f10d2a494c1348a2904e64b3c64b8c6505fa2f924f8c17d0e265d3437e82f101d2449c0bf860d05de42fc047817f0d1e563c0b483ab050d1ed6967865d97c60bf4630417d8f6a05f432e87050dfa) (ReplayFast.packedGroup 6 0x2576052860b12ba2d3ca0e8c2e969f0294a278b4e9223059c4884b4f98ce0292572c60b283a339a535c7f12a5d25760528c811932513c4ae89b18326315a4aed6e7289e33ec20d83f10d1e027c5e289b112ba055453580d5050e01048698be508660bdc18b8cf317d64da44088cbf19b929ae04f868f05092576665869507e21a3c04f8495193a25741d88c8492bb32745e280410e0a1c4c30686fd05e2314c17982c514d625745a782490eea10cc65849b1978a1a54347809f092a1c4c30686fd19be09b468189b1193a0bc462982f3058a29aa4d8c60d136203545e28041120610cc6798ae509da33dc2c297df2181337e01b8cfb008a027c642949304865774679813f0fc61fbc66ed52f16ed3366aee8cd58e0a1bf43ba4cd382665e0a664c1492fc91b6e305860d0db532b620c95a09933513c61846db8db647f264ac3172ed9320664080c126562d8a640c0a5093a319e04f8c57032a1614a2880811a1e09a48c581b12bca2dea62bc69508c5313e3d585b898573464be98cfe981b182ca0e4c05a126243a601ccf908d633aa5f3c14925f92f06967852896e710b4bf44ab982262064464853e956b02f4a36952e95431a5422f40a5814a2f0401e8cdf157213f45f38cd918062a840a380e70a3a334c025841922e606340c98c0518562dcc9298143006a030c0e39499024e1fbc46187e30a7e171c66a8ce3156a3264a3f83170ed2482a601c7050e22013c029852897cf2ae466f851315412c865a18b1b0af22ce255cc0a517822ae4b048aa197ce45cc0528bc1031a064c6028aa118552ae666f80a5178200f434a8ab9009e051c07394e5038e494255ccbe715722c846024ab999be02945e0803d01d205a40e18ab9224d2c860528bc10d2a2c845cdc19308c92c86615869508ca2a8609a80e3014a2f040cb8cad16e6022ca4c87ef0fd6204c418881b0222057c17b837907722a8464c8c6728fe4c7c6274a35886e15324bdc0e7224d211e0e385288f6b01344bd421d8c1a183cbd040a5814a087464c80fb048208f464082f1189d02965b980a517ce037c0238a3519aa087464c813d01f600dc06387b501fe0af41628c4f05e251646408ce12912211a3dac0df008e335410e8c99027a00dc306860f10062024407916b0826522420b8cd3081a13f408a82f705fa1ed463340a5946a335405280371642087464c813d18062e6c02287df197e54bc5b94c03946a33540528c0310122c84027821d193204f401b860b181a320462b8c4f007e52f460280e101fe0af487c945918ce33845f18b73197e3cfa62bcc03101228d466a80a51642087464c813d006e0b1407f8005001e469a606c04f043a326409e80fb05e2313c16294e301fe301406e94bd037201ccbe58126814b087464c80cd018232045cd80a51819300e51a8c95180530361378c66980700dc51a8cd51642087464c813d22d6000c3f8809916e52c862098423082e300c66c4a35843a03ec38986fd2fda087464c8c57185628d462b8c2b043a32646068b21173530361d9827319912c8662b8c2b16423014070821d193204f460680ff10061fdc630c0bd2989315e10e8c9901ae31840528c6717ca45b40a48c5703d606c466f4c6196423014070821d193204f460680ff10121fc46408f3f16e530365908c05043a326455a813d01f600dc38287110e261c2c305860d0c22183c37e82c5189e00fc178821128b2399487c8c81010633846338b73018a0124a4b87ef0fc64dbc6068cd328d24962590cb2118c230aa590c21d19320ecc1de8cc9190209b40528c66956b182c3068231048a09046708c810db610e433b421d99c62ad464091071856032409d8e67164200dc3b48ce1048608745f38c0d22d623143b58cd922b2337427685c30a814566640818f2fe532a623483f6843b441c615813b1cce087440280df26ba03fc15e9435189e0b1c656818f19ba13b4654513784864dba883ce6718c31a540c4846498af17dc6714ab596e6087465f9107156a53cc5cd4ab5a20e3184a2b947719c2399c10e8805009a2ad40478c4f047e44dc615813b01fe037406f912717ce01cc0dc8c0d024e09bc17b8c5718cd44dea3b87050dfa05540d3918b0be617dc3b7510798c2515c06c8e67043a2014382871100b6030c05d80ff18562e6c06e80df02aa069cad6808f17ce462c05b81290be611f42914c619cce0af4a1a8c4f058e32b463080c3030e30aa630c21d197e02640048c610ed6338a630c2bd286a313c1638cad28ae51dc670823f1cce2c8466c92ed027e1f942768c609ccf399c10e8cbf180a2dcc0708805220e03fa733c21d197e30145b98f3f1cce3202883c05b292d3cfe06294969ccf399c61582bd286a313c1638cad28ae05546028b73043a201465f825506a2525c05d8b9b04de52940ca918b19ba17cc5c68cd89ccf30145b9821d1a2732fca4c4b2180922c84bb68c6699531dac66c4ab181c22ac2630c18f19b92ad6026821d197e00fca1a82bd16e64d54a4b8133180a52f45f3428f85ee52a210ec811043a3184bb6421d902200dc6338049043a2f9c0998ab5051e1f7c6548c95992a3352654c21d17ce037c6548811086e10ac6898cd880274e94317801307f532a610e8be71022037c38287130e16183437e8ca919b2517492d8d138fe6334a654c21d17ce20440ac890f09fa))))) (q (q (q (ReplayFast.packedGroup 6 0x30c4bd8b5f00be521405e8b5b169e09bc5b386db16fa301c5ba862f14a2025c1e4804d01721c4c30686fd16ba2dc427f8b79086e234c1788b6b05e645b45b282c505fa2982606d5ad16f52dc6aa0890e92f7030c5a794850db62df405e8b5b04de2d9c6038b750c5e294402694bd12f5294604b860b0c1a00fc52889f692f7030c5a780bd16b609bc5b394850db62df46038b750c5e1c4c3068b6112f62dbc1b982a306aa09cc5b84a518c2a2d924bdcc0d007a25ec0618b4f017a2d6c1378b67290a1b6c5be8c0716ea18bc04b826116ca1854305860d015e2942606cb4f2d6e09840618b4f017a2d6c1378b6716ca025ca4286db16fa18546038b750c5e182c3068a51038e2dea605c05f00ba235c32d4c0980a22f94469916c9787016c02f8bc2980f11f45fc4bfd812e0f6c948862f28bd2fee39982a506cd2fe6306860f2b111b6e21c86da97872f0c0894bf187920fda5e3d27b02212f0e40a889307ed2ede1218245047e2fc463d4bb5997e2014be2809895cb030ca7e89b1a616525a4aec41722d5029620d916a812f0294aee80a52dce335457280971a0e2f0c11c8c6f296e5db204bcae5178e08e44d88cd5014a257422e8097176a31ac2e38bb6976b26c45728bc7047e33541218bf100ba32545da4bf1988e5114a1a4bb5aeda0bdc13794b7176a2d945eb8b8f2a662f2684994a8976f018402e8bb716ce482ca1a82bd17912f1e4d88ae500c2017466a80a512ba117404b947d179a2f1ca1a82bd16fa2f269aa9556978f018402e809724165db417b8317235a2fc24d8cae519aa02944ae845d012e182ca3f941d24160634bb6831717862f1ca3e89b0978f51fc905976d062e0174118823f182231445eb8bf90b8e54425e1cd07047e3152572ccd512ba2b945c4d47f032e09aa572cae5181a33a45c48097014a257422e8cf30196341ca4f8bc7006e4dbc67d4b89814a182ca0e8cd5066a305c5728b79012e02944ae845d19e6032c5e48b191712302ca519496971302944ae845d17922b945bc8cd5066a305c58c809719e6032c0c6949f240d2b9604b8b8903ba025c5c48cd5014a257422e8bc9181a2c646718143178600dc3ef8067197e201444b80a512ba117460680970b8e339ca3c85bf02860104382871116ee2b9404c952f0aba00240068b9f2bce0134a5e81c10a6214a465485b49787025c5c485c719aa02944ae845d1792303458c8143066a338460b8b77176355b43ef4b89814a257422e8097290a2574052845d179233546718c0d18122c6404b8143066a340c60b8cff0fbe019c65f88ab292e2e245e1818d180d2e2622e8bb128fe33840c684af08d62fe45c486c117fa09bc32a8bfa976311a45e28bb1095e11ac3608b8517962ee4687c0d12b5533fe58c809702860cd460b8067119233fa681c95d014a11745e48cd5181a2c6404b8143006e1f8c67dc82719f533fe04b81430c1a2dd45bd8b810baa14fca5783f5168533ee0ef809698132c6404b8143066a029422e804128a201bca428c170fbe019c65f88ab0956339c5bb949718120264a9790bd173e13fca5e8bea982f00dc01c8035182e2d7258ccb19192a5182671c0a50c16507404b80a512ba117467d80cb28fa050c5e48ced00962df401a954e99c32f140c68c08981b30340524ae5812e02944ae845d018652e4572808b006a5522634c60b0c1a31a266ec4c92fb9336612c8ba098d3510c33b4c678d1e1834308824b045e434c18880d923b13146306861128fe482c628822f09fe0c5c5eb4c1796ca51fc5b54c11848a08fc64e947f18a525ee027897a9807108c25591b90a752d3e06480c316d12c66025804918d125764ae80a4939b1f9ca6249b1982233ec5f896671a0e53046764097814a025c4aed7c728a1025e04b8b4f0bde02944ae819328a20204067804d008218443078c0303d602bc019495d812e2d3c4ae80a5136217bca28807d0102343c60b81ea936326c42f18ba8936326c44e68b1919ba07ac02087050e221c4c38586fd18ce496460bc1b1175126c6a2789b08f6b038c45f409792ba0294305860f171654e4a278c3d19b2305c11f80390c1a1844618842519c6577461a8097183a338406687b5106256ec5e98cff0496527267fcc19263e0af488147b58f6a2fdc3f78f3f16c5025e6188097018e2d8a04bccd904de338c3da8b63183201245fb8c3d1862109460b823f0072022c04b8bf701163064aee8c3502722f4c88182bd0135338e61e8c31084a2ecc5b180c719c633fc09e813f183e5e5461a4cff99b2305c1378c19009230f411f803900821f7c65f8cff292e2fda67fc26f18320134308860f011e52f40198bd301ba5dec67bc30104e6309a671ccd904cd338638286fd0a5e1dd266cccd9187a513c618943528fe0af41718bb32bba30d409f8037084a2d8c13480c726aa2f8c1378c1899bf09648714cdd8d2a035c2314b4f814a57745a74ccb88fa43ea64cc7110e2606b40d380f898070134388871303d6319c0d680f8969f0294b73924892bb0294305860d0c1e257423490fb169e5144a9c95dd0862300c64c85e32491326605294510862183423490fb1806183c3059539010201f403795dd013e02944d880410e0a1bf43ba87050e221c4c38586fd2182319c0d8925899031774b624c67922207aa5a7c60d08d243ec617846b1931) (ReplayFast.packedGroup 6 0x495c090852c941f406c701846b2041282620e8425206927f601b80351a5927b64f68f3707623c8a4f6c3bd1fa1279620f83de93af052c9479796938f06ecb2249b580724c324c6c189030e052407781a5024e2f9c04780cf27d202dc2cf818292e704e408940b3816602524a7c0172176118a4a1c017010a234c12b8770926f005c06c90b511a61dc2465c66d26a5195600b804f23e1103628a863f005e103230bc03b083a4a322ccc73d0f82166207ec30b0e2e0b5c91940778e421f1c9364075a3c6077a01fc721007d01061628e4e807f1f143c7403d8d565eda00ec29f0031005e01f8b791286484401e801d155a005c020894f2451010649388e3008101ce8d2915080831a6c00b803f126e5a5c4d2403d928601cc03a835100ee26d4493892512462394471884d10b226344b980170e661a6c35088cb0e36180c3be803f00820a7c19b97b527e600f427380fd1ece185c6c28655058e0314a73403d8d3600f401f80411c7e394c167861506ee26941449650936b005cb06898d955a26324d2c6a10d89253e1c889a52c1e253a4b9caad12e5250e5af8aad13f924de325864d26d62822465caad138d1d360238cd28b0f011c9374077a4220072038d3070562453c116874d2bb6318a00ecaad141d006e5c284648033180c8e74017942e232c00b80190036488449b401b8e7a006c96d893680371eacbd489368033232c4da835300e601c446586bb002e45bc0f5873d00ee244c93396d7242e15344a7807300ea1c841c483510ee5005e46589d7244201cc038801b0b7e07ac00c801703065a342c4894e8037275c910891311961cf43c28019003600744a1894f24c61c84596858709c648524ebc8cb136b1eec4a748cb8e7a5ad41d495912d8e5acc2ce951324461eec4e389ed136a283c25089e513ae15e4b6085311195285e5568a16971716245b34b878b064aca5c2c445099d2de61c2826a96ef0fd48854b6f811202ec5b4d3292a652d9e3e295ce96bf1c8cb5c4b5b8e9e1c941549674955b0e2ca4d4a6181763014a994a5f80a2013c38a8707066528d6028804d0d260a1a432d52f08d621921fbc3c900ce225c9a883f693ef1854ab3977c930f0ef47564985806a0114a3941fd83fa202e40594e292cb0ad407c432b812e0f6c195495988f22fe2007c97b00b6025c1ed8a35018a25644b28983043a003c6418c1d17b629440c98bb9190e037c9d4400f92ca25645ad8a35017625ec05c8985001e0bdc5f289f717a62e2c67b8c18801f256451a80bb12f6025c1ed8695001e09bc5c58b871746261c5cd8b84930f13bca53400f930a259436d8959130608745ad897b00b6017c02e80b9012e261c4fb8c3518322d0461783c909fe0fecaa18895001e53724fbc6db24924304382868f0dba52bca4896b30f95261e4c289650db625644c1821d16b628d405d897b01721c14389860d17a62e1c51496b121820ccc0da8bef154526164b286db12b233524c1c7050e222984294496d98ea0bf4650496592b22d6c51a80c50176031c4bd80b9012e1c4c37e8c3117d62e7c6428cf304de31ac4b68c9d22da0bf44b2814f178a0bc417984ef18a60b1452f496d82aa25960f581b519f125665a78b5b146a031405d80b9086e2d7c4ac8b93180e055c382871103d606d45564959946a02ec05c8b5b16be2564603944d1751256621b809712da256412a896500a22f941378c0921c60bdc5c3803f170a2e3c26094a7058e13c45cc8195174d25960ab81eb0db610dc5bb8b6712c925664b686db22da2f94514895916f225965d58b9d0c5e2e424accbe50e26182c01f974d12b22ff4bf58965066e260a4acc7132e9a00f401f8c752892328417e895892db1b6c21b87130c1618345b48b6f22da261c5bc803f007a27dcba6898512da512404b83db0c2a517ca2082fd17ad2de602686db086e1c1437e8cb10ee2055c21b87050e221b749b98481155b14b42a64987a2da025c305860d170e2eac5c88b9505fa261c55689850c2a32c41278b8e96d3025c305860d04de30245d5803f16d12dbe0ab81eb086e2ddc36e8b6e96ef1a3c34a84cf29225dda5b7cb6717592da64fb8615171d2d9e026921111a52d7e21b8b5b146a031405d897b01722e2c60e8b5f0902133c36e8c4096bf25ec61c4b5b92f62d3c04b83db0d2a11942f685eb18812d3e04b83db28ad2986215945c946b25ec5b1809707b628d40c99172946b28d45ba860d0c1e2dec530821d169e1042530c09707b628d45ba8b7b289a4b445ae8a6116bd2d3e2468b7701822d6a530c4fd01be016c99c4a3594c2025c1e48b5f12f62d8c02d83db16f628d45ad81b5169e2ddc0668b6904de2d9c6068b6f0b7e17749688b7909fe54f2606cb5d16be025c1ed87130dfa05540ab82f116d645b49688b6505e60b14a474b6f92f62d8c05c81ea969f2dec4bd8b63146a2d6c0da8a6100b602e42f096c516be2d7406f809707b64b449d44a3594c2025c5af83db0d2a28d4232897b16c602fc5b48b5d00b606545b7932d057a0b1ca4a8b64946b03045bb8b7b12f62d8c2f084fd09fe2de40ab8a3494c325ec5b1819314a3025c1ed917292f7017c04b80c3017a2d3ca428b5b0db609bc5be8b67180e2dd41e4862f12f62d7c6068b6101c6294453083fb272a5192530cc0716ea13f427f8b7b16f2176421b93ca94a3)) (q (ReplayFast.packedGroup 6 0xe401b8337053e1c7c168439993660b4c30d861d13aa0fd439a8a070c0a00e43a1969312e21e64391876f0eea1f0419a8a150efa497c49289230c6a213445c8213138a134c38f8507121233cc086829d13460ccc1cc894c8f3327ec32691591419187650382d31366187450687c90f861ddc8fd8a15066a1bfc38c87250e5e25c43cc898b122e25323ccc039006e0e4c14f82d11092247cba5461d940e0b4c4d986050c9a27ec39191fb0f8228543be872f0f32248c9f889c513c6135430e898b27e61cde96689708c3b25343918741250e27aa30dca0713660b4c01c803b0c3a28344df89fb0d36186c470891f11ce253439b898b133e28543978798937f0b4c4d98a070c3a28343918ad30f82285439789f513aa1d043ba8799124e460448683f1259a34dc4c58b4b137d34de4a68597024a56a2569c61d141a47ec3b789d50e7a1d0c48e8a151316444c492960c8c3b24c43e4861d13f61c8c569924323f628543a189d5131624741c990e28c3b1f2430e88e1123e239c48e89d523f61bfc4a689170e6e262a503c94d140e27ec32589b305a634dc470891f11ce24744ea87410b2e1cdc4c5812513d610bcad44737923a275439b96b5142a0e4cba54d378c96187601c803b0c3a1c6c4e24a078c9626cc169866f0cda28344df898b0e86267c50a894d13d627544fac91d2252497a4f5c597024a5b824cfc7c1133e25324dfc94d137e28544eec7c126fd26fe16989b3129a1cdcb068393264224941fa885913aa1d042cb96e1021a4bdc4b5d09f12e122ce35284cc8f2b43c4b1245838c463bda182c03b006e14bc2a184f909a62752169c30505a62774503858321110c161c58a0685a7281c16989bf0af2577c4f542d3937e48544b5879513ea1c7450385891a6e0a8c1508039006e135418288b310a60b4c428c37721111e5650385891a6e0a8c90a896b054200e401b879506ee26fc26a871f060a21441694d37940e0cc45038383006a00ec01b8589285634dc6d494db19f948561988a06a423038c0af50e5a9420b1c41988090019319e39a83f50d4e10fc26b90e508d9005e00b8c669223005c48851a3802e468a4f8c01713e1335e00b8cd695f7005c57d5207802e58028f8c0172d39478e00b95cca3bf005caaf5091802e42420bdc01702f52b4e00b8ad287ff005c1ff4ac5802e2b1256ec01715b9464600b9190a3b3005cb374575802e15d22bec0170af9436600b90d8a39f005cb114207802e081a8b3c01722cd42ee00b90baa397005cafe51c7802e471a8ddc0172bad0abe00b82ae91a7005c4695131802e44c28dcc017284d42d600b90b49893005c62451ad802e50fa684c0171a1146ae00b9322a353005c92b4cf1802e33c28d3c01724b1461600b9252a25b005c896516d802e48aa686c0171a1932c600b8cb09207005c48144cb802e132a895c0172255113600b844ca25f005c8975127802e449a490c0171241434e00b90d2a1af005c86b50c9802e4322019c0170065021600b8084a2bb42fc14151598f925de288dc41507ed441e3c2970aa1fb4444871d1292db14316301871d053e242282dc017086e4612823c137022140d63a0979292bb012c4ae4fd18efe4a8a5d1c23b17452ed60618bb493ef08fc4fb4cad809632b21b3c73106cd24063988900973f012c5cf4b5fabba2d7a50bc5ad142d3d9e3c492b098d310e46344f4b819e5ac21e9c69307a53cfe30897b0892f111424b491b8b46246a5f8c72521890036099800c97731aec5dc4b8581c252aa228c0d31709103620a8bf0816711440594397885a1032038c39700e13cde1199564935716944d54e67856a5a9a729c7252d7d38fe39292aa9c071c949e94d078e4a4f6a177c72505dd340e2d0905a99ff1c949ab4cfb8df61bf437f86f905d50ff620d83fc99f31a4cb9b4cf78d465d72679c2a12ed1024e1c2809299cf0e4cb024ce38d2a568a670c03b2a09334e1e6935e8c2f005c21d82571961003606f80fe800756743f780990006003430b4ca987a254e264ec63b24b5321ea6a934c92bb032c4ae4c859e520ecc7e34c7b874a31be35d828497730acc1d3822917720a1a635c9e90af2272a606c04d00a6303462ac4452b4d314e5b3894a98a31be437f8528981b4adc6064c478e8214a2618c4ff1c2d30362dc8c0d1289306675e846b1d81305e035806903d530364a0893b181a15e449e4c118b823d2a606c053009a411a604c09707b6506400b87050dfa095ca1b911b2396151ca254beb8966111422f83db012e5dfa18fc31f0e2d07f60f781fc85e71c941794be58a264b0a5edc75f0ea64eea5ebc0cf21812f160a594d5269e049c096851f27752ee6b278749038e0cca5d6c01721fa45725d5c46508c610c406984ce8a071aa426b843f2de2140c2e0846c9753493cb7284ce8f27005c3c94ba781a202dc2228276974757ac00581fe973f106c4da4b9d806a2ec24e6c0bd13992e6e3fe88932b612e6611d9564972b0f2420a83e2972700d406387e097230944173940b272d2e3e1e484f107bd2e1623e80b696f3054c0858725272e10cc3b687592b860f441754b5f82a610cc2a687650eb21db4aac82eb272e136cae14b2d82ae17742a687592ab2142417548e98e861dd2318c63111d211b2556c0b50d7a0e741434a17802e1af43a584070c925ddcbcd822b089a) (q (ReplayFast.packedGroup 6 0x262955cdf708d63ec2951c5890f76573a94ecd2b08d636c294ac41d000542a625090a8a5232dbc238467f8cfe4b521f9c3f308d9133635384cca51f44bc1ec8032a4f3135c93c9786958b1c8c562479382aa035c3c951abae0a46aa16ec72505b9468e02691a2a513038c2118a46a4fb091401b813d26dd49ee271961b07a21182937c46b2aba20041fc4013906e223400951b3828646ca936c1f304e20144931d12f0d31496e077960aa4b34eeca01525789fe037c99f525382ae15324fad3dd0d8227d2928c6b72c5d46768ce83c1026a050c28249af8d7a26ba919c1f7045d48ae76683011f312a8e399872f0e622a8a90ec0d101093f8e7918fe30b8e3f7290bc4450d6a125290ac04f00a20ca2902d41503ae07440678084a3f701441268084a15742ac91451f1897a12dc0424a818e361c7c54051bfa37e41628cbc71b0c3144a61378f809dcb3b5c77286c11de5428e3a090a2a1c738544218db8a1ab06e40cc50a3adc61dba849c733060d1e8604f87a09f930914aad4e6f9cde18547e44e6f9cde0b147e7465f8c2a108432f4fc3a49e1a627b5cf6b1f860b1472c508d9fa2233a83fc4d70a0d41e639283470ee136a635e90a29adf0a841bc835e9a6f114c8f84d2f8e421eec3c74cd7ab0257b2604cb4b26e6133c5e3c07906a12c1638f82a12f3d2bae129825905e52b9e056829305052b66150801895a7198484a4acb88f216ca55fc391223a41fc9844ab987a20fba552c08b02bd2a7612a8a9784a2098a54ac0bb292d2a3e01a80c522d529d606794ca94db04e420c84ff0a7d291e09c8ab894770e4c83c95c88cff1a0433f9196944b4e3ca954a0781c605824fdc05103e6472a4f5c60b0e461c5a4ead29d00e126fe1c1908c936701c43ce9151226a4bea4cfc2a905dd002e11a93870ff60284004800b178d262e0a9952c92d7144c498c1b12c111cb60db918a8ddf15e496e450380e222f48c483f50a051bb63998071226a1df42bc84d50aa21a04342911d27e6248a038c9290f3a24a403891508d3b1c8c3b840718e621ccc3778929245224c48a18b530e7e21b4341869d0d522294376857915ce267c038914f13aa2cc41af872106ee426a376c6a90e621ccc49492291262450c5a9872d0dda2a5c575936b045a28ec09283a306521da481746ed9252450c914893116a61cfc34e88a50e621ccc4cf86ed0d0215444949143245224c45a986a90e621ccc03889eb13a924c6494915112d624c449486a90f3a237439889b292d725ac498892922862374559496b925245344b589311252450c8ff8afc92d725ac17b89311252262c33293012d29262e4b58931125248e43ce496b926224a48a1917f1416262a498cb670e5b24c44b589fb0f160ddc494914310da1e748a884ad0e5a1a74bea87210cca486ca0488a524121dbc21b8159126d24c64988929137d27ee4b58931125200fc4df49ebaf160de44fd49bfa28648a45a9914d0f3a23745738731153a453c582496b925248a44df89eb140e45344d9896b15fd281e494930093d724a446e49bf925223744949301125245444949143165e24a48a18ab314161aa457e898b87fe2962498c9312ba2262a4d9c6652d2a45fc8ff8a98931724a4498898b2452450c5a9873f09aa15dc8a6879d22a2237439886810d3a154445289bf13d65e2c1bc89b313f708b4503914f147627ec5364a07948e29d44fdc3a326d9262e8a1922916a645343ce88dd15fe1cc44b5cab7229e2cc2498c9fb08d20ddc498815d1252450c43684ad0f3a454446e8731140e25ac34e9143088a1ef4259898b260e5dfc5598aa30f165e246049226940f11a4914914316a6262c4ea49fb86ee24a4914886d13f6281c25692e6940f450c914898b16a527ee1bb893102ba24a48a1886d095a45343ce88dd0e6225ac4c59307152925ae4fd82a2926324a4498896b140e1e24914914313162d4c5128a89a1aa1114259971f012d28964c59143070613542bb8afd25a65bc43998ab2931748a48a688dd0706262a503c92922860a8c914914d0f3a237439889d513f719948ff8a8892d724c4494896b245245343ce915111ba1cb439889bf13d62b34560914f152127ae01f89d5957e2a3c8a78aca937f1a74452898b27d200fc4d9ca97133f2a9450b8a24931718343c492d31532435455b496b9252450c49882a30f12454435086a916a600fc5058afd19ae4352498c92910da4bac49491509213064c0e748e7a126546a470c169246d18e631c90be916b19b437148b381b250bc94384ce915f1d443ca48ad806a00e401b8d2e8f3319b436f461d8f922b6230dc73d0ee513e66a38dbd09fe36c2265c25106a10c16aef830487330e4cb78430587320c1450687c905a646bc498854b09f226cc3e489c50a862754269852f0c9619d49e188b30996514c3568a1489f31f2425f93c324090c164e2854313aa134c29782d3007600d401c8037060a249c49288e5115e187427c89fb0e3e25c4966820f0ece35ba182c2d3060a186c4d9430585a6150c4ea8735138a14bc1fa8799060a22b445a910a8f33271438d871f12d627ea39bc4451ecd0e6661f83988c3b1c6c9e8461b8b3245dc50a439985a626cc503861b0c3a27541cc898b0f32271439187370f86285400f873d0edd1f0e1c996d88e6f249442682d10e6d18d639e959085a3) (ReplayFast.packedGroup 6 0x577434786950d7e516c1438eff08c10b763e082dc90b710cc1e895c285bb0b743ae875110b64b6cb598a098d761e14b6d965293ef05349a8485b8f0a0b743ae875101ea42cc3d587a710b656ac14396db0d32585c897961b2065216e3c285b106fe4b5216ec6bb21661e1435f82dd277256f2241cf3920f90b763ae87511a621ee49bf8767146e4d349c487bb0ed642cc3c2846708c21124222844709060e140ca819705ba36dc1d48d3504ce024468e826d10b627dc6a18b6f013a384c70487ef1eba4dba4fbca091b1e208c41287f7106e32fc4178883013a34f44fb8c61046e347a6c7c1df094228f2504ca091d2e1f8c3ea907d0ff620dc69e8c611a51216e68e8db71a6a216c7b98dd9258d35ae859815726f534c651b90b30f0a1afc7908d311ad3116434c4d318d7e42cc79087bb1eee065c1bf8195070a1eac3b3934d27121d743a8876b0f0a1184222940b0b6a436cb9782dd04ce34c40a6954d02562ee48974d319b6e5b241378e97065238e46988d691eba40941d98fda9ad33e0c19d8d691efa08cc7b44d69a242194c1c782a29a6334c474c8d4301863a5c83e809d1e6a1fbc76193871f1d350e6a18d889a633a5c69a80cb141245ac3ef87d520fa20244178883106e34c469e846f13ee0ecc1628d6a93ef36146b489f71b1d38e66db8f3b1c72216c78180c720f90b7616e9537005a586a7bbc4490b4a3d7eade84609e433ddc2334d519aa23c847af823f1f39383e6d98b6f1c1d502e94b940a85bb0b747134a37a65a262ca3044a7893e129c51b54618f0a1a6422d819aa8bf1a3c16e8266a8bb111423253f9a5ea4d6c87c832e9c53093c9ad90f919b536de7148db6a6ff05349bf52eb85662eb2819c1f70e2d3f2ea87950b03053e9e35d82829f072aac2508a989ec306d4142944729213cd6210841b20653c1e5b78d9e9da70ec479a4e9fa7f23e9c1de83b51f95391e9ce81250e5538ee7b08e469c733b4c71c4ded809601240228dec9c6b00a4a2e4d35806e00ec01a8d349c4f54dc9ad8f069abf059c10280329a4f349c6af4db7a5d6389c09b8e349adb3a7c1da83bd1f9d35467908e3a9a87350c6b68d511b6d349e0648d269abf349c06680c51abd1cae015872a863b07dc18e82ba9eef10dc00d4f359e6a1b047964eb7888a1252754c50f0c91282620b8a089d333a647e58eb705fa3e0a74ccf771d520be474c4f7785f60c047bb4f7985f60c047bc4ef985f60c0477c545d805a060aa29c0f9224d4e7630796889dff10dc24084ce9d273a1c3608e929deb08dcab14dd1808e3742769ceff1e323b4c0fe8ef49d2f011c74b4da79b4e38e2742c2f91d093d861de83b51ca138a609d8e288f4b1e143d283690e2d3c86121823b0482257c7b44e3b92be38ea783c6110e2d257e4af8f709c7708f41228f609b4f38cc3608e3a9ae73c1c3608f209aa305046d38d511ae656e407182fd273a20b2a27c1730065513620d8c96a8971f8c044934a9d2f012c0248e969ba301240228dd0a89320bc100544780a209240424c4d819e05246264657a9ca3b5a001d52b00061fbc32b888507cd3d7611f82391eb9511606380bb1c29510e35c94ed2ca5510601b9482a87f023c0df81829ee73cec7b98f030fbd289620e8a24a5d704f409d81331d113c0e9758f02a87b32446468716a84f36e4a798e14a43b013490e4d4f9dae352ea4c8d829a9301440424d3d9a9634f46a78d4903de2552a05c4852d79361e6c780a51b0d34c669883b31a6550267898fa507723e7a868c7cb0e7a53b27cdd0d10d313c3617e83409bc73ecc1228f9a9bbf37dcaf28d829afb1c941a687749a4f349c06180cb1af9349e6ac80c71e1934866908ddf0176356268ecd271bc6031c0608d1c9bc7357c05d8de29a4f030c06580bd1a4d391e7238e449f4f3e6c1d98fa68027106c00953f39d063b146eb955d1d7d41e63a19078a7b737e41d98e009f53477c4ce84ce9d3f3e741d98fa89d3b3a741d98e9e9c8f0ecc72353d3826a2ad2714c141026a38a2915ce7f1d9a40c491584c0a7a304145cf88089a43030c05e8d208d970bec26046c983ce07a404246798d9619e436453c59f3e3c4c1d98faa815b02b406d48a1851222829d2c6b71149228645083bb076e3c8a9cacfdd077a3d3a747cea9077a3a3a9c7c05308520212863d233217e431a9bfc785278a1e949dd537982964de2532c1c114c94d5e0289356a6f30c5c0955369817e031468e535f81be045255ec08915794d5e157803303e6431a715c135028638aa9aac0230109029602580a4a6a303bc095412f8a3a04ba9a6c7232129325e02380370faa203c64b854ca6731afc3e5528d80764a32996c1572a594cae85f8286a6531e1434887830f964c8e3b386e2a61b204465f9528a6171074aa35301883a0f2451252fd88d65574400840c863f440c392831ea5f71c94976c2e10e2d3dce02480451bb93dc67b98f71048608d47be4f719ee63dc411c8f9c9ee708dc12282411ee54bae11c82451df13c0e78182371e414b9e189972c9ecb0b0c1638f64a5ab1a642b49652972b4de45ca52c3808a11ac20b95aea56305348ef4d55a3be10ec94d4bc387922f0a696c4d513a90c7e286831e90b7355c6968d3f1ab6355409982fd046e216a6ecc08b011237628f5c301001500468f584ef001200445124abd957a)))) (q (q (ReplayFast.packedGroup 6 0x144428b81d483ef1d742a387670a8a0c740b3816b01b607dc02781bd0a1a0214b5986bf0712100c3488284880705ac723825a83ef151c3b3854503aa16bc28486bf0712036c6c7937d238a1c5c94b805103ee498a18ece871bea16b435f875d0ece1d44751806d1c96100c285847b063a1e1412dc06d02ce05a448880330e2e07dc0fa825a9d4737d42d68547096a11148ef90ac9d0f37d42d68e86863b1f2c3c1836b02ce24441c4831d0e2d3a1e8f78e4b888a42b26facdf526e9384e6db90e71e223a1c719944d1e1537d63ae85af25bd35fe35f8e1294c335fc7518df514c2392a9bac6bf0ece1d7421b937326ea0754092936984fe0a1488291010f2200c4ae14d879b0e243a96fc6bf26d1361e01b8811102a32fc14583bd25be361a9bac6bf0752384e3ae936894d729ac40a4d6d9c2635b2503c08d140d3a6e17d82f91d354da695987caa6b750a41de95e51b214d566f495e51acd32262e28c8887130e243e549b1818e26c29a8d05926ea3efa752ce232bca371270ec6c12bca38726e0c6bd0509261e4c38ea491fb447c47e89a49b6736cc3608dc09ae735cc78c4e7d85260a440424e4d9c9a39f43608e76a65705ac0bb85b69a4b02f40618d248417082c9a952eda79a1b1a94bc3292a1a0aec12d9354a4433ddc9459625005e0fba819cac106f229ba7eec2050c513e4606080cd1bed37be7c88dee9abf357c22397729abf05a46af82669caf03140638fb49c5b2bf421f8b388d3b58c49a3869c9a4311740d148f3a06634823d6c13b026a38b224ac421083640da16ec49505ba499a2c7c13b0282395a24ac7ad092a063407481530216163c4c5854d0b3b10dc233458f8e7a163c2ce85d908ce5cfc6c788f31c7e060a7c8cec51f220bf47ee42e185c2094c9ad4be9922608ba24ac4950ba217642ce858f0e7a1eb43c28be90eca48846c79296a4430b749104be98d7612542ee85d103461eb424a858f0b3a57c41b5872b0ba217645f487232c62119a5f4c4950ba217740d182dd092a177435f92ed17d250ca976c4950b3a1eb42c795f106d617642e8873d0f0a4a5e07a973f0305455e0ac854c9ebf02f40618d2a892b1afc16e873d092a10dc2a681591ebe42ccade86b9088a1e1434c4f5f8dfa50c43b84f5b8ace584a24ac7ad092a157495b4f3584ce517ca8644958e7a12543b087ad0f0a1afc21d854d28623cd416e85b50d724884b294f059e2637a496a8e9500163c1224acf351eb61cf43d682dd0f0a3f6c8ab87af271242cc97681a30aba16d491092970dfa3d7c24a907b08c14bb60c7846281fb03f43b852978ee2338c0ac91df092a09cca1f8c2b01e949ee35d87b2a2af5c843d9855d26f93d6e3d690b3146d1eb67ad858f0bba17642e8915724f61eb494b52bf9b1e4afa94bc7851b1e4a5c3c28d8f0a920b7495fd28b257d4b567918e9505fa3c1295fc467033e0fbc7bb802f2c494a5e3b0879521e2119c0cf82df0e2e0f44271528b8e464d4c87893970ee149ee7be8f5aa4633b5c4e68df6a31f119c9458463088e0fba8abcf5b0ba217740cd4f5b8e7a1afc8598f5b2b7a10dc2a681530f0a266c24094f92242111435c86989fb7112495f4f5b9e6a42ccb62878522ae16042da8f5b02b21534219945727713d6e79a90b32d8a455c2c085b505ba4e243c286bf1fb63d6c9dc4fdb8f0a2fa49dc96db0b692ac619b880715613f4e7ed8fc09dff0ecc7cf4ed99dfe0a2c1de8d911fa64c2c76c4eff9dfe3dd28abc4671316066a890c6fd0e261c448d3503381924da2812cecf1d4e1b047624fdb9eea18bc7d84def9f6a3e447ee8ec51bde38526fcc0bf001537be05f81370015374e6e98df905fa37ba7bfc2371efd3f3e3b890f105d53e7640e81609f374e2c7a74f8f9c3e57946e1431d863a0a0a450c8a128113e1e6c18dc70d8236e23a2d18f0e8a09e43244f7d8d7657c27bbc72505ca1dc27b4cf6920a93dce39083890f293da67de86c120d13d7e3c2848912263e6a7aec7170ee20b5c9184f5b8d7e183430597b918553cee85996c49e6b1cf416e95909dff012469a8d831f5a3e7c76b823726153b0e9ca8fb49d7719ac0424e399eb63c4a714c5791499384e3608e9e9c130b7c38b4dd9abba1a626c7d5dd154135ae75d8f8705fa3f3a6a1d1fb04f2036a69ed6bd2cbe089413c80db23bd34c685f923305e5343e5da955699e31c4c38894528f730abc87047a381ce5cf216ec7c105ba1e143a8875d0f46054c4c5854d00de10dc230869504d6112c22388af21e2080c01947a38f460b7435d97990eba1d443b58d6b03321ee48ab826b2d660bc450447b985ba09a23d1c2dd0bb61eac3d393890ed61e8c38986952bba09a4a59961721c2054c82d84608f47176c3ae90b30f4e1e8c3d582dd0f0a1afc3dc84372b7a494c2a685a5227e510c0a981988f731d743d182dd0f0a1ee445790f1270649ec976826a8f73176c3b58767271242cc3d387a30f560b7467887b9033253ec698934d08c209a4135940b088a4fe4687932a9a631e1468fc45b0d311ee6859932d24a6055c9a6929703d609a413581b50f724caa678c1a3034228de0ab951c8f734bd471442dd8f820b743478705146e1ee4306860f159e577434a86bf21664e241c28cf104e642b47af4a3785ba577434a8a3729f2118251bc5db0ed64e2485987ab05ba) (q (ReplayFast.packedGroup 6 0x23c3a081832d021dc20c1c38b0eba1d9c00581712a42023c8e2973f1b1e13f42318447063a293c5218e291c1e298470e8db282e3023cb25808f08ce4714b9f937d1b1e1d0400586bf02e2066c0fb81830e461d84b18872b06d61ecc2dc93508307002c0478d8f2e7e47140cd874101ea0dfc0c141f78e821d743e580f503060dac1b690e92f3105c6047874100161c84231838319c6066a047c00b0a8e4f540cd885b175605c42cf808f0df61c8c0fb836b08ee391a0fbc72b2c625172047c85b02e212d42cf800b0a8e4f540cd87410a8a1dc48fd808f06d649aa047c4b50d7e3f2c3958eff2c62023a0b8cbab10b6002c2a393d50a8a1afc26781f702e21c9439195f902eb536413341718e821dc40cd817502e201a450497632fb501064f68f63044201047cf4a09abf259d49e484d90f0e574c1f590911e6907de35f93730016151c9ea819b10b62824392872314d60dac2a393d50e8244f42dc81f694d738d47b94a098016151c9ea819b0e820dfc671800b0a8e4f540cd885b08ca1cac3a08771268e099a18ec5470639216e5d586bf07161f2c3c2800b0a8e4f540cd875d0e82216c1b690e925b5216e35f838b0f96002c2a393d50eba1d04504819a863b013cbcb850d21210b7e34a868f05be4482047d45d26e5002e18e808f05ca1dac3ac876d0eca002c61591c50f29002e18e808f05ca589407691030eb21afc00581bf0b5a11f4296400b863a023c172962501da03ac013802f2e6a440c3b287590ed606440c581590d7e1a440e788f30b5a4dcca1e835117560bdc848831118862fd463c8baf026a002a18ec31d011e29ac06781b5009a056435f85450ed61d643b68765010a09449a881b5035a06fc23e852d10b6517218ece4914d6023c3b6831d033607049a84e8783be5fc4412431d94d61afc18e4e498ed6023a535c08f14d605642a28e4903c6434c9be82829c93023c3b5854502b21afc76980d72b9e5aec2348f8f1c133c44a1c80849abf1db43ac945d0416136a535c19b14d6036c04781590a8a434c13f816d011e1db43b58f690eb2070c0dd8e091e22119c6af84da9c130e240474a6b811e10dc3b2876d14d638240ea812528724da2704c08f02b20e8c478826694d71afc2d6819b02ce05a421b84cf2c424dcc0e1808f29f61dac27e8e0917a22e0c6218bf5175e037c5354e098a121d943b687590ed643a47ae8d43861a09fa1c4c76b2b9d0b7e28a849a83a3369c64b8e9281633a847248faf289a3eca047ce870162054c04786bf08ce471421994512e7e1d040c88e09009a0b7c910876122721e5438a850d0a1246a417681d11a8607e216fc43328a21d9c3ae88af05da0b7c1c4885b220d38262338433238a51443a081911afe1afc87381cf0a1244e495f875d1c1144e63b0913894d729aca324e8781621afc873831d1d0d439e1c291029d0f023c05887411756064474386bf039e16b4284937321ce1d848f091398eaa0b7c3ca50e79eee1dc4b1287231f5300b47b9c21104cd3a1e05886bf011e35fc3a0875d03220c74704c7cb0f0a5b2402780e7220614348c28e089aff1e0c3a08f73175757748b941658b5a124c28a81ce8163151c2a28165175602c404784671d0e06cc0da81ad1afe4812709ce1f16de370a0b2c7410a8a384c5d580b1011e05940cd8fa920aa18f473d8fe71f7a370c7778f8f1f22127ca948037048204f48f24fa988ce3c448f18eff2c6200bc01896149dff1c8c33887709c2702c4ae74bab8162023c35f8437175616b477f94150336055c06b80851f5206b47094fa9811e2eac77f84450b5a075c28a90ac9dff023c77f81b303353c1e8e194989dff02c40478bab0b5a11a421b81650d7e066c0ab80d7035e573c7c78f11010a384e7908d7f8e8237d43b886711952384a5d5c6bf1da6066a058c0b12c962eaa058cbab1d0e1afc0478d7f009a06cc0d680b121a233c43c184769aff3a1c0ab843701ae1afc5d585ad0ece35fc7d4899d28ba082ca0e4bab9d0e3bfc0d9804d0d7e3b4c3ae854523c64df45d5913905013bfe7438eff0d7e3b4c9be82849c033c1c70044dbac62507426d852c879f118c10583ce9e2331ac4f74eff9d0e06dc95e8d7e9c3b128470e4ed3886e3a8e06b84ce9d0f023c0cd4bab837e2eac23383cf879e58c2348c1cd0a26074a047c691016a1afc348808f037e119c3a08e4b88c6099c1e7869c9c2750742964691830e1a42473cdc31cf6387c4738eca8d23023c34885ad08d2384a723c46913da377a709cfbf1aa34d6c9aa48e791ce243a348c1871aa2023c3484df58e821bfc83d852c9aa33544047850f038627b46b9cfb52556377a6a8c08f0d7e56f406b847b0d233efc348895fa8520ef45b78d908d2337a45b78d6688f7070c15dc9ed2789088675397711c9d07de4f68f0f1dfe3eaa0dfc0d32b79023e0fb81c1257a1afc0fb81b9034e023c0df81c1009a059c0b58911063a592c35f875d07121f2c3c187510a8e1d9c2a2804d057608848d444039c263b4c6b942218d7e59fc042822119f20a0215dc04d0a5a1c5c20191cf057646ac9d38328880700c40fa95c308cd0c7606980b52b7907de0c3816d0e821d740fb425b92be35420fbc5470ece151418e81f7265206ec0e180db26fa119c12d850b10b619041d1937d22b9096ebd9852d010a0f3412d41f783ee) (ReplayFast.packedGroup 6 0x1284aa74041800e1d9c005824d031e1db4129819709fa0c745d58040863b38f47918e951dee4b5416284c08083001c12685830a1e01eca69800b032e1d9c3b68253031e22b42c0831d0082123c6ec431d9d2e3b0c6db8ed8814f001c3b386710a8e029c3b6800b23c2116418e85810b065b742dc4583800e1d9c3b6923a863b468c23481f6814f002c2c0818f032e001c33887610ece151c21d8bad0b06013c28685130a2a021431880db1a2e029c18e44a7a0b2129c73f8fbf1b8a4134778865d8096224a2c1c6710eda1d9c2a3843b0b06197406d81f723f602146f787af894225122c1cdb713fa3d3c7898e3d1e46359c76a8e952a52090402387ef2616201c7a094e30b05197602686630ec210ec3d7862908c21a5c223844b249634d43b68db70ec21d9c91d850921d242440fa865d1d2e3b6476147af8eda1d9c311804188b613f491d85b90f0a01043d78dd8975b001c3388469000e1db43b381f7000e151c21d804d015a02125d5cb83182a2f442018bf4881b546c6fb40078016065400340b1921e2e6c40a40078162103428980071eb12e763f7809c971f04ec0a08e448b1f012c3ef80671106225c2c74adb809634d485e87df109e32fc04c8d78909f012c88d40078016213c058840d0a263efc0cb845d0a2a151c0038dc71d02413c81e813b0096105456d823123462dbc7124adb819241f2449c13b051605c2003c45d269a065c0c780068b1f0f249b883fa800f34d428a80070276163c7188bd11a7639c473a903529320f24a8187ef1c862214bbe40078486145424a80c90a8e151427e800700964dbc3ea87ef077a0ed4009809d1aee2e0c6c88da5206a54248694007892a3b846d89037293205c43f78049000e18f44428f8b23465df41238f6e909f02c4206851326a11036005818f001602c40cb84fd109e3a5435f8e3915b635647688e33121e204440a8cbf1126525c05c88f32b7a1174234847d1e1210347854adb9daa359c0628d6704b638f2427c0b10d7e002c42784fd15b602e406180c911e656f46a38d4d08d211f422e80e31af62f0c6bc4adb8016065c56d884e96f3208c412880f197e4cf4089484f909e3e1a56dc5470a8a13f45bc8d471b06354c09a86bf01c6519440a87fd051634ec6e38c9718c2106c6958adb1b612de62a3854509fa2de45c787a51dad2e3e27e87a5026a1afc1458ef31c62325c5b7841b1bb62b6c7704b799d061eb4a4c87eb0fee1fbc01a86bf1d9e3a9c121936f1d7e210c6eb8adb88fa06fa427ce3909fa3b9481287a5826a038c2bdcf070225100e783890e8163002c0ca8b792d6a02c212dc90f2386525a0e8c0e328c902c65bc87850eba151c05885132c9e5e5a058cb790f0a2b6c0058d27032e1d743b585470a8a13f4058850f0f561e9c2d58e9f094e100c71d8d6d03a23a7415e977083a336dc71d8d6d1d3a096c64b40b196f21e1456d800b1a4e065c3ae876b0a8e151427e884f0f521e94b5e857b0162129c0e882311ee2096c1d28d3083a336dc5c781d084b7347c12d4b8f930e325c72640b19b6e349c0588e8f05162e3c6d38f43289a3d32058cde301612e3e6db8e8f077a361c72a457b888a15ea3d2cb7900161d7456d8197031e213c3d4850b0f4a0e1428580530f0a151c3a08545171e399c79f9262971f1e149ce8d3d2772102a427c741109d2b6e0058b790f0a2b6c35c8d6895b72de435f81bf15b631ba1ecc50d0a2a0f6418e4adb801611645bc878512af1ea434c494792ae2b6c4a34b7980161e2c99c4add890206fa535c1bf2bc129868ec832c946f031c94a4a09abba2de207ec41701f9023e09d808e926f0e1456e48f18bba28da457c0c5013921962bc8d2c90b710545c7484b84664cc2081c13302051ece099935e8f6304ec715472b846656da318c4472e35167e0a497e6841719c410543cfa42a2eb21c4c437126d0db61d1916682eb1a9c318417181862e7207ec0c710c9023e061884a8017002c047876b0eda05d407e8f6902e2167c1b5417181fa4adc07e808f0eda1dac61587650e82151c2a2937d08ce47140b887b10f6614249f0830b11e20b5c1b4939d2b8505c6005808f0ed61db407e8c2b02ea471439584672e7e3da478887650e8216e42318267079e136c2238171040a46a207ec08f0eca1db43b587410d7e0db43c384d90b3e06fc9b98bab1eba03f46a1967486db2eac047854506da0e24172973510b50e261b68175011e1dac2a283891a223c4442dc4b523590e261b6800b0a8e4f54047876d0ed6151439583891b863d5c73d8fbd20d2030c09d82431d96384c64b847d08364122395c7650a8e40d4187979687130e24005854727aa05d40cd854506da12d40478f1122da43cc6af8084871305d4047876b0a8e0db42a284811c2612d4704436d8d7e06fc0ba808f0ed6002c709836b949e08867148a4282eb0e2404741718e8242447ae408f811e062c0b884d9211d05c63a0817102ea1d040b886bf04421bf4aee87712fba3c82110c1710d7e0884926937324ce1d04047878502e2142489c8f7725163ea4b124221811e06440b8923b0016023c0c881710b7211a424081f79aa2377a0b8c08f0d7e1d746bf8bab0f961e141c288ae816702cc678408f811e4adc0b84183a5e25e5a0bace4b08cd05c62a3800b02e207ac047846703061c9439181748307))) (q (ReplayFast.packedGroup 6 0x19748d746ed8af24ffa32ec66d0cb91a461a680848cbb286c9e184c90dca036c9d7857707b62d4438d8b3d0c5313548cc96c08b1f4f0c3704511866e28ea26dd2a111b106fe09281be891f02d4752425b84b60e2c3e5448985423f421eccfe5077a0ec41ec425b86fe096a1ecc5cb0fb601c216fc3930dd9096e84b800704b65aec52d425ba12e001c52d9097000e0ddc29781ba837f0e8c9e741bb96ae2d1458f8adf16760e442bc84d52f1626cc03891dd0aa2248c3ed8aff0d161a0443385cb0b5a4fdc1af81d9156e0a8497c923a802f13249e1400b8af22cea003c00b169e001c06c843700161afc04b83db0036001c00586bf086e1c14388942d002e16acbd995270e16063c0cb827305bd005e003800b04c2005c35f97e0802f1b6c04b83db140a1b6c305860d0dfa005c24a8053140627e20b2c45b04c218a2005c38b0015036e0dd8462815b387c7658eef18da3d5a005c007001605940df86bf015a549c3e580db0a22123c244826f0a260dfc34c870f19a20ccc511400b815a036c287800b18a9036e12d80db000d096e056800b26c906fe00380ad001606fc287827318a906fe00580ad000e09cc9b24165815a02d40b2818f037d0596056800b02ca06540dfc0ad0016592a056c00b270602b41b581be83af055c8c5409181a2024413b41bf8a8e151405680070a5e06fc73e87af127506fe5218a3d149a4ffc52740ad800e02b406dc04d0a8e151473e40adad76002c00386bf015a06fc06d80d502ae064467c84670866511c143815708661d0406a944709fa167c0db84db1bea58bc4a190fb1e22163a0dfc6bf04b506ee223966881b7001c00580ad051213f40dd91ef0d22062c68e81d70a26163c23e81bf0f5a036caa541d7985a0ddc0ea81d7132604941c28af7152629a435094e68377002c05691c508ce06ec21985090a22070c0cd9139257d06ee00581d709fa347432e81bb03163d643d683d88cbb1d042338433238a066c0e792bf0a1a44e21ecc0db03bd02b635f80ad04b75ad43e540ad8016065468e818f032e13f432e85130a1e096c1ec87ad10461fac0ef80ad284e027420b84a11a76351c0588d2a8cbb06540c781cf0a8a05340278e7d000d163e70f904920aa11ac47341d7a0ce41642e28f58837f3d3c7a3935480170e2c00540f984ea1a62005c1d70d7e001c21b942d01f2549c00580d9093a28bc0df851106d614bc4a98a5d149e234c85583930722289c9888a32837f1afc0038437285a075c9eb80f901b212740df44958e82151c1c441bf945e549c00386bf0f9614bc0df895311a63d641d98fea83af1afc0038437285a03e400585ad016a5c040eb40f98d7e001c21b942d08d203e413993b903fb2e0caf28bae81f31afc0038437285a111407c87ca837f0dac52e90ab149d002e35f8007086e50b422285130a2a002c3c19724801707f49eb86bf000e10dca1684450a26002ca9387cb009e145406c81bf2e4907f635f8007086e50b422285130a2a5dda0dfc8d3188647cc652400b8a2a144c35f8007086e50b4222800a81f31e144ab924c801709cc8564007800e1a54aee84610016063c00581fd0d7e1e2c3e580072bba1c143888713032e06fc07c84950b565ecc25341bf801607f435f8007032e06542a285470ed657743b38097007613f45b98745037e468c23482310cba30745b18c3d17663ce46178c1f018a04f42c7465d812e213c2108bff11260ef45dd8c9b0cba2daa449c97b171e2b6c641484f92f6025c01d8bcd19da04ec4274745800e1afc005868f0e0a144c02781970c1a1c2c30882df230a4dcc73393188b07013c09081c52309005e21b87050dfa151c00b8770892b10dc2678a6b2c4107f60058007032a07f40c784fd18262e0462087a517e507f600381fd0016065404b803b2bba13f45b98197191a34646208bcf19de03245db84950276163a0fec00b031e07f2253c7050d2a1c44385852d032e1184603912083fb1afc0058007286210ecbee91fb0c161a3c685876d032e328c63b8c59182607f45e7400780160654003447d9cf2438c6028ec488ef105c5b84403882e49ba1ecc7ad0fee203c9f98113121e038c7184007800e144c2c141f7879210541fd40ad9dc2525c6d840078016063c00340418fee210a003c0070eda002c0cb8db700821d9c2bb86bf0a5e13f49fa85890b06143c2d785ad015a12740df88f3039a07dc12d838d01b6077c8558b2327fe2cf206dc823104a203c65f80db2a5e2de46eb40db9a76243c6a340ad9a4e096c05681cb12be35ca056c9ed1c763a9c6c184031dad029e44683fa8083010405680a7000e002c2c084590a8e468c3b3876d23c21afc21d867703ee11a491d85b90d661a62056c00b0082117435f8007032e063c22c87610eda1d9c129824d26e602b406d83d908ee025206dcc79182a2f4465281fd18b502b600387670d7e01049b984690eda07dc9b9874115ba11f4296870d08ed01060038041014e1afc21d8677001616043b687670a8e48ec056850f01b6485c04297bb0b71096e71e8d671daa096c74a40ad8876151c02680850d7e19dc00585810eda1d9c91d850f015a16e43598744863b0e1487c4041800e002c02085130a2a53ac3b3818f032e129c7ac40418016065c0038253115a0934118876d0ece36dc0208dd11a4e37bc78281f7093e) (q (ReplayFast.packedGroup 6 0x14c43f3905c8b3b135c1c8865d13a9160e1b1858315a215e4563458386c6167436885828fcf5b2c2d946e39e4e170c804459d86c619fc2ce87cb0dc62cf41c887310f3a249445c8b0b215e5b2c1f88aef007a0fd459c46e38b3a1f2c1b18579164619fc2bc839100e244d426b96cb033e2ba40ae963e8b3b0d8c33f859d167a0e445858531033e418c81581c3149916762bc8b230af20e4437192e30b3a2a7a371c37914e519fe5938579160d02b67ab905f075e171c817905520ce2b2c2db85b32092070c0e481cb08d23b2c27f80ac8b1f403c8038f250f96171c800900d0dba16dc2d98acb09023e8c2348ffb1bfa0ed47f781c303923b6ca5d8eb08b07402c2e18f2886c7163c33f8583200e3c940a18b2915aa2cd45a3873109ae0e44b78900d1fde0d8c2db81cb1bfa02f43f38bec8b07163c5948ad5168e0e4459a8a4f0b0604240838b112e82224c3e585cf040e5a4c59f8aab0e361b8a449d2e320162aac27586e3854a5e7a2e7c6730b9d1b46ae887ca8cff163c56a8b2914fa2cd45a3873109ae0a841c896ef0e3e2c4232ec15d033d183e4e68dfe8b1f5bac56a858f16522cd45a387cb07224b8c555859d854a067c0ae83668b1f49045948b35168e135c39883910f3a5e044928923167e44cc3018b110e365b2c4858af506ae58fa2c1d2f5033a2aac0ae8bfa894f118c24ac6d10d31123e2bc84d50cfd102e0698ba887b34134835862f1f310e8621d84370dc506ee219859c82f3025c210841519d904863a796f4802f0484a578016824305e44f780170242151424a4121802e0e840c78195032e06ec2a2801728a2025c34a860d0c1e151c1ec84610ed61efc26496cf010a102c11881210b722dec5e58ceb181e327c61c813d009610540b841218a8a005ca28818f032a065c38887130e161bf43a0812119e202bc8d341218c22144c2c19743024105e62a2801728a205e42c0917282f30dfc0dd8017094e163c3df848f02f1163e253895307b1129e0dd84a70f7e241a253c545002e51448b9801702f21514a2886950c1a0ddc297857708c212742e488db11b2219c48f91772a460a8a24ad45122e50f660dd8545002e514434786950dfa151c23084c9092a163a0ddc37f002e06ec2c08a508743160457d41bb8a8a005ca28860b0c1a001c1ec81bb23fa5ad4130860b0f9628145a641bb8a8a005ca28868f0e221d0400383770a5e06ec2d797b32f3245cc4888583094d06ee3e581ba802f005c1d0461fa306560a1d0c00707420e2c5a244f789aa13da090c04f0a1a1454090928e87430dfc00b83a125460f64b5a83a089cb1abc75b43a18742005e14a8016891f14bc5218a3309ca2932221c7bd13710a6614c829b01090e861c58007002e1f2c1d085470a8a252c73e43a1802e151c2a280070742270c73e43a1802e0e842a285a32116151c73e43a1800e2cec0038377074216b41bb8007074211a424743a18af22d5c56f8aff054f5e2c8fb425b874230b200bc38b054e096c2a384430d5a1efc37086e512a6005a221c2a707b3001c52d42a7ad6a096e1ec825b0886224c1ec82a704b60f749e48a33147a0e448a6892310ce4f1c0ae93092eb50f66153861f07b20e0c52143d98c3e0e0c1538a4d04b60a9c30f865d149e0f641ee8a3c87b315e426a8469073216e451392d307b119761c18a5c8c3f0a9c12d861f1716290a30fc8ad04b60a9c5c58a4f149a0ddc297865d0a5e0f7430f48ad84b62e2c449c2a714b90e66399839887b314bc7dd90670ed60f62153c37f054d213e33692448f5f1df4397928522ed1eb6358875d81520a12153c25b1716096c15396bb16461d74588478b87fe2b8a3aec5470a8a1d741ee8ae90d523c442bb85cf158e2c2c1c8843f00e2462435882670dc612742648471010a027c12382828ebb14bc5638b0b072201c43ed85c9093a1ac499186e4854f5aec153465d8f16199442742a784b61974153875d07ba2bd23aec52f07ba2bbc30fcac109cb15e426a837707225e2c03889b30aa21f6c45889230d1610f42e48867093a0d7c23086e923810f7691387672df90a9e32e825b054e2cd42a3854506ee135421f84e50aee3c4456a83910b9e5e2c2ab861f04160f7230fc15d15aa13542a38545167e1c6c30f8b43007a1aac473850f0a2a1b8c8f191a3039d187e1bb872f2dde0a841c28a7c8b9f19b49e184c901b513968fb978b15a90a9e32e825b0a8e15141bb852f054e19b410588930aee3c441eec08509924df437142a784b619741bb852f0f5e1d743b3876b109e22b45688391229a249c492892911ca1f6c3d6865d15a22cdc788924104b6151c2a2852f093a13242e7808503ba076c11888e716421cbc30f871b0c06279c4f184fd09ca0f74485916b053a0a9415082a710c22aa42c38341024a261c5ef90e88c3f2cdc38d8ad107220e14568837714f20a8413390a50c3d239e1129224915b14bc1bb87671127213c449849d0f59224e2e48ad111b20e4448f914c909f15e43c593ff0d565d9a3d7c37724361e2c901854711f213244f493c28f175b04b54978b0e5e0a8a32ec78b0cba1d9c12d96fd16011e2e5a3825b0cba1d9c297878b0f5b1ac4371478b893a1bb459e465d8cba096c9138b008e8b13249d786e48cbb096c2a385450cba480c4f986752786478c264967e8cbb096c2a385450a5e) (ReplayFast.packedGroup 6 0x66c2c4821d03310b8e1dd8cc2843b2d3c6b98d7f012e0f6c305860d05c61b6c1308c952492482c5018385043a0cac52a8a0116822c5210ec25500a608745fc88f72a4d0cae4bd809700760f6c58c8ce90fbe41f440292d116ba53f45b042e3969e35cc04b832b0ed22fa41718c3517ee295461e8b63083e525c5db897885c70b8c04b8bcb1a0a303c5728b7a85c71da430686111b1e0af41a382e32842482c4ac809700762c6467487df197e027404b83db16ca4b445ae8b7527a22df25f4c97b183a03145b1432b969e35cc6bf87050e22182c30686fd0ede47245e78c8d04b235ec94092ad19ba489c32a800f13062fe46748b190e0a1bf43b782590c1a184468a85b317d231146c782bd06565102572c4ef15c904b628e812c9b4f07249934d8fa86a099a6bfcb4f012e0f6c38286950dfa35fc6c787729aff2d3c04b83db0d2a35fc6c7c5eb08c9361e17297349aff2d3c382860b0c1a1bf43b791c9098a4a02674cce9012d2e965d287a29af70e14a2c4d7989d2479a64ac7050e1601441378c95224135cea4f94b08023107400848f78e0a1c2c47b82732241295604b83db14a935b612997b89ad3094c1774c45847608d46224bdd97ba307c09b8bd297bb04d40a08bdc9abf0724b044d598e9e247c28c90ea9aa7170c7ea4d51901e25ca081d31302051b3e36786989a9b035c8654d479e2a0bf477d4d3da01e402c2e090049a771c0484a950299d3105420f8ce89a6b08e40524d31817e47aa696c037007639c2693c1c90575347e68f8fb495c72b8c6de45298e82562c2944d1f9f6237dc7d692fd1dad346620c841f206d34461228f7e9a173de474d8eaa99df0f2420a94f107f533b6b7e845d2af243ea671c145027a397261ccc3920112eeea0e907b271e43eca668bba994b1be437f85269947328c1334847908e148a651c285220209fa64fc5470a8a021264dc3930e6647449174c978cd23aea641ce851d1131e67b28e410582394263bc24b220931b680484ff1d65316e2188ea2978f01ec5e347b78b6243443db4b778e6a2dda5ffc71509a20fd439a88b922262ffa61cd0030b8e3c9a616d08d23ed19be391866f250d167626b859c985722ac2574c15887e27d2466c4d71199007639c801c8d4f1a9c1fa889f230211ccb91911098271adcad94c11818e58a23d7c6050f5d1bd621f86f4980f346c8eb4c058e4a3012179c2a905e5100635a84010cd256ca335c0f32c35089e39f866b044d0896112866b2c59301634887729787230c29f46f5af161bd41b046638cc62f0c94f420f841e589a3aec6b70eb92ffea8c9110946b1ad4b16436586ca155a4f8c9f1073a5dfc51a919097f711542298a3500652fd6325919697d7134c371417587ea05d21b2c78106c92f7e0e5828297a30a94bb59092979b134c9b14bc3a5324d325ddc73f0e464f7a466c43f1199117e36f845e8dc71c7c3714bad8e720a944854bab8d6247d21b0c39106c245425d4cc851fe527f60dc89fc971f339c19b937697031a3c10e849a844f089ca7f46df8d261b7a5b9c6ff0e0e1dc2530d21514c12dae7af80bb1bd1002e0058b1e96434d7402088028ae750042b940f781ee3d6a57dc24104863f1257bc08100f2133a571cd670b8e36e256ed1bf1eb12b6e045808d1a552b6686995689597035c8604a93a532437c2324a6b886a47ea015c451005655523b1d0890f951d5e3b187570e2d03fe09f80fe94d329cc2988a76945f1d4c3af814b2a2d0ebebd68fa5075e3eaa075d68701d6505a501c6dd0f950bee17d904693fb09bc19449f981be22fa4f9ce5f1fea13a42768e5a93db39a480a49e79bc202ec6ad49b3a0be3b2c27f90488e071c0c387832c930f135c21f940492bf4d341084957886211921e9c73f07a523e6116832891cf23e447385c10b863cb24a2c41b207d247e39293d892232a9c2988a9e91f3239c80f85c51e5d23ce115828291cf409c81085c71e6102b652880ac8b3b1a84b95855686af0d5c2ce46e385420de4b6a467f8f022b62056d089015916ee371900c815b02b433f8a4f015a5ce4ae880ad0f960d8cb3585ba91b728cc1bc8a1e86c70d8c83348ad840a232a449d0dd23351a461a786908b3b16747aa47e7a7861dba39bc4c90986021232fc23f0cbd19fe0b6819e8cbb05b42b8459da0a6171c82e458f848645aa1abc35718223d4a1abc5c30b8a4142056c0ad06ae57443e58f570f96403c83385b7075e5c0a1abc357015a57443e5878922aa067c995816b02e62e9c7ac90631b8a3d7c0a18e868b071d0c19744a7887e2334ba54357815a0d5c39b85b30dc50d5e33f80ad0b0602b425380ad06ae2c2c29887370b663d4c2e283bb20a21b747db435786ae02b42c1c7cb06c6452c2db435786ae02b4253c36317d616ca1b1cf590b86418a1abc579164602b43c4835722aa1b7413581a3094e119cb3891ba86af43bc15584d70af201c489a873715d210fc2ab815d06e502b61b18583015a163a14bd13500e102b61ab83630b062b8405687cb159a1cc45688ac70a625aa47a88ac107720ebc7ef8297204d0d5e1b185830b1e49042ce8b27167a0de41c8873114f202b43ce87cb124a2c2c5ea96a52f0214c459b905d204e1c6c2db81c312160d5c773459d815a1f2c2ce8b33072201c4583913509aa4774b658aec8b3b02b43e5859d1646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a843448d6f0f364fdc8c18a9b1256447c3988b030afe2c2421f878a8d1318d43908b13161e1a841c88379147e0a84345838b170e4acc584857725262c0c153868907462a6ca7383372bda0a3464d892b19ae1f74b3946898c6a2c4c1c883791fe118d651f863516210d763a08a92854f16b42cb8bf90b462ff4602835d15e62d1439082a7066229ea1aec3912452248c899835d15e22c348fb8b3f0aee2f721aed09d2e620e449148923181e1a6c3019133124e238c3c08af5087e1a3458884d50aae0d7434487af0e662d0c8be8aaa981f1c6c5884c058b2e168c59ad09d16692ff65fe942b16692ff684f872317fa2bcc53d8b45054f0de49598b0f0aee0a9a5fecbfd28560d4cb758391054248a437589251622135438f8fd10f5e1ccc5a1958515552ff6a158a7c97f3165c2d78bf7a13a2d1a5f9c0bd019611c25f7cb6f1b35245e2a181e5122d2fa609293ce870705744324077870601da5eec721256518d63dd8634979b181439a8bcd12390bbe25086ec855b0ab41774bdba39a0a8a5e9c15d0b392f3e22b8698973703042358b9a979704e406f890f09da4d025e2d609033122ee45d8b76977f0fd493c48a382d6228a5dbd029203213bc7364bb592f2493c8d042ef84060bba48bc597122e1c543a7812507465d0c8d4822906652ece0b7944e974f0e441bc8b04971331b47fe4b81976a2302007c00f1ab11b3e00786ce8eaf003c3ab4a2f801e28ba5bec00f25f512560078494923f003c48f4b7b801e505a075c00f01d503e600780f88307003c0c14b75801e545a5b2c00f1f9d2d8e00793bc96c3003c975431f801e0c7a5aec00f1f852d6e0079258969f003c9364795801e1e525a0c00f190d275e00789d6965b003c5e24b19801e2e9a58ac00f17b52b960078f66879f003c1e7440b801e102a551c00f269d2a860078b2c952f003c5ad4a93801e59d252ac00f2f2d29460079652948b003c89f4a29801e5bca502c00f2dbd280600796da93fb003c9dc4983801e59aa4bdc00f219d25e600796e492df003c71f4277801e09da07ac00f01e925b6007954c85d3003c174430b801e0c2a175c00f05d525a6007955892b7003caba4521801e14824acc00f2775253e0078d0691e7003c9e04755801e1d52469c00f22551f6600790f08f5b003c7a24699801e1a6238bc00f0e2d1e3e3a08c048ebb47dc3ec914c8e8b0f241fd47138d624c6a388c8df2aa51c2e9ab95f68123003c0484705803e291237ecaa322391b6e13989fc8d2b5b2c54945738ae6457a314c5790c511a3e3c395d28cbf0a4c3ae4611852a1eb2090c1250241183614d8744858f0204163421d826e08720bcc54502f1182e35b88f28bdb17cc9eb42258d6e0892281c0452a89000e20e800289371d0c9fc43f7836e3d8203ac14300e90eb606092c2865700dc98542f18072197a171c585129d0b1e0418d54843b08dc786417f8832495a0bccca5214502ce39a8502814f029c3ea409796f2077a00dc0d9086e234a007c09707b61a5423281790166014c028804f001e1c4c305860d0326006c3b58767296a06548708e65177e25a44b7895b17fa25b4514401b81661c1434786fd169e006c3b886db23b5006e00d800f02f202cc2f4805100de1c14347871104d231c492994912f6505e652886fd001e065484d8b4f1afe05e40598053009a01bc3478695182e09a436e942d140616c424d4179812e0f6c8b987050dfa1dbc0078195065502ce52880b3001e064c0bf871321c252ca059c00f169e035c0bf8155016610dc0428903152d02ce0078b4f0bda025c5658189032605e40598bf91a0a2f2c6758c0f027e13bc07093a881671c1438580b282ff003c04b83db0d2a484a0bcc7050d2a184491b912719e2342464c81b1170102ce0da81b12241006e0ca800f812e00ec10e82e3058e1e3c3b3801b00de013c021805100a601a4035800f17ba25e40bc8b4f0dba17c4ade907d08d20fdc5ba401b816608744ac878f05c6025c1ed817f086e036436e801a82ff315c059c2f1058e02cc0c683ad1c0605fc8c2497992f2091411c8c5c92f3328411b8c7482ff0b8c05982c704e605fa1d6c2e3292a0eb2178c2c705c60bc41d6c0b304d505fe0bf8c27183e0eb46114959843a1e3c04b83db0bce25623c7c2e30e0a1bf416387710db62d3a163c2c70166519a163c0b303460b8c16382bd043a1dac12a809707b61a54a0c809707b61a5423084370caa17948ab84fd179e5dc45f942c785c60874a4a80b30ed61db437e878f012e0f6c3058cc3179e316450282c714fd0b8e10e82e301661dac63f42e381660b8c62040b3816629424acc5f1154102ce0cb80b2802f150c00b40b3843a1c1437e8959169e179421b801712f21b6c3b886dd285a063c4cd854d029a02ca4bcc21d169e179400b89790ece099c9c4809707b61c14388870b0c161bf41c28e2692f350cc4acc21d169e179421b88f7802e455a195cb4f0db609a210ec21d19aa2d3c63486db04a6099a10eca51171229441958097186a107c52a8bb3043a2d3c0c7826b296651eca5b834f185e312492b8bd2865752bc1958769043a2d3c6bf860d0c22063c47b8a0304d652cca3d94b7069e5084624898312b22fbc5978c7319d5256634795ad25c923de10e818f04d10cae38286fd0ede2d3c36d821d031e0b8e1718c8c843b) (ReplayFast.packedGroup 6 0xc3e7de8d830286170c06181df104a10347d680971d4e4b3cb04874f0a320c3a206c41f09d24f9a04bc1431b06030c0ef8827118629b47d888230fee10a41e6809709fa4a64a6884690819025e0a18d830186025a2aac91f0215142e2858d828a53030c0ef8825197e56b4a798df68a173ee40a18fbd0b86030c0ef8825197e54bc271cdf703823efa24dd4fb1f7d120e0e184370bb2153400b83ae84f308e413c8f7487a713b419843718186360a187cc91259e247c8814303883e10647d68fb1079a4d0a14dcc910286050409a813b1f723e7c7538e4f259e039cb04831b061e33ec286871683cf271c1d741d784b243220b7d445295a509a04ecc191ba901761b8802906fe4eac0b5816f11661eb48988a4500260174a0d9155013a167c0d185890aee10f41c6815d073e293c5268555226a01c452e417f8b8e3f8204ec37f22620dc44598a4500524eac0b5816f0f5a004c02e91550f12027422c8bcf034631c42f691950dba573c1b5903b1cf63f9c80782c3143902761bf8371116629149d5816b00260174135820522aa02740d180db0102462a04ec09d06fe0dc49d5816b0052455413581f3226222cc522816f0f5a004c02e941b040a093c2bb858903120a6c0bf8a4503ae16e47ac41d7ab2649947ed81e702b614a43bb842f0532075a0bfc37f02fd0a6e1bf8371275605ac01491550f122c640c4816f116616248988013283609ac0f981f50062293c14d8a4507a502761bf913106e222cc5228029275605ac0b787ad002601748aa87891632506c13581f303ea00c40ec81a30b12116404e8303149e0f4e1e98add073e16e21e9c7890eda1d643b286430e2e138c284850b13260f6451c430383b20dfc0d1858905370e7c1bf86d0813b07641bf8371275605ac4599131148a004c02e81a30b1215dca0d826b03e6081404e817f989e1b44ac98a43144e28f450f8a4d14a60cdc14f86031d5a3dec1818c2c813b0dfc89883711166291401493ab02d605bc3d6801300ba07646db81a308b645543c48b1908b234742c4826b03e63744a0d8205049e126c0bf8fdb09fa0a6c1e981df077220944148cbf013a364c6b88ef51b290f4e75780971b210a6e2dc81d903ce3f8c1dc925483cf327c14d81d783ae289a0bfd01107723faa02ec37f27564554135820502de0634085815129b658940408467285a50bc36e877680270dc4014837f275605ac0b788b30f5a29148aa87891632506c13581f3040a07b4018824f226216fc2c2817f2c82440c085815129b65894040813108ce1314009867707a618ac27e81e700ba030c743405d80ba3c7478b8de113ce3c6c6bc8089258e230202ec05d090637947488f012a5e0bf411b92c10fdd120e29f806500be107c04e8efd1d1a1fbc17e92c080bb231c460883f197e0274a97805d1bba5eac6e741e7826216fc0f38d631aba34fc6b08d571ab635e4baf895483cf37440f383b91a4a364c6cc8d971ae200ec274841f046e4c0a0f3cd851b1a348c6c584e9083e02f48d940138102004c20492cb08e9004e0988dd10b7e0e7c00985df03ce16f404e8cbf104a077c78184828b7b030c05d8de683cf34a46b28dab1b7636fc6ba8daf017a13a45888ce0802716fc4dd85bd09fa004c6e18dad1b7a371c6bb8db109d218bc677401396d602743f581e71f2a4114009906483cf2dac04e87ef1186346429f417f86fe09ac1b8858511664eac0b5802922aa1e2458c81f30062093c0f481e7030a1b2485d8467268e4e3c32281e903ce0dfc1359155049e1614233938f0376104c0b793e91696049c6f685bf0eee0c142f18ac315e204cc5868b0f02fe2c4483e8a4716de031c6e9417f9f2e05fc7c44b11846e08e47f44b0f9bda3e4c83090511c2e08e46084b0d9b7636fc6d7817f89da05fa459c37f06e2455413a941a8f2309d48aa437186e205be15c816f25750dc61bf91bb22aa1e243c880f906e11e461bf8cfd0f2246ec8aa878902e600ccae889fd01f20fac1b784610e0222ca3c8c37f237644641359155049e0b8c2c281e70f22067c1f58bb296130ddcb304383871a0e0a581c4e91e5518768ac866d0c392bce065968495e337546a28ebd01fa3b02561ce731a7239dc07e8dca948f037ca548a47102213fc65f8e0b2a5e36ba51fc017159128c6285850924d128b6276853a945742fc0f991052b650d561aa92108e43038c18081108a07022401a85028c371af435b90fa88fb0c045e480a083af0bdc926847d002e075c2a3854524fe50b43908a5b249a186c51e4721802e1cf485b920904ae5ee41368a3e8c37186c9518a4e8c3712847cd447d85ee11f4027805300d649fc294447d88fa0bdc561839f146511f617b924d04e613f439e87850e42186c3b78ac304aa275c5e38b4b2e6650bc1cf8a2b145a11f45184ac3871a1cf41a987290b4249341449097158511f6250847c9587236c5218a3d149e287c5268337077e58acb604a9b9be60bf46eb4a7b886257e2538c54305b928fe95286b31d5126ee2c285fc8f370a543c2873d0f7e564435686e516ba3e9cb57822e8f1711644bc4689a46a2dd2313c7d9272e189a081c103121d15fe97190791ada4b82198ca3f06625e3c5614331962215fc1988a708c6b41e497a92e30ce64f2a2bfc57f212e2c422bfcb110f8a18d4589839106f228fcaea89bb161e)) (q (ReplayFast.packedGroup 6 0x4a46488fb11a3e096420b859f0162205472782fb16be3e7a23ec437086610b468f447b952a37da0dccd4904fd01fe03f840d037101fe368807f1dae0e5e0e18fbe82070af4081407f88f601fc041812908fa0e5c789840d1d4e16f40c9863f21be262c232463f8a1e3efa1cbc47d00fe0cd409481d9072d16f60948e4f271213f400b85bd2ee111f603f833508fa3a9c206863e88fb01fc7dc847d1e2619dc03f847d1e26038c02381450462204417d90471f7e3eac17e81cb1eea37dc1268247017a3f047b1842700721f7a23ec0e308fa204417d87ce88fb32fc6c1952f08f91f3e7d581b71f7d1b4603f8335057511ee23d840d00fe0cd431fcd271f7d11ee7d881b91e2611ec76b8ea70c7e07444088677997e352a31fcea7025213f427f93891f7111ee03f833508f63efa0dcc1b90cee3b5a2cfc7fd0b3d06e60dc8df71d4e01fc0718fbf036e3eac36882fa88fb06e46fb4397a712005c4504259a55606e60da8fbe82e332247de407f9f3e11f4789807b010601fc8698f75009209647e08d8303720e5c7df81c31dae05c421284270842106c7da8fb91f5a3ec4287855482e308c40b843979e2604d475381c91f7d06e67d5847d1e26360c06182511ec600e403d808300fe434c7ba81ef009209647e08231025232440dc8ea7026a0c0410b8837107e1f5440b8427084252a47dc8fad16be393a0dcc23100f6020c03f90d304b209447b18f7503de00e423e8f131b063eac3e78df703723b5c1cb814302763ee472780e71a961fbc41d821704320bdc31f8fd2872f08c403d808300fe434c12c82511ec63dd40f7803908fa3c4c7d587cf1bee06e476b80c31f820e5c3f79498872f012441d87e326de085c10c84271f620bdc31583971f711f3e0618f7500923f0404480a10ff620ec10b821905ee0c043158fd31d4e0e5c7dc87ad82865d5a23ec47d0cef069c32bcdf716de360a23ec07b010601fc8698f751dae2a740c88e4f1b06022c7df840d1d4e06d40db8df71f5602ec23e46458902102a2fcc40d1d4e038c06f87ad1dad16f61618fa48937005c929440d825231346fb840d029204a40f580b91b0602245b4440d83623efa094c40d1d4e04a424d8fb9027e393c07381451f3e050c78993970322098a24dc129081a3a9c648895b1e26050409d8f9f1c9e039c24d812912b63c4c0a08f9f081a3a9c09d8e4f01ce4b9c88182e5075d126e28b84878a1a0baa094c40d1d4e04a47dc848709363b5a2cfd51b1b05121e24386451e25121e4c98129881a3a9c2438e4f0252167c0f296088b3f16142068ea7090e393c297859e8253121c727852f0b0a04a478985bf0b0a1034753852f0bfa121c72781472c1253940e39230895f10e48fd44878a5e16147de840d1d4e16fc27685bd029612bc78985fd0c020dc418190f529c2038424344af9f7e16147de85e10bf23b5c5c684af1b0517e62f08fb5081a3a9c0d885bd0b0a3ef4276925b0cae164c3e745bd8b0a3ef42768f9f0b7a2e3476b86770bf11f3eabe8f908cef041416181871f49195e2068ea717ce13f40d2814901de16fc2f095730b263ed4abe92ab180517e62c28fbd09da14bc2068ea70b7e3c4c2fe860106e20c0c0ef97a7104d16f67cf8d830b0a3ef427685bf101a2324acf8805104a202441984af0b7a030c33b8f128b7b3f042068ea70b7e077c78984390292035c8e391fb04a63dd47b182c5263d12be40688c910121fc429785851f7a103475385bf1f6a18042fc8423029228b4a94848789fa195a206c4870b0a1032243c4870bae3efa243c677090e395c6c144878b7e121c4ad8fb91dae12bc7d88d83011602643f788c314d912be2df8677090e3ef44ad8fb90bf2279c7278003095e3eb47da8429079a3ee42118ed70b7e04a4a6884091bee11a43e744af9f6a108c2de8ed680073ed421181391dae13f427f8fb11b06395c04580990fd61fd43fb88ab13f212ac2578fad08d213a45128003078e57647e04a1d810608c420483c72519279e7de89e7090e3b5c09980e30cee3ed408088090fe254a46c149f9a9924a646fb8f912ac1121e24387ad830a393a243c4871bee27e409980df0f59121e4fc86771f6a16fcabe8d8308d2061472b8e4f0266037c2438fb1082e12acb518100890f55f424386770312118a4fcc1851c9e06247de89e789da264e7dc895b8bba3efa368c6d1102122ce6fb87ad9b064d24a9746778bc23efa206cf131f7e19dc2ec840d1f711b4665f86d08cef3c4c33b8fb48da354bc6c14677826a3ef46448825197e52b46c146458b7e51bc6c145299cae46c2094cfbf0b3e3a9c7dc84fd0b26165c0948fb50c02108c29481851f623b5c07189731022205465f8b9b1bee5c540438d831cae02622cfcc9101ce051c88187250b3e165c5d282a912b5167e2fe819104d114a62f08fb50846147475384fd0b7e3ef42cf8e4f030a14a476b8fad0b7b13a43da459f89da27e2294c4290bc23ed4211851d1d4e04e4023805309fa061476b80e312e6203c3648d8304624e6a094cd830bc204a4789440d9b0604a67de85c3028604a42948ed682533ef40a185c30186077c412840d1f5a2014411880f171a022c72781291d4e038ca8887f309fa3ec42aac479253104a66488ba501ce051c09485190a3e1552094c14701ce050c0ef88230fee04a40e380a11bed) (q (ReplayFast.packedGroup 6 0x25c7dc81390bf2000c7278fbf016213fc7d880ff1f7a13b403f8ed714ea22ca03fc0111e26103475380971f7204e42fc80031c9e03fc7de84ed0202200c40d87f7016213fc7d884fd1f7e01fc09481710b6a153c0b08a07010e5c546fb40ff80223c4c2068ea7012e3ee405884ff1f623efc0c48ed703ce05c407f87f883cf00447898d8303123b5c045840d1d4e025c7dc80b109fe3ec427e8fbf0006393c2fc813900fe04a42da92990a9e5e440b09577020105c6246825881ff00447898d83032a3e940c48ed70006393c2fc80971f72201440e80ff06f22a92058c0031c9e004478980971f7210347538129121e2f2c4088fbd031232fc402881d032a3b5c7d28d8301162e141aa8f9f1f563d2c23d400382520044789807f029e02c40088f13030a3b5c0c98fbd012e3ee42068ea7093a170494480031f7d025e0088f13012e3ef40ca8268812f0044789815700fe04a404b80b1a7aa3ed204bc269093a15dc0088f1300fe04a42fc81871dae360c294854f0376463c1b54011825232440ec80111f72079c1878371012e15dc0d18b5f08cd025e7de85811f7a3efc15f81e71f6a0c3c0088fb90eda3f0421281711d4e025c76b818d1c9e0dc46c180c3006a01fc14d81290b6e16e427e850f08d2243c7d880b1102a37dc0528279075d0afe1878fbd02e23a9c0088fb9012e3b5c0c68e4f1b0601fc14d82bf05ba13f418142bf83ce0c3c7de80111f723efc3b686e71f8205c475380971dae063472783711f4a01fc6478c8b1482292c26a92dd119e0bc427e850f2ee23ec4b5e82c9057e295c316890a85e3079c3738fc1061e05c4753804700223ee40ac8d83018601fc14d81290a9a4e242da8433085a10043ac8fad14ae5c841788fd31ec60c445154371812e3b5c18780111f7204a40c781bb11ed0c3e0f380111f7201fc094830f1f7a06ec8c792b706d50c3e0ec88a1012e063c76b430381be044cbf8881083cf00447dc84371f7e3244094807f0c8a195a0b8c0111f7201fc6488396812f00447dc807f025232446c1809702a605c475383031f3e0c3c0f3854c861f00447dc8413086e10ec7da8fc91f810c0e648807f00223ee404b81711d4e038c6c1829b06e2020c2098437087610b47838fb51f820444aad823f04720bdc7b18a2b1ee9025e6c1808b02ba00447dc807f0536393c070830f1d4e0c0c1b88413086e10b47da8fb11a9e556c3f787eb10261fdc40d811129ee057c04b8df686e300447dc812903ce455a181cf9f1c9e360c1b8830f1d4e525c3f78303102607b2187ce4f02ba00447dc81d900fe04a4648814d072e3e7c187837102ba00447dc843b085a3f047d88d4f24fa1fba1cbc14d0eb21d943448a550a1a2a8a187c54d002e0662181cab10fdd079e071807f053613f42bd417182a6582496780e7220643b4286891e812f0cec1c78f9f1f5609e43b68fc08023004418781712d6d0046181830f02e207640d1801103ce3ed2008cd83061e393c0b88fbf0b8e00441d78fad138e025c75341e79f7e15741878e4f0a5e0e5c0f38ea708224cea0f3c17103cd0e5e03f812909fa496c2da8ea708f213fc7d8430f9f7e01fc187846f1dad0c3e7df807f061e05c40ec8397114205c4b2343979b060e5c0b8807f03b222841e98ea701c611f41a98aa510421fc4a4c447d9f4a01fc2c488da88df063418743d381ce55c21cbc171075d0c0e0b881d9114105c66c180c3072e3b5c0458fbf00fe04a41e981971c9e03840b885c71f6a11bca7e8803101a1fdc407881b119205842a7830309fa16d4234848117da37da181cfbf00fe0a6c29e811306063a9a237c52f08231174bc843d39f7e076403f830f03350e5e094818f03163ef472785c307a506e631b848b270105c603f829b28dd01fe03f8cbf03723c4c6a7817109c501fe03f81b902e237dc15d81cb1f7d01fe0dc8f131b06030c4088825072e3a9c09a81711bee01fc0ef8fbf0382072c76b8fab075e07b404582f7071e2c74908846f103d0e5e0b88df7038e3efa0b8c4111dae0e5c2088ed702e23a9c0de8fbe82e311f42088ed703723c4c04f810d026a075415d83af02b2063c2418d831f6a54bc3f6817088fb104476b81b91e26142c7df81c3031e0eba17dc135017a0bdc1d381ed2a7e204423482fa88df06e47898e4f027604a4403881329fa11bc0e881ed0a620af419b84fd05ee3ee47cf815916961532208c1b91e2631843fc8cbf017a525c6c1427f82a2132a0f6c135183506e67df81b5036e09fc0dc84fd081a3a9c7df81ab1dae038c0db81b51bee011c094859f006207b430581f31b523d8c20880391f6213fc7dc847d24a5167e028807f23c606e42068ea71f7e06ac76b80e3036a37dc0db80470b3e3ee409c84ff1f6210ac21784291f6a3f047d68f91007653143fd88132a4a04447cf82f718ee0a122cfcfbf036e06d463781b909fa06ac76b8df7011a103475380e3025210dc2168fb51f623704aae85b30ff2153c7ce447d811a10dc2198fb51f5a55741e4927085f720742d9854f140d09666fb846908f22fb47c88fb4837310347538fbf03563b5c07181b91f7225cc40a87fd036a37dc4218d8283733efc0d581b7036a01fc0ab847d04b2035c0dc42599f7e06ac0da847d00fe096402991e284b33efc0da8fb51f22103475381ab1dae038c0db8fab1bee) (ReplayFast.packedGroup 6 0x14c026806f13c2340c2a683d31c2d120e3df847a88fb5eec02989411292340c49f83f5208212843df894a88df276c0f3816d08f9104623d97bb213a014c02689ef0936385c24184a120821bb43b389c108de104224dd09d08f6126c029909d009e14bc29289d8893727bc0268053009e027427e848309420b74618904089074594509447d8752505223dd09d093611f421f804d009e286c23d848313b21f244a98a1303ca2f4c0e7447b9396286c4f784a32d825aa44ec8741226a1cccbd9807108f6263a251c9ef143610fc029925f0f1a135c4918577226630342ab815d282a0e343e580b3007a282a24dd09d13d2126c243c48712a5126eb61848b8b023032243c04d009e0794bb7448380a6013cad4447d809a014c24989b888f70e3452f446f80a201343178df108d63e32208c053009a412c710846b20ad103639f93a487a7274c29889c2803f007c4e743b9868e160a1dbc6a32ec90ebe26c87870e8227aa1cbc19f2e92068a055c74b0d6a2294977843b228209341cb974f029a02148a78761096a1244055869714a90e5e977843b228209343a586b5114a0e5c04284b514610e5e286922c864b16641924371888a1a62157c725055e1c5a1aac04d00a62672192c3a90f6d0c7e2d88a8c86231c7cb31430f889e05b42d3892085eb5fbc54342c391b6504c1bb82f505860c0e2d396c281f31e1c22480f904d10bd61bb858108924e0c17a86d504d10bd683a816d11b50bc6310871685b31e2c5d542c98f062a22161d3832bf210c4a168268858321ac49384ac857f11145724279864a0c7cb0442598482091436241ef9e5a1eac7a741e7a13a293a0c5c0ef257105c621685d126cd05be3118ca916f90296073812b2b8e121a04dc09b1bfe05bc0528dfb00d601b40b882f7070a0d420b8c09b1bfe013c6eb81911b9a065470f8e2300de529c2768e190bba126a0b7c09b1bfe02946fd8de91ebe05bc6c38dcc82df013c6eb80df006e04d40b782f7294e130408882bd031620520b7c037014a37ec0298e0d00a237cc0278dd700d601b41a882bd001a5dc440484ff1a6a38643b68e24813705c46f4816f030a376c56d8d2b014a37ec0288df303ce0af4173809b1bd5079eb9a816f86ee02946fd80531c1a01446f9804f1bae01ac0118dcd21ca37ac0b781e71cca569485b8e250c5e132cb368a0a83cf009403783ef1b9a013c6eb80511be643946f580a51bf60b641bb82f482df05c46f481e7057a05ba0f3c04f1bae01446f990e51bd607bc732416f80a638347038415009e375c0998d2b001a200c404880d111a1fc4464816f03ce386427f84ef0a79079e0298e0d009e375c09980df0be64ea40298e0d082a02946fd80511be6079c4cd8e2509fa18bc3a241ef9c0e013c6eb813301be02946fd80531c1a184c13c8b95020105c60298e0d009e375c09a817103de37ac73286131a563d7cb9a8dcd04b2381c1e4938d00a638347038415009e375c0528dfb273209e60f3934c84b3014c70680511be618f43118e250472106c83e41ef80a237cc0b8804f1bae439417841719ebe0af40278dd703de373400688090fe2201401b813503b2014c70680511be618f469a8e2504b237ac15f87df00a237cc0528dfb00a63834695816f04f205c215fc0531c1a009420a830284b30af40278dd703de373400688091066014498f8df283df0af40528dfb00a237cc1738deb1ebe34ac98f88311739062e0278dd7026602946fd80531c1a01446f980231a6a38940c5876d046638646f584ef0621062e0288df300a638340278dd7026634d471280a51bf618f48b5841902e10296028804f1bae2a6c16480a503160afc6e6418b9a5600d416480531c1a00941608de916d6062c20d84151c4a381c9a395391bd6184c0f7418b859201440278df31bae04dc12c80e30772376c0c58dfe858334ac1648051009e2a6c6f982371bae04dc035863d032206146ff8ddb15b6038c71181151022203c40e83b706aa000c702872d0bc2177470a8e1908464e6a052c2bd00460b046f582c900a2013c54d8df3046e375c09b80531c1a18f46958035061e37343d982c3102a37fc1308003018a2a3c05284151c4a0c46ad28e06861f0af4b9a42c18592013c6eb82c5058237346ff8191031637a469587a51bb50b2616482bd009e375c0298e0d1c4613fc70c84fd066a01ac037854d2e6a17746e68de9058a0b0ca148deb04c237fa181d3471c0d0b261648303009e375c0288df305920c3c430821c861f014c7068e15082e01440278a9b125e375c71184ff1c3237cc11b81370c7a25748b58de90bba260425184a912fe13944c443039c2a014c706804f00a20cd41948dd71c4613fc70c8df3046e04dc3a1821d065e2184154892d12ba37a42ee81b7182d0bc6b9a8dcc8593014c706804f1bae13fc70c806f00d613f45108e2283df01446f981ef009e375c54d82c91b9a5cd415e94cf105a20dc4aa42c9858a0afe93087b284f310e4118841904f208d46fd800301b219546eb84ff057e13bc2768e0708ba387a15fc43901b219546eb80df175e47a42df829b93fa50ba13cc4191bd204ec5b5863d046e41f212cc23705fa161a0f3c4ef02e31db470c412989164a6207fc017216502c61e4803b0096025e11f806710e25df203fc04924ed0046a11819880070044789840d1d4e)))) (q (q (ReplayFast.packedGroup 6 0x1cda275c01f0b9d0a6600f829889cb007c73e44e3803e585226dc01f0f71133e00f8b60898b007c36444c1803e2b1225dc01f23e112d600f8cd885c7007c17144b1803e416a256c01f142d12a600f86168947007c4a14389803e0e2224dc01f19bd124e00f967c8917007c9e14487803e481a241c01f1a6d11fe00f91e282f7007c0bd43ff803e0ffa23ec01f126d11ee00f91d888df007cb87444d803e15d2221c01f0af9103600f90d8840f007c103436d803e0db21e9c01f2175024e00f80928797007c8e54387803e56621c0c01f23710d5600f90b485f7007c8d641f1803e2e820e7c01f1a1106a600f91a8831f007c896417f803e45b204dc01f1a19021600f8cb080ef007c481406f803e234a036c01f089901ae00f912e8067007c0194069803e0212029c0531df2351a029cc831d15013e0bf8fd8809b40a42e39022807f1a8497640258d3643da011c4db0b91007e034801f00d6276200fc06b007e0094026801f007e008c029804f0a4a17cc0e7895280d301a401f801f0bbe013404d85d900a6013c5b784f880d7577c01f4069807e008c026804f00d2073caef895280d300fc00f85f30bee014c02790632f5e413201fc03f0b122f7401f405185f63b1a01fc03f0d62007c034806f0d7a133a01fc1f10f2e007c8ed8a03009a026c00f806900de0a545b784cf170627f2011c023007e0144035402380a200fc2bb81f10f2e007c011806d2566573c1c5872728aa1d8a035cf1102da254a028d5df00a2014c027806b2b522762035c06b02d6254a035c051090e07c40ae801f096201aa028c15d03e201442cd816d02d6165c03b89d900d7063c1c889e900d626e20c7c997130e264203bc01f0bbe5632035c8cd2db1014600f85df00d601a4036806f03523f2c1c08952807f014401f80770b2206a203bc051003e00fc2e9815d03e201dc4a0859b02d6165c4d6899713a20e44bce844280ef00fc035806900da01bc0c78fcb00ee254a0c7c01f00a200fc2e985df0b36070c0b5859703e210340f88391205d00fe1aa816b02da01440ae81f1007e27bc4f489a9072201c41e9913513b216b423d403f831e01441aa801f00d201bc2d6803f099d063e02881f106aa070c0b68797003e16cc23f9616807f2d9c0c7803e86ab0144035806900da01bc0d48fcb137e254a0d4c15d03e215740bb89390722254c0d49183125648a462941a9a6125c344994051803e01ac0348053009e0d540c48051205a06a42f681eb0a4a17dc1e5893e80a30d540c381f1070e05b40b5838d00a601441c9839112fa265caed9115081b26443c68994870f0e4c1c8893527d224e21aac1f106aa0e1c1c68393072224d4b218938870f0d540ae81f10f2e014c206894102ee24e42c0902d075641c44a4914312a6248c4339309070e24ca206c35502ba07c420681e710ca24f2206c053009e1034ad4893e881b07c400f873109ae2404b7886a1127612ec4a5435582ba07c400f8053009e58740b6816b071a0d5432389970a4a265439884d712025bc44ea86a11322266425d89a086ab58740b6815d06aa16241c681f1003e014c02789e908de179429283d313b10d56b0e838d06aa103223dd76113710d568c1892b03e2007c23d914313be48a4833835513c111ee8c1892b10da44d42a9440dac3a0e340f8801f00d20144026804f00de110c206846f0f0611ecae78f971d92386c7aa81351bf23eec36e89fd099d11ee42892c488df0e344f788651395110e9848963070e27a2206d06703e2007c029804f0be214941e989d926120e1c4b043d38e624aa20f8c1f1213a286a1aac05300a21b5cba341f183e21f043df801f00d201bc26783550d721eacb0b41f187a607c484b840d142629c42c290b912a510467c082fd1f8d1036262801e87a7007c034806f03e21e141e98411099e1ab420644118d720f4c3c2801f081b116434c43d380a601341e9924d1356103484b89ef1426276416e8c6b079510361e9844116ce254a1e9c01f00d201bc26783d31372254cbdd8a0b00a601440279201120e263c4ec83f51f163afc18083a920390f4e00f806900de2d9c26743cb80a6013c4d941f1a12e286a00fc04d00a6315400f809b00de07c42c4918e83e326e45b78053009a4a746dc409d8d761a62021d4cf26663cda010c28918f5007e84e8021003e027450989ef00865eec3d38a0b03e227a41e58953064a16bc4dc89d918ce14c44e543cb80a601342508eb7137107c62d489528087007c3e54021803e02743e287bf1396286c029803d14161cbc4f7802113b21ef44dc96a913d2168c2454021a2ee249445c853116ee110a00fc09d07a6007c2f185db0baa1f1c3e48a1322ee249c8c08021008626e42cd8952808724744ec80258b2e254a010c40d13d218ac1828053009a008462a89b8804319344ff864b13961354012806f0e464d34ae183db22ee248c8998043004210fc8ee855702ba07c44ec8ac9272e066a0f8c6510ca645dc49288b9124e460444f86a50e5e0fd45bb91110a0e11cc67b83cb0a6613ac071808d0fbe1ebc0f887d0881b16444a9401f8f82007a1e9c40d0f8e282a04ec47b0f8201340298493013a42744dc409d88f6104484e846f08fa120c1e984a1013a0b7468189e8813b014c820804d1c22013c04e85251c2e04e427f89d127ca05b477143d380d6) (q (ReplayFast.packedGroup 6 0x9141208cbd18fa10ec14991fa84f3016411b823900c7324c3b68cbc80b301645de8037029a0bdc02a86090c0a018c62f8049043620dc41184f11842145413c8b97017a1f54209854d0b7e0154b8842798a2a0bdc304860500c6317c10d8839009201645de80370c0e0c5413c4657886e4d62278c4f10a2b144c65d44f185ee1824302806318be086c41c804900b22ef401b860717ce09e660080e10c8e1f42031c3170646324c65382791842018c5f38c01029a181c30283b118fa330406a82490bea477c2588c4d195e32cc2018b9680c709e46108323194e0c5c6498059177a00dc02a86070c0a13f40928515195e012c32b8cab082a0fec447888d11061f5403180b909e232e42f496c48caf10cc1f28637876231f21f2c24901090bc628a8caf00960154098841b2aa109e61918ca7062e06961d98c9283172d6411b8245047a317c65e8c4b06420c9c17841318c0e181427e8515195e106c1fd40b7895209a2031c6070c060f9202cc06300b23082052c3b3194d018e0308c9316b20ecc6538279039232ea030c313062e4db488140558c1218140308055184204ec0a08135177a324c5f0806305ee0c5c8818c5f266a0c6a031c055184204d45f0813b177a05046498143196a04c45ac80a480ab02dc02a805b17c204cc0c28bbc80b706940c5405580aa324c0a2813d026e32d45de8be100b325ac65d40559802016c5de813317c204fc65a80e100b2015403081310c12181c03188ed106e1f340468b970c6e18fc62f40638eda32f403180610ca71814301865a80b702dc02d805900aa18243038b6d0116195c5f080e30ca5195e5b692cf035a2dbc5cb431b8c12180c18d40b780b60184304860505ee02dc65a813f027205145de8be11926061418b8c0118be086c41c8cbf0cad0c6e15e82e70635195ea4b8b6c816f02dc5f08133177a016c02c80550c12181c0c28c0116da038c04586538f9a1fac04c465181165a6ca95464781162db2286c08d07f30614600431b8402312a05bc0b7036232ea05bc2f700b2015403086090c0e181405b8b970636037407780e718022ef4046813d0fa2324c41c83170436317a18dc2f700c601840988b590c12181c3029403276243b427e850d195e247c1fd8895107e086c18d40b780c601840988b590c0e181406780b728064ec487684fd0a1a32bc48f83fb112a20fc31f831b98be0c5c6499103027a2ef205bc06300c204c430486070c0a00bc013812301ce02dc5de8469027a324c18b831b18be0864420889707f232bc21681d715b118fe3048605043118de0d680cf04960c5c9da90d723be4c5ca108c7727d502462408090801f0d1c007462b8d421a8c580461789ca09a20bac64d02e917fe19f81db0781101635b822d20e25a0c1438405015e11ea2fec7ed191117e6aa78143026a45a22a9c7412f99152e2a19324859f13b49ae42c9aa22326a13ec26d2c59007600e861d003a09f416482cf14b914e6baa90f9241d0b3e13e801d0966111430980b527de569a13ec01d17162c0416785f7003a09f426a861315024774467884d150e017417a82fb241e58d455d42fb852a0e8c13390f92ea90b3e52e8b8b003909f62bb857916ce2d1a00ed09d003a01745704225a1525b0200ed09d14ba42745ab8a8705420d4c17a85f709aa184c54086030efe089417d81e50b0a30fc2cb8b01166609f48c091f916aa14e455d8337003a4ff443488492cf60b3c0ae969e8a7357bc8388447283a119213ed09d187e2c0421f858503ca2a1c15085f709aa184c54086030efe23443f494110e721cd40ae8abb16aa066c13e83a326d6054432f855285f72d5c34d82a1142a17e4301854f168e1f2c2bc81fd160216cc21f96c10d46128461684fd11a2233c46a91530dda227c471884d0fba236429b853908e20edc87b8cf50b9a02f4145916b0e75089684e8b570bee089417d8b470f96152c0fe8b008a9710fcb6086a3094223446e284c7913e4a4217dd09d03ca161434f85fd0bfe131c21b83a305f60aec148836d0b361b6c0ea4225a13a185c0f28585187e1a7c2fe85ff160214bc2a185490a9612742638b3300d2319c1128b548c2f2a1c55d833716ae2d1c3e581fd1602128482c8c091fd507f623489fd016a07f22f2d41d2b6509f61d181e50b0a066c88185e504f9182e0b589f08bf3427450c45f7a13a2c8a2f8c57911f517be0388579261d17ae25f848a8bcf13b471b45e58df2410a2edc6bd15cd17561bc8337071e58ca2e9c7d901ea06622e7d36b0ed223e22e0d0a100e116f615487252c122dd418d90e0809f013c78f4343868608244cf45b98e9e247a2d8c295074602d48cf45a38fb2042a267c14927a90ca60b6891a84fb0e8c3a18329039a501c381827d099d0836338820d26a516263df858887170e2c5854589922646bc33a86650f350e2e1c5858921122c2a2c4c5852ba2162491f8b0a8b13168c2c487ca8b4734bc585447d85420e441bc97a319e5004e23e80128b3f164c0554117826a47b408b40ab880e02aa2cdc14d0961161e2ea85eb0bde179c992458380d61a62157c7d92d59007e00f82ae861f007c1874013803e004a2bec01f122d017600f805c8037007c00d457b803e1e3a2bac01f0f25154e00f8c968a67007c64f4529803e5cca292c01f0fcd142e00f8690815b007c05644f9803e) (ReplayFast.packedGroup 6 0xf349a18cba840318ec23a869883e30ef464941af876a329a0bec08d0f990296218808f18fa016402a86090c0e05248e3805b01ae08c460080a5262e4ae496784fd004e03745de803702fa324c25a90d3197a317c2138049035e2e5c05f808d210d06be304845107fa32ba0becbbd0c0a180c0be8cbd04a612bc62581f118bd05f65de8c01031623bc4028b8d0465029602c805b180208c40a4808f18fa182430281ad172e02fca6287fb1076224410c8c5f049629ac649818b1979023e02c86090c0a023c21880d9023a324c0528c210292471c1aa94470462093c65e8c5f189605f465a818b11da23bc41b882f04360c8c17c8bbd194e06bc967417d829201645ac817d025704ac4b68cc0814b023c08e8c9300b202943d18bbd04ae32d42cd89f70462093c60082011895095e0478059014a1e8c5de805504ae117465c84ed16da030c68740a5811e0474649817d196a029412bc5c30467117465c417d829a166c1aa8231049e32f40be8c4a823b095418940a589fa029410f8427023a32f210fc0550a7d04760478b5902390296297808f09fa2d6446388d7031632f4052811d883232bc1e69595179d02960ec82490149041621387110315023e08e821f011e13f46108cb3196a171c21180cb014b32d403a8c20800b00dc2768a2d23d223044628005100a45ac19e8104811f04746108cb3043e32d42e380cb00b2015430486070f462ef401b80a5172e011404780dd01de30040468232811f02945cb804500b21e8c5de8037023a3084659821f196a171c21180cb011e324c02a939f00aa2d643f1823d046e312c5a78c5e814b0474610808f192609cc05242338f9a17ea10fc11d1842023c6498cb300b22d640a68433043e32f428a88f30255087e0a680cb00b201543048607048a109410f8c4b049e48745cb8b6d008a00d49cd808905e21f3406e812a843f091402c803905e227dc3d18c01177a08064058322823b023c64980590c0a180c08e8cb5086612a404283e5197a34441278c5f189605f43d18bbd03e30b149c8417d80721814301813105e2302c44a411d81aa05240478c9319661824302811d288e01a462f823104ae32f40c5936111d90476211814900b2181c3028435085232f4657818b11da22341fd84fd02fa32ea047ccb300b22d6430386050296095408e84b50caa4e3c65e8433195e023c610805b1802275c20181ad172d023e12a86550826016430486070c0a180c0478bbd0f4613f488183fb057a0b9c4478c4b105e08fc100408f96da03ec65a8cb30b8e07640478b9721aa07640a58059025345e40cc408f88d6023a08eccb300aa03445cb8b6d025232d4211811d0a0504a60a5805916b2181c3028cbb29f6144c600812b080600bc6578acf02524efa08ec06516da03445cb808901aa308405c814b196601642e3811d177a32ec93f8b59057a1c9459681bd06b6300208ec05916b2181c30287a309fa440c39282db0a4232bc1fd880129ed016602a8059196a047462f83210296087c6558233046208e411a8cbd18fa07c41aa80d501a232cc6108b9716da171c55a4233843e32ac190811d18be012402c8cb505ee01543048605043620dc1a08251046631f41898cb308464e6c5b643138862036432a423386420d0412882f70c12181408e8c5f043620dc1198bbd006e087c6558313194e012402c8cb500aa57046598431238e0ed4610434185ee1824302811d18be086c41c882f0c061cac6254327905e32fc3018ba316d90c5632d8cbc84670c8408e8c5f05ee1824302860301ce440c9cb82bd189608cc99b421f8642047462f821f177a039c18a8233272e312a10fc059196a107c08e8c5f05ee18243028123111220fc10f4321823a317c02c8cb505ee18243028c93046e086c41c888306422ef41938cab083e048a193cc93023a317c11b82f70c12181410d8839105e0c845de832318964ba402c8cb5108223d40c58cbd086a188cad2803107dd0c8e3048603058a0802190c059196a324c17b86090c0a047462f82370436210447a818b197a2d6418a8cab220605be4cf874302dd0c5617b86090c0a047462f821b1072220c41b804900b232d402a86070c0600ec20f87d507c613a465c819304e33084124c0c316d9062e3028603048a109c32d411d8646329c18b8c9300b232d417b80550c0a180c08e8cbd048a109c32d88ef11ea235c441886306820ecc1d882bd184231f4881814901aa09245de806916da048c6558429086232bc659804b1725048e303860309de0f8a08ec323194e0c5c6498637062a048c08e83551966062c28d8caf04e2031c5b6418b80b232d418a811d06aa32cc21184fd031609341918ca7062e324c193832116b2182430386050c0616e438b91030c422ef462582c5040220b444683fb195e0ecc86480d518410c560c5831719260c9c19082f700aa2d643048603062a1c5c48f86212206312c5de82c5040220bc42e8340862b0c9c1908b590dfe03cc18a8271195e10bc64e4315864e2d6418a8cb3019603046108b97035a2d6a18ac24d0872471c61080bd04de2e5a138c059196a1064025818b062e324c02a8b590c12180c5a7899f1896440c01c8bbd0fbe0b14a24418b862e324c11e8c4b03162d641208c7d03e609c437f8323064e0f3a13cc69908de586a02cc14d00b209e462f83171926))) (q (ReplayFast.packedGroup 6 0x1646558123196a01145f0805516b204a42e88cb91912209c0d1885f01d2589450482bd01e2324c10e808f18f904a60518015038204ac6108123196a32cc0f385c5197233040c6855d177a04a4653876b034904a60228be10f56313c2db848d09fa04a465740f1904a32fc45740a3802a32cc0228be1172e04b45de80df01e2028a096c12b184232cc02a818d16da32e42fe952e802b3004323812b184201145f080e3008e182430387d1002a2094408882103da04ac610804517c2038c65980550d0a1bc43438c8902be05848bd886f0aa104ae659804517c2011c3048607025630040718b6d006a1942095c0591956048c65a8433025613f492985dd197504ae0228be1030a2ef406f8037008e1824303890f10221f440c48b6d2c960224abe8b968253181c30284768247048c6108cb302562ef40228be10252038c1fc41299966048c610812b177a04b45cb8129025e06143238c00825304a465d412f808a2f8402386090c0e25cc408821b0fa104b66598123184204b410d80a381820164655804517c2011c02a86090c0e1f44051881108d211ac0898caf09fa4a62096c12b0a1a2ef2095c059195601145f08047006e037c65d812b09fa13fc0948caf172e4a64060846901e2028e3048607014504ae65d804517c2037c01b8423008e18243038605121e2dc44088caf0fa22db4044808b172e29d4600412980b232ac0228be109fa13fca648cae824732cc2e380cb08460164655804517c201540ef8823111a02f4657882b08d24a6427e8b7916d902f6303860509fe0fea02cc6070c06016405e8cb5083e0f8205fc7d118c902f602c86070c06016c65e842107c1019e3a0854c80b71d9c660405991122204438883f0fee203402c841300ca107c20e8421196a32cc65e805b177a018c0698b9710862db202dc80f00b5018e0228be10c1218140a9849b23f6324cbd58c5e80b701145f094a9001a0cdc3b68c9280b301646108249007621c402d8cb5008a2f84023805500ce02f40318c7c817b01145f0804700aa21c401d80670462016c65a80bd177a054c44180bf172e487421d8cbd17c6023a05fc8850fde54bc5b640bd807621c402d8cb51102203c0228be1008e182430380df0f9a02fc05e8b9701e302245b640bf80b209c205ec04517c2011c02a806700c631f405e8273194d02f60228be129520c04047c26f18bd018e120824300c5016e02c8c2110e220340228be100b62ef406f84ef2bcd016e01d8881011e300402c8c211106230402a805b031a32e42e191e6811f01145f080470c12181c047405b910200ec0228be1008e182430384e91972063402d408f81c6191c3e64059910200ec0478059196a13bc0468bbc80b322143f780bd196601640678b972bd22db202cc881007632ec02c8c80817b055c444883f017e220444688d7008a2f84302860301ae10dc2f9806924a608c427e865b03ee32f4657857523f602f205fc04517c2181420f841d0842105465a8cb3197a32bc0ab80d7095e15d405ed515014b317c649884b1895023e438880d008a2f84047935d1779023e440803b011b01145f080470c12181c0c2805b96da300404580e30f9901660228be1008e182430381ab036a30045cb80e302f9011665d80450292016c65580590c0a06c409692cf262e2f946578bbd09fa32d420c874529de048a022c05b195600ec30486071842023c0528bbd1976071c0de8b971802011405e808d01c21f443fc94c4814b023c610805b1956016430287a309fa32ec28981c7037a147465a8b97180232bc20f80bd0e8a21f4ab5408f984201649678bbd00b632ac302808f196a107c277812319762204438888d101a53f4af38c0101ba452409784fd0e8a32ba047c059011d016e02c80a5196602fc094805b1842171c65a808f97ca32ea02dc05b1802016405f92cf177a023c63e8b59262e4ae4017802d004e03c40958cbd026206bc64984db1066569440481ac825702fc02c931709fa05240478c7d014a32cc30386050c06090c21286c10cb223b44468cbb07f604b4657412980b202fc96780a51966023c63e86050c0604a498b92b901e204ac46f8833035e32f412184250d8219620d7c027005a00bc5de8b590262324c26d824106465694625412b817e016409492b901e2009c016802f262e016c60092cf177a2d64404812b197a04c464984db2b4a06b6a718c4a826313743ab412b918a02fc02c8129262e13f49678bbd006e023c63e80a51966033402a8243084a0bc429f8cb4825302fc0478c7d16b230841da83bd194e324c6608b152ae1016e02c80bf259e2ef401b808f18fa029465980cd00aa016c94190f3229230846498cb509fa171c1208423043e231c462883511ae25748b58323031632bc0248c4b197a317c0f9953a817f023c63e8cbb036207240d78c20814b023c63e80590862029465a81291842471c02d8231180204ac0d68b97017e023405087fb10fa20c441d863f18be092c123824d1926312c65e832302621e8c5de412b80b64b3c22e81a08253029465a814d00b22d640958219011e31f406480a5196a181428b8cc10ed61d9c65e8afb25360b4c17840a5811e31f40528c2104ae04a40a581f0814f181c3028419014d04a602c92cf0251095e0528c21011e31f465d81c9035d086e01a8b6c84030f34aca82008433) (q (ReplayFast.packedGroup 6 0x12c00280bd00223fdc0cc40119cc2402c00896e900b601d67e3823d01c1016e8058e61006e3ca40a1954e80233ca401b8fc7077a3e940a191bd1f8e08dc7c0826d1751001679480bd09fa144c28e900b1ffe050c20c81271cc200447e380751b36016c1de80051f4a028480740e181e23db2050ce612016106466380a12dd2117422d900501fa09dc6ff40a182862e0429d405ba0163ca466392550b86403c45080911bfe1174a978ff92dd21fbc442805a80eb04bc008c1271cc2144c805851d1ffe106479484fd017a00440de81c91dba3fcc03a80e1076a49547d2811d2dd24cfa008cd9b0a26331c59680ef24aa00440a581271cc200dc289900b0a3a3ffc20c8f29028602f44e392832b5a3fcc18b8dff1f02022405083b50ff63e9403f8355202503be79485132016049c0d18d9b0286066494180ef027e2ad46ff413f8aba4fa453241278a3e146466380e705d6051c0738519198e04bc09385b9220504c60a380e7198e08dc122823d1f02404c7b68621168104be0e48ba8811f108c0479343200904b620f845d1ff104ae071804701964eca094cff9137a011c8098ff909fe04e420d896702523e9420d803503ee18bc3278f81260609bc05d8dfe8253106c01a80c504864c0a091c3b10005045e7948fc7028200dc3ef88050faa203c0a68eb501be045600681119d6a3ca47e38141066e0442078cfc7198e08dc12082451f023e940789012820b012c31e94c91ffd00e609b8047047a00e42ee81851dba366c5d88103998e031c05d90051bfe034e0da8644817f02fc2ec9005084a1db480940bf82b21534287876d1ffe106c80940bd8186366a053c1b3034e3fcc76e83010e4220f45cc400182aa035444380012026075c25a84a91ffe3fe4805849900b63984052c4e90093064c8074001a00a366c0008f6d009239840c28edd01161fc4a9540018c96366c802807704aa0294214800105ce257c0169396814b221c3f890051b36031c03b84131ffe02942198ff907920f843098b911cc2216ca4b80a7201d02967ff80a51b35029e0c48edc814b1fc44549005018e525c76e80a32cb2062469e40a388d211acabe8dfe8003221c3f880c71cc210b4214900b1ff2000404c4049910e031c03b8413047e028c805813f130a26d46ff80492251028e209842d08663ffc7fc83c92d21023e20c841f1ffe0f347fc408d81ba18841ed824f198e0354254900b083e023c73096e9011a3f1c0aa81d71ffe028c4ac8eb509fe040c98240a3863218e2047c4a9201603540a780e701d254541aa8eb51dba3ffc802826f09fe4bf46ff408d8952402c0a28335083e0374013802f03e60f6c1278e6109b65ba41088613270a0f9a042c0cb082e4e82031c9b12689016e1e4841507bd0166127808480ab10dc2f99252808b090c064874c802b01145f08055177a037c02d8cb5011e25cc408804517c201545de880500b632d402c8cab002a0b3c119405b80aa005402d80591a4232aa02dc06300b62e5c02c8cab002a10c45ac85f3081606d465d4063802a016c5cb84811975016e3038609008a2f8402a8bbd01be086c0238b6d011202fa02acb6d00b232ac0468153002a10c40228be100aa180c02d806318fa006c06c83550962511c12780a5192632f462f8c4b107220fc20d82fd105e205c65794cf19a60af427e810b01ba0452031c05b00b232ac046801500c632f420d8caf079a541c65d4063814602340a980591956005421886090c0602f43ff80a700d2018c1298839189620bc0ff40bd81460164655808d04360054218804517c2011c3048607107e20d403180d701a630845cb8089014e1fec3e980dd2c4a0c6c0f840a7802a034c4218b9680b7028c046821b008a2f840238055014e20dc0528c7d018a1f8446b80bd00b632f205ec0a30ca50296046815300b232ac00a8431008a2f84302801b01b212c4a23824f0149029e051808d043601145f0804700aa181430188ed0faa030c0628c2118fa12a418a40a380b232ac0468153002a08c42588c7d0482090c11d8c93197a312c3118b90811b005402c8cab196a2db41198577002a016465580a31896023412880a6811b15dc0518c4b022e0164655804517c22d6430486051926048c0468cbd268e188c01883d1079a0b84b9d8cff195e1c5c0b78419017a18e444a8c5f107e5eaa046c08f04360154082818b0b8623b40468c208247086c02c8cab008a2f8402386090c0e00bc06e80e9268e300465e808b0fae062a08bc01500b232ac5ac8231014e324c1228241046e32f463e8c5f01e34d1c0178b4e814f05449cb80e92a6a067a051c0591956005421880a3047608f463e8c9301b214a2051c0a70b8630840c280a31801029e0478055014e32f421381051926554c10d805919560054218804517c2011c02a916b151e02e42948c7c814f086c00a8059195601145f080470c12181c30280f11926029c61080d7029e06145358c0118be038c045968b1095029e047821b002a0164655804517c2011c02a8b590186029c08b8caf05fa080462f40f180b232ac00a843100aa05442ba849b06aa308405c8c7d03be0c9c41240a3811e086c0228be1008e182430380e3011659e2047c4fd011d017e2e1951100be1ed2047c01500b232ac0228be109fe32ec2aa8cae802b086c65d8b6d01460054659812b1842) (ReplayFast.packedGroup 6 0x366c65f806080b7001475a8edd01c600e401a8ff909fa002402d8fff00ce02346cd808b2016107c0028eb512e622fc4088d3d197e10ac0818098811b064c00440678072402c01a8ff9014a002202dcedd006a3fe401c900b001202940028039006a3fe41e48eb501c6402c27e897328c6279201cc5450012061476e80351ff200ec0028eb5008e331c6cd90110bba2a8402d81031f8e00e4a4b81371eda1fbc3f180590482000a01ac009006a019c042c5dd2021019e6638009006a10cc0a78b5f00ce40442848085005e58943928b7d16ca12a413140858866064cb18869d0e463bfcae18795070e5cfc00f4035a022001475a900b027213f40048d9b006a02142df85e1200a108c29d88c1197e018403f4085806a366c80584fd00120234042807f0862001475a8cc701c625cc4088815197e1ff404786450021023e00481b5108637fa046c4fd0012001475a81e7035616b476e87b52512104c2138419200a11fc75190131ffe199c87d4089830a002203fc1851db900d66cd8035000a3ad4805813909fa00240a78047030a3b74071807f0b7e14dc04280d7086201a408182311aa21f52042c009032634f203fc0051d6a00240c28edd01c6366c80584fd029e25cc4088819197e232403081e7251229b42d690051ffe035c5dd406181161784a95900480b7107c20a900b0a1e3ffa02bc5551ff1002680880051d6a3ca409a80092016015c76e805b0b7e02f4a8881df09fa13fc4138fff0b0a230c80786010aaa35e47fc405b9e52404400480571dba366c02d900b24aa001475a8cc700c213f427f8fff2b7e11e4215873f081200bc1ea82eb1f8e1ddc1de942f1f49018600287a51d69016e0028eb5026a51ba02bc009201640447948057031a403c2e18d9b0186001475a813503ce077c0e088252b3637fa02bc18d1e5216fc0049011000a3ad430095ad1bfe4f4c6cd4009a02200242ec90051e5202f42df8d9b000a3ad409a81df104a32fca56400982a640440028eb51e5204d40238cc700c2401406580090dfe1c1c284854d1316104c216843b1ff23ffc809877100760f2402b80971ed9002666380091f8e25a43ac82ea80130184802805b02a6001475a8f29026a011c004854d131610b421d8ff91ffe404c01d8245010900267948061200a032c02d84fd0011018602d81532022001475a8f29198e10dc2a6806709fa142404480612c4a03a476e80bd2a2101860a9806080b7054c8088f29198e016c80785c5200a10dc2a680670a1201fc044c96905d501fe0a98f2900b6403c2e29005086e019c1cb80618e4a0e24450405b9e5202f40a99011000a3ad409a8cc7031a05c476e8fff00b615344c58657082610ec7fc9005202600ec0588f6d00ae3f1c12283bd076604ac7d28ff305fa09b47c0405b9e52001475a818d1dba13f40e888111a26366a004c0051d6a04d4004405792d24e5a025c2f7000a3ad43b690cd0821010e0028eb51e5204d405e800983be209465f8823101e519400480991b3500ae05e8f28804f4a64861907b265e507c51a4005800a4042008d52f1bfd001600281b100223f1c0158edd004e1774289896b29be398409e925d1ffe012ca7c900500ae010c6cd40579f8e08dc1208245047a01d47c08fa520263db40468ff880870cac9968ff8804f00140d880271b36031c80285e1099d009e6cd80111f8e402c0a2802b1dba00140a481b1004e3ffc28e808f2ae624c40178e612686401403180351f8e402c0a296e9020a532403a944b1bfd009e0158edd011600d40088fc72016009c656934a804f00ac76e808b00223f1c002814903620904122813100ea3e94809802706aa4012015c0111f8e00140d88be729f6061427e851d2016338c7308fff1b3626340c48dff201e022405d84ed0056133c80590051a7a028c601402ba01610640258e61006e3f1c67185bf0bc243fc8028075004d00460088bef1bfd0046002898d002224c401585d7034100ae6268004802300140088c4c804f3fe4b749300802300144c681b1198e2cb437c814929aa175c2c997150342009c17540059e5202f400280110086402c92a85c3201e04b402b8ff71b4e3b747f9802b0296050c31e8dff076a3e9412a811d01b20d5432a8ff9202610ac01d94c50ff601fc3d68f81047e0c5c5158f6c80af04bc02b80051789015e79480110086402c2e1900f0b7e00140de91490aba244c2db4043808653ec0cc4011800a3ca402d8fff00223fdc76e805701a237fc4e6813b1cc201843d140579e5200140088ff71dba402c0a1860f0057071c5e2401180b63ffc0028f29017a3f1c0a080e12016023c07381c7299200acb048ff92dd240146cd801100ae28da073c05b1ffe0384805808f1e52001405e863d0022357c5d440e19e523f1c0a0805b1ffe0014a7d8edd0c1e034621681c729a200bca6f405b81c23f1c02d94fb1dba010c7308f290276053405e835b03be487c41188270fee49f4a7c9013200a10ec129955d00d20ef46ff80d11f49038602d94fb1dba010c7308f29027600dc05e81df104620a43fb94f90eda4014809955d12ba34d41218dff01433e041378fa48087001466380e71abe1e8c7f982f7190a4de48818a091f020af41738ff90eda3db480986150085016e0028f292016050c02d81472c1253940e3860f1db9016e80584191e52))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad402380091cc200dc099800d201600d48028423101245ac401880f004e13fc7ff84fd002a49540008003048608d48098f81051e433201ad011006a37fc0028eb50012398406f803900763ca402095e6807700542df80431ffe10ac6638d4d007613f4adf84850d561a62021c00d2016001475a84ff0077009c01cc00d2016002473096e909da11748074035a0220054006900b001239840028eb5006a14d429b933a806b005400680351ffe00ec80292551a7a06d40c480cf1dba366c0218039001a402c0048e61000a3ad4024808b00890126118807502aa01a2022c0372b764d2a021c0cf002a16fc9fd403b801a402c0028eb509fe16fc0048cc7007606d43228d9b086210e4b7481288077003480580091cc2001475a80431e5100d600a800d2016002473080051d6a00d401d8f2924aa010e2e1900f08ba5ba499d403b802a16fc66380cf036a29d4a698d9b1dba00ec21586448077331c80280390c361a6201cc00d000a3ad40048e6102665ba40314035891a003480580051d6a002473080df026613f429894c91ff2040440487f1110e00d48029255036a5c546cd80872a5500d6aaa83c713c90056006900b0012398400a802709da403cb7480051d6a11748028d9b0846010c01a8edd00721fbc453952f095637fc234957c8073003480580051d6a00247308133178500d606f9497238625ca013c0051d6a002499d8e60802b003480580051d6a002473080df0266011c27e901109fe3ffc00a81011012009ca7a94c700ae4012013c0051d6a002473080df02660054080880d1192003480580650a810056006900b000a3ad427f8fff09fa002401396e8801b001475a80091cc2037c0998cc5002a00442df80351e5202f401c90f503be208c412880f100a243ca54800d09a61c7c14f833927fa3f1c424876d059a08fc8094039802200d479480bd0b7e001475a80091cc204cc01b80472a9e00e480285d9202100e600880351e5202f42df80051d6a00247308133082e10947ff901303be208c407890f295213f40254035810a00468088035001239840028eb5007201940088f290076529c19d8fc70eda404c0228239014100ee01d8dfe8083200c0208d9a807700d40048e61000a3ad45908d9a80230044a988dff006a002473080051d6a2af46cd401180224014065803b1e5100e601c803b006a004480280051d6a002473080df0266011c3f2841724ba3ffa01dc011200a02e406096c5036a37fa01cc011200a3ca40658035000a3ad40048e6101be011c8b08417084a10747ff90131ff2143c9974035802240140028eb50012398401a8083082610cc216843b1ff23ffc27384f30076243ca54850100720bdc8098fff1ff2001475a80091cc204cc662801500923e0451580b11ed90126099803717c6201405893e3001900ee8099005000a3ad40048e61026600dc4088815100a00e469a8b9f1f023db40f9800d057a257a01cc0c71b3500d60089005000a3ad40048e6101be04cc01a925309fa044c40a803b00725dc201dc0051d6a00247308133006e011c03b876d0006404c06684250b1d00e60028eb5001239840998037008e3f1c90f805900060334120916b084a02dc8094035802240140028eb50012398406f81331e5200d48078c89104620944078805121e003427e9157022100d601a8edd0022401479480cb000a3ad40048e6101be366c808855d007232144508ff304e6070c6ff803b0b6a11a4a8d87fb100e204c08a403b800a3ad40048e6101be04cc27e850f02263ffc40a8417173500e60089005000a3ad40048e6101be04cc01b804702b2455c3b680bf02e213f48098fff022620548b58b9b0462090c6ff921d1f4900d6004815d0331004600480352d6e001475a80091cc2037c0998f291b36015427e8113102232fc01d80391fe606cc008403b8bda3ca201cc43701ae055c03480051d6a002473081330072006c0bf90d30a16132c0018f811eda34c40538dfe8073001475a80091cc23f1c365921f049e048a01ac03509fa366c0028eb50012398406f81330226204465f952f1bfe56b48084035a02200d406b88f0806b10dc663854d22ae00d4809829b114100d67e38f29017a002473080051d6a011c1228035022e3fe420d8060806b3f1c0048e61000a3ad40238421048a045a004c00900fe001475a80e3007600d40248ff8806b00e480280350012001475a805b20161fcc80880618aaa3ffa02dc5f313150126004803b000a3ad40718039200a00d480880490072401400485e11b36064c80780d7006a053c0028eb5008e04e43f9841f09d23ffc215847900d2040c50e403b8072401401a80090076012602a900a8077002402480051d6a04e402d8dff00c23fe420f8819119200e480284e9007610ac7ff84ff0a7900ee0028eb50272016c6ff80611ff2107c044803b102a002401c900501ae053c023806900ce08c48b540898072401400485e12021019e0048d9b02064042030c039200a0024663843120221784069405baeb202ec6cd40398072127401a8009032640442ee898b08cd00e600481932016108c6cd80c7093a34f40448edd292e1fd445584ab08d2001475a87ef1026038c01a87f31ffe4a642334035801206148088edd006a3fe401c900b083e001475a813909fa002402d85bf0bae403c274853b1182) (ReplayFast.packedGroup 6 0x427453f412ba13a2caa094d09d15ad049e84e8b488247427454f411da13a2c5a08dd09d163d025684e8b1a811b42745834089a13a29ca043d09d158d01fe84e8ae880df42744e24027804e4c543a9802700de157c84e87872a260252037c75f0ea61e1c157802702da066c84e806f004e05b42b8869302f61c540aa81e5011241b43e588ad05f501be84e8787004e16a42c8856512f21f2a013c78700de2dec043875f004e0d2c1a482b306160c3415a807f011a1e9c3c38bfb0d31023684e975517f60b8c3e5407f856615b4b8c83cb0ac61132013d09d0ebe1d4c3c382af00de2dec013876b0ed22d2c03f8a230756023469d80e30192483c5ec40e3a13a290a046c1230f0e570ca8680f5255901fe3af8753004e048c5a58bc70f0e1f043df95f907de16040718cf90d1d01be3c387530ebe0abc2c0806f00fe0814046407f80fe02043af84df0ed2570cafc40c98192046c80b84ed1cc5046e27784e91cd503264f69026811f023c6d0407f8b0201fa04ac97917b101fe043875f0ea61e1c15784d9145e1c543b5806f00fe0222046d5f9157229ec9c140898996547c0fc407f8052137c38a87872c0608a413082050666260c1d2807f011a061c2b5964d011102360cd85712e2a1a4c141407f89be1e1c03f8565011a178c0cd406f89be13841c08099079600cc0cd80950bc62f5a013c7870ebe01bc517814b09b2009a037c17700dd022684e81e70f9612541ab406f811201bc8ad4089a13a021c9838b4b0ebe1d4c3c382af06ee1dac3b4833514521f2c5ec87050b1616340449745071a0da45bd919b18260c1437e8927125646043ee8947077e0f043d88a43010e02241b48b4b0ebe1d4c3c382af019216343c38b7b233616fc1a9854f0ed61da40ef88231036058cb7b85df02363bb471784ed1dd1046e064811b2d31022615b857306ea114c22a82b90065021e04480870f821604093811d2da243041e59603178d047684e8581024e57ec3af87530f0e0abc04387c101120474161876b0ed216ec19889f32b86593c5a541278ebe021c2d487870b4a1eac2c08753055e1f040d0856716f6068c0aa957d231643046a18bc682471e1c26f939c810f42743af87530f0e0abc5148bd90f96021c0ce85e32bfd021e84e8a2917b21f2c044808702462d2c0d185e32c06110a091c089024601dc1314123a13a021c5148bd90345022684e8a290f0e1d4c3af876901121f2c5ec812303ea540c1e585e30c4e068a091d09d0ed628a40448bd902461e1c5bd85670ea61d7c07a93970ed20474161816d1526137c51789fb024e03e463141279696288c1d595691fda3fbc72c84ed024d02263a987870ebe048c07a811d011215842ae8b7b2c9e5432044c1230f0e02242b48128811342743b5812302da047416187c1011216ec0f34089ac9e0222091c7530ebe048c0d087870fb24e5a093d09d17122c1a091d09d14522f643af812b0f52048c8368126824742745ec87a90b0e1e1c34c87870abe09a41858c71024504ae84e812b14522a2c5ec412ba13a28a45ec87870ab604a63d38698824f0224091c27f0331047648c909d14522f640bb963c823710942138944822f06dc8604115868e04541c292e881330f5c2708098822b04541768e53022e153414a86b10741045e1a3811505da18d43a187250eea1b641344115868e0e144cf41138566215207bd09d14b50196032859f22824bbc08d9325049a12ea051c19f034603dc05141118d62122c03a4105a13a2972081c3b7051a0292080c33f2cb503f614b96c081e3011415140af874614ac11481a902d202bc85340ef90f61e72052c4a108e211b4052956a81d322dc45c9133124a23ec340912281cf1ad41138401092e01a2071c6b906e103860ae93c681bf22ec88840d9829a2d8a02bc4d30e36015a035c72f00d5001e003971281a705fc51f40d185425b52067cf191aa63f5a066c64d17990316363814104b22bca01fc731007d03060b480bf815e578205ed1a50f3902ee39a8bbe817311043dd8324816f1aa437a40b1870a0d0cb2b83d32c92138a055c72505ae1c5a053c7692b6502961db91372ee9028e07482ea81432a5c2de409988aa00ca04bd09d155d018e2a1806280f7020c03d8aeb00d2126c6b440918d7e2bda047cd3309de3672046c7ab2afe313a045c6b722e902260aa84ca810f0544b2e4053886610ec22f400580a63a642e28004809b013479940858c061c7414f95c480ff159c1c092af05661c5a03ac2990dc101ae32688fc80cf16b4032c407015656d2031c1e50b2e26ea030c6492bb2190a02dc1790a15015e3c08bac80975b4c29c4049872a335a023c353180d00d63998034808b0e8c2024043848e28aa020c1e5114500ee03e82c68073103402e40378e0e2ffa01ac39517a100ae3bf848e804f1e240c1401d82e600ca00acb51003a2cf2006c06b12ae118a002cd0b0009002663c8f6a800b3e146858eb905fa3f32000c001005640445f78dff036a00046638d9b018e031480280911f490006006900b000a3ad40048e6101be005401a900524aa34f4000853103123b746cd930d12e500060028eb50012398406f81330202003480580051d6a009c27f8fff09fa00d48029011084600247308133006e011c663880922d600047e38237048a3e04809863b0372436c34c4001800a)) (q (ReplayFast.packedGroup 6 0x5e410d816b22964514b1d839d06ee0a7409d833704360e4c46e80438726249449588590fba424c1df82130512458a01dc7230029006e14d8000802300442f985490bd2131410580da8023004402a8011086e035c0ab806904a2006c00b82628023055c008918b03d603fc13440118022151401d81570022005c2a2807705ae132c131403b869211fa008d3830eb21d943b6801102ae4e2401d835124a64a1c2199389037646d423081950896111c135847b21f2389c33583328077494c2199389008600ec3ac876500f61dac00882bd068e0e148da96cd218e03642d9922a80871d643b6815721664e2492991df08664ebc320403b8ed61d6493d801180761dac0088017216600ec3b58011002e055c0ca80aa80771dac0d1872506ee3d2c02181171992016c03d876d0a16020c21b8433085a0d1c01d90c71a5a3e647118ecd1cfe41ac1ec9059209a08e409983ac80b7068c02181171992016a021c1e303460d1c06a87590eda010c1be87290f0a0ddc0b982e904c505ce2848f3a8087035c06a872506ee3d2c1d5878912de4b641558185031203d40b98bf126fa0a0c02183d526ad068e3b594250346035400141a38ed650940ab81a324fe000a0d1c157074607aa0cfc75f055d041608280218042166410080e30042068c7be83a503f21aec3e08595043245bc0eb838d0b7e081c1c29649033d081e21f84d703160a9439c8781027a0a6c19b8beb0e3e21d445b8365078233d48ce946f10922dfc9fe40218f0a0b9c01082eb0432162407b874703ce1aec3c284690d461284103869912f610f40eb82210f56038cb6086ed11a214bc44f846d08e20fc45b7917115ee36d2110c58903ce075c21e80f709421a8c071828f04425b0437681d911a214bc44f8471013e2dbc709845915c50086175821905da062c0f3858901ee1e14b279707074a16ac0eb8201087e1a8c250800f05ca04f40c382a10c0a038c14796c1185a234444f88e308da11c4316809f004219e2176c6bb0b120e7ca7481e9040d0bae1758a0103ad0bae0f3858901ee1e14071807d05cf27f410042e5922608b49c985ce85c33cbc2f38f3085b73d4c7aa84e91e79053e0a792d6846b059c0d0403b8e7e19a401d876e81431e1c72980a0833f121c2c287c10f0a1c9439e926514a2067c0d085e1020e138a02bc60300ad05d61ac971681031cd40ba4079810201e42a3857a844b08d4422422181ee038c11281d6840f3df40f3873d2f3203dc11082db0b6a080435184a103f2038c0eb843f2d821bb4468852f113e11c423683f10072081c5b78d9f08ba116404795f517810b6e2c08221940207e407b803904023df40f38221040e368c25086a301c6075c21f96c1098e2342103c38f031507a61cd964283471cf43e0913c83271dd4013876e829f1e4401c40d38e4619b447440c78cde1c8c33680d2815b0a7c90c407b80f607a4859407b815a026c2a485f5029e064406386ff0e1a1c5438385a30a1601ec5b940c7815a06442a485f5029e031c3808709094609a2063c0ad030a053c2ee85f50be616fc0c990591b8a345c77880c70eaa525c83587f5084a30aa0c9c5dd0bea17cc2a484e526a2345c3aa40ad8326262c02a846681574e240dd806881470544152816280fb14c417740278ebe1d4c0138207015601f43b58581015a16a42d080a2815b0e1405681a2840f009c2c083852c920f2a056c78705ca1f6417584d9015902ae1f48026805300a4016870a81471e1cb5580a305ca02ac2b3819a80fb11243c38027069e0b6c3a9876905c200c4014802d003e0b9c17681eb159601f4233820715710bb601382e105ce0d3c1a693ad0bc615c41018bf085cf1d4c01380310f0e00a400f85610ab2572a170c58105b60b8456592b685c3178c1e542db8b020b6c224865c85b7009c3a982db0aca120a16dc5910b5208fc0da81b70f0e467c369869885af0d3423f42d3a13a18aa167d09d0aa5005684e8014858f4274b8e42c5a13a0bd2161d09d0585011e84e804685734274534400ba13a002a15bd09d12210a6e84e88da852f4274b75428fa13a0daa110d09d044109fe84e8e2c84ef42748194273a13a3e0a138d09d17a909b684e923c84b3427491c4257a13a491a12ad09d2481094e84e91d2849f427468d424da13a4752124d09d12a1091e84e894c848b42744db4243a13a25c2120d09d12e908fe84e87ca847b427459f423ba13a278a119d09d141908c684e8b50845342744e44227a13a2aca10fd09d1521087684e8aa8843742745534219a13a2922108d09d1581081684e8aec8403427451e41ffa13a29ba0fcd09d144d07de84e8b4483eb427456641f1a13a299a0f6d09d134d077e84e89a283af427452641c1a13a2b420dcd09d164d06ce84e8b38835f427454241ada13a2aaa0d5d09d14f906a684e8b42834f427454c41a5a13a2aea0ced09d15a9063684e8b28831742745194187a13a29620c1d09d15e905f684e8afc82f742745974179a13a2cca0b8d09d15c105be84e8b5482d342745984163a13a2ada0b0d09d1699057e84e8afe82ab42745804153a13a2d5a0a8d09d15bd052e84e8aee8293427459e4147a13a2cea0a2d09d1421050684e8a62827f4274543413da13a287a09dd09d14ed04e684e8a78826f42745414135a13a2cda098d09d14a504be84e8af8825b) (q (ReplayFast.packedGroup 6 0xb8e427800a85af13ac005429d8c22002a14cc29900150a56306800a84f30f740054263adfa002a12dc4c100150946569800a8497232c005423f8926002a11cc48b001500f601e800a8467565c00542258dc2002a110d78900150856b7f800a841f5e0400542078c3a002a0fbd755001507a6514800a83bb5b3c00541d5aba2002a0e9d6d3001507464bc800a839b459400541bd9512002a0ddd437001506be8ff800a834745fc0054189897e002a0c2d243001506064bb800a82ff488c00541778972002a0b9c907001505ae912800a82d323ac0054163a342002a0b0c6610015057e336800a82af1afc11f41538cca002a0a8c7bf0015053e3e4800a828f1b6400541458dae002a099c6cd00150486358800a82371abc00541178d56002a087c67500150406339800a81ff0a5400540f78992002a073c4b30015035e261800a81ab1b9400540cb857e0802042c739010902e60a7805c80d71a6c03540b18e3e0402057c585016101b61bc806c80bf0e5402f4053886e014a051c37919e9020e386827880db0e4c5c7405f90ae21644338925221a1a0ca07404d874e2fa201cc6bb007101060bf8772801f118c62d8464801703dc026808302a2017c0fb806d028e0de40d780d502a6002c0b1811b22761c6c84f8160801701341bb808302a20de40d78e53001e0e3402f81f700da051c06a815300e244d411f80410236002c8fb815f25c64b8483c909f0b5a039c6b6404d80825ad4007805f02a608fc00083a3001e0e34041815100be07dc02084fd02c6028c8c6873327da248c42c8867070a59ec8bd81af0d061444bda92f729ce077411281d0801f03dc057800f00be07dc0368041019616bc7f880170236002c8168195032e013422e8bb6815f003c041815100be07dc03681470082054c11f83912f1640c407b85ad015e057a007c08302a2017c0fb806d028e01041bc81af01ae054c11f83912062334400780f702c616b405c40d781ee0356b5a80408197020c0a8804107225ad40a9408381ee0104b07816300be07dc0368147010616bc2d681530173057c39996a90235020e020805f01065ad411f40838082583c0b1825b0106054a02fc0f70196054402080b90a861f040a9858700da051c27e85972c1e0e740b195c90e660e4c492902d199a40a442c95f303ca05ac0d78f331dbe0a7c97b8fd100bd032e02080f70b2e02e43e081530722150c3a0806d028e15f40f28163264a2374399849d124e2494491889f10b244ccb1c815f0d5210fc23683f12b52148c08684d125ee155c0d7815d2c0d016e1d1805a8173010403180f681070e4c1ce903080db03dcb5d80418172010406581528083035c0a380d502a202e4041815d0082058c0b4839106ce0a840d783850686394c1a38e03055a01b408d886505c607da06bc08302da03da06ac0f702d6020a05cc08302ba05a40af80d502a602e44c38146817302e40bb808281ab01040b181e90173057c041815d0082058c0b4815101ee02e40a3843f2822234489a892901aa054c3a483a72b221aecb2786a7037a173c5a940d58e621aa41c8911c817305b4041c04102c6020c0a980b903ee3df41d380f68173020c0a980b901aa051a05cc04102c6020c0a9874901ee564407b80d70106054c02081632c9e0e9c07f81c7017103fe04181530d7601040b18bb9074e1e140e6811f0b05035e04181530082058cb2783a7036202e62e78b530106054c05c815f02d21aec02081631772153c1d387490f0a160c15a83330426002c67240afad82046a041c0f70082058c3cb80d70b7e020c11f80af074633444fe40d78082058c06b83a301ed035e0fb80af210603da057c08302d21cc4020816302be1aa407b911d021e249c4928923113e22e4433811702a2035c1d180ff08e6027c09081f703ca0734057810d20fe051a090c1690e62057c04186a9223a249445c80d7215e046a08bc041260e058a041c0410722020a087c21302d201040b190fd045a2d4a07fc04102c605a43458d6f035e0aa408d84d30a0e04341dc40d78082058c0b483f107ea41c45a940af8b2202ba065c0b901ed010606580f70082464c0a94041819603dc1ce804102d2035c3cb8739047e0e4c3ce9031124a16cc42c8aad04264834af981ae808305a406b8147019603dc39c81e502d601041ce963b228a057c0d7829d0e121aa43e1843f066e0e4c4938925113e2164bda8309042604340e6809f08e60fc41fa963716a5035e06580f7073a060495a40cb85ee035c0a88153072a028c07b81690e72032c0fb9413028e0d9c0ae80ff1246581c0d78beb023503feb6c963902bd032e06b815302d20bdc0a880a301fe046c39c83950f3a24a43ed8925117221644939181046605142988057228e42bc84285c902c2043c1f880cb082e4a7c5a98b77236e49cc10a830681ff035c0a981690e7205441ca879d124a22e407b811b01fe2e9c02b8b53035e083c0b040ff8236002c2988b770606057a06bc0f713ba035a06dc877119e154406cc5c30781035e0fb816901ae14c408d40d781aa07dc07b80b902be05440b48147087e1ce408d800b0be202ec93c88cf16a60fc402b929f02c10356b6880f6815f05b40e940ab8e62086a041c163260e054203dc19d07222fda02dc2a9024204943a7852b015e092c1a281d50a5a149c05491de80ab) (ReplayFast.packedGroup 6 0x2bc09e41cf801e0e2a068c15703f9022e1c296490f0a1aec502858308b2022a009c7852d66160c0da85d2801f4e0cafc8431089216043c3816d28264c5418186ff0e0e2ae40078091213e004a02ec1cf00ba0ab204dc71f223a129c491815d16120342020c7430e46082c04d8625008107ae21f83f280771c9401d41e78172021a0eec29904d106de0da81b70509075e5ef81f68063119ca0e820d271d00a60188028822b0d1c15491170229062e17c8776830f0574253413d82ae0002098c13b07ea04da089cdc9141e13b480f410580fe14c410240f98882002207ac4a10d460edc33c867b0c96442423640e393ba0022070c0ff0505032e0e685a90011031663d83a919450286189800881330474043867f0111022e083823480d304dc326812c80bb12dc25e850a804f165c2a540218d4242941e183bf018a23f200ec1612599006eac386188027168c0cd400b9ade0a3434585ff014900260048377003a004c082800b027a0a8401086a1003608640708360804307a4009401b801604f4082808b0039002e1c2800980261e1c0058743001204f41a382a9123e0284970832f21d6044c04c827b0d31002600e8105057a006c1c88008803700741a98013004e006a004c05d057a00741a980130016041414d8021280e336c0719103160a002410c83af21f1008600e8353057a0a6c000800b05660ad40348021003a004c082815727e20864045cba701c501a6009878708de074202ec0f90025007607a818a8027002c08281d70026081c0f3801d03160ac4071837f06de0e0c1b9401d8026081c0f381d7001604141c88071226a22c400e8385041e0a3c97a813101c603ec38d84d52d8213ec10083db03b90076082839106a6004c0eb800b027a0a6c15086eb035e0c52009c0cb002600840eb800b020a00748a782bf13fa061c0c586fb0c0a1cbc8a1892500ba192c1678347027a1224071405d803a27f438782bf0316004c005914f030e1af422280cb00ba0414bd293210426176c48a808b026219bc105806881170fc401081052286249c47186a100160bdc3be8249048e01ac012971705160a3424e841704ba124410b8593106e079c0ab81eb0faa076c621401d8196017408286a1001608048a68927113e238c07a818b003a061cac2936b20e204c432583f10d3626942398289013e022a00ec1050e5e038c0eb810501964534491800b09aa5aa4371801d03cd03d6979800a8197002c082838d0722590c0c5405d83ae10fc100810500ba0e4415f818a80bb008402e8157020a075c21f82010d161a84009800b22a2248c433914f13fa0afc387818b1ade04f41a3838524ea0c0202ec1d7087e30fc100401383ae041410c80130f1a080402e868b0d02448c4918867019630fc01081d7043204143c682010b6e055c68b89fc8197002c082820702360454522813d03160e446b7405d802608640eb800b020a13d494986a5035e061a009c21901c60a3c00581050026062c5d3801d827a0d1c05783851c05002e0fc800b00ba04c4301801d01c61c6c07a821909a604141c987330efa099449288b91216081c0f38531221614141f882ff007a061c87e80ca81eb038c00e800b0f1207e407a872505560994491913304ea079c1ae81d7037a5b041004275803a081a07ac0e300ba04c400581f9027a03d426884d5256a075a07ac1050e661df4862892304c9007607181f900ba04c408287330726447c491877d003a04f4862829f124a180c0058fd109a6075c9e48218803b04140fc87330726447c49388e500ba04c434d800b01c609d413e8187003a192c07a427d8d36193407ad19703f60dea00ec00b25b21e2439f872501ea0aac38b86b7182658b41ea822b003909d6005810503f21ccc1c9805d02621a6c144806b11fa061c32592d704ea09f2132d5c90209017600595e300b9002e01081f90756002c132828905f60c5c0989655020a1a840c593f70d161ccc1c9911f12561f74144892510b22134152813d066e4bdcbda8213276e0a040c386bd0146099c100871f03f627d499d82ca862f0c5c17d810503f21ccc1c9800b223e062c1328289124a21341528385027a0cdc38e958705990c5eb32826485f75094132c1f90016062c132829b01c604143998393223e248c152909f0262180c035871b030e584435b897b03ad099601081050e660e4c88f892b0fba249435082a5214a0efca7388fd066a04f43258725259a0b3c098821900ae038a005c1f9004204140c5831719ce21cc1c9800b077e0cdc09e83ab01fe0e147d0400b820a07e40c582a500420c5c1c983ab05120bec0c3914303ee002c85f833704ca0e1409e42fb820a1ccc152839327da2164103815302d61cfc1098035241a0cd41de813d0e4a1dd40b1830d2a4230a417d431786ee075218ac18701c61cbc7e893ec808704e419b821c801f1afc007400b8086002a02ac05500150c4e305800a818f031c00540d381a6002a08ac11500150c36389800a82230444005405380a6002a03ac07500150b3e35f82ce861717ac00542c78d7e0b1a184c8b500150c162d8800a8097012c00542d985b2002a153c6bf054d0c0635f857e85fb458c00542fb976a002a17cc6cf00150bd6676800a85e31e6400542efaaf6002a176c6df00150baeb7d800a85d31a5400542e78a4a002a172c4f90015)))) (q (q (ReplayFast.packedGroup 6 0x5b04017867d0d3635bc09a909f027100be0058025072216fc00780292452248c899800502ae249c472802d2d82219c492884d11c6227c35083b7051209a41db828d04760ddc1c2803f02720a8405880a5261100b61c8814b003e19ec03781ff070a427c097871b2276069c970907903f62fd2012c00f000a5e3c0b8800b038213542bc802904225aa403e83990e5e07d4078821e803f13542bc85c0800b002c01c831f2da2001410881c113ba067403e96b503e9004e24f81ea800b020c00596d10e7a038c3c296b50d762814ac880c12d6610f42238005009a427c1c29649003e0204135858301da063c0ec9491217e380c0d080a70aee0fc40098b35031a08f40d691f700ae233a009c6a30942173444c846c800b00e450284472d6a0b7400596d10e7a5acc06083a90d76020c0718257000a07640f081e3036a06c40db949107ee0a2433790f904d60ddc0ca819100261284016838f004a11ec1968335078a21e443a88e322660edcb60869b026900b6064941d08ae044a009c21303562c940c6823d0542026411681ad071e0212002c00b00725b4439e96b32d6a0b74ac88a050752020c07182570f0a022c0028013005a06ac0d68337071e3c540cf82e0805b0b742508025071e07bc7988f2f08ae2c0a012c21b00fa0872009c57708b2004c2508f2d1e920e3c15b401384a606ac59a8b25031a06b438f91f70e720e3c89a8c2510fd001618f800b0116281422396b505ba1cf4ac883a90d76020c0718785000a0184331822b0126160c144826f02ce5b248818959162a066c38c875b08b2116c00984a104e606ac11e838f1cde1752009d3db16de36241d9808e800b00e418f800b2da2022c1298a05088e10f4b5a82dd01820ea404180e304ae00b4019961b000a09b40098099071e12840178459203e0ae42988025025500be473809108ae042c064400580725b4404582532d6a0b7439e96b32b2228141d486bb01c6095c3c2872304163f744f593a32466116c22b864b0ed20a1c0e380050e3e00bc0d48bcd031900be25088e70766033a002c1ab000a0502016c08b140a0ea435d873d0f0a00b40b3802f0e4658642e987d9050205940cd402f82ce037401696b50072281418f906f00165b4404582530e7a5acc223843d05ba56441d486bb0106038c12b878519fa004c1bb838f01260a241488261045e0a1c0e380970132128474c942f08b235ac0178068813306ac0d4818d047a1c7c0664097871e0cd43af8769055e2d2c1df95c3033621d404785772266219c06191f723624b12049d43b04cd022e502844701821cf4ac883a90d761e145dc847b0b0604640b3811f2d920cb419980a904de434c133866f21f1020e01c800b2da20c7c39e80e304ae1e140c1814b0af25ad435d8a05040a041421e84470be2233c46a9153109a1f7446c85cb03b202040ff871f0542028c18881a72bde05f2040c725070a59242e9858280df1a0434582a106f20e4430f835e807f1a2c21f8d6f027100de0d597b5035900c60ff8245042209dc1c882a1004100be19b838f04da1284012812b024e04d463386a707ea21e406c901a804b1c74017817b004a23fc482884d0fba028a017c71d0e7202040d984d70cfe1bdc43b88530145004e113821b034e09cc04080968017004c044806f005201fc018808d01060cc4bc78087001617dc01b87390e6a048c04a86b300fe1e140188bb92bde00bc2c1403780fe02240378031011a020c1988087001617dcb68838b087e09c439e878509421a8c35d83a92b2200fc1c781231772022c236889d113622e404c91330a0e19bcac29411021a0254207815d006e02fc2c1896501d618c4530408b87e20fd48388094807f020c198806f00fe0224018808d001617dcb68838b087e09c416e873d0f0a0a841bc8781075200fc43588d126121bccbc3815d0fd215dc38c871d023a082c337847f0336239c04885a2807f0ea435d84a10d46227c47186a708e2025404f80f505120312005c2a106f21284351873124be0d841c88927124624ac852889f11c6219c3ee800b007d020e044807f00620234a09838b087e09c42df86a3045201bc4ee85f70e62448c49389251256238c3ee978f010e02641bc82a1072200844fa8663012900c6018978f010d00c601896b50bed00c615083790d4601bc1c88031066245341608361124624ac44f88e310ce1f746b785ff0cfa1a2c081403187220de427e85bf282607941c5843f016e45340ae892510b200c4b3b812280630e441bc82c1113e1ccc03692f717e65442014cc3f063e0342009c01300fe23841c28031071605b42d3970920720c3c84084e1040657dc15680292e5209bc9bc8908806357cc043801300fe0c7c2fb83910d421e7c49388e3070a427cb32811d0d361a844d286c700d6192c24e80952d9a1ad42f24013abe6021c39283850106048c1c7803101c61cf4198964909421aec1d4808b00263802018c08702460e3c1c286a30bee5834399892711c6427c08e869b04d20a2414983b70d8e23f40358331093a192c04a96570b0a024c01895b28107073c35195f3010e153c21f8083009a17dc1c8914d124e0d1c15495f3010e1e0493a811d2e2e0d642ce9117011901363c283a7129e01349e780f32c360272041c38525ea041c1a382ad03f2253c02686bb010507e61c292f5020e) (q (ReplayFast.packedGroup 6 0xc08d80e704f200840c0824b02be19bc1f582f1131601643a880192a0207cc47082610066059c0cc4021800611140738019283a118200cc003088a004e073800b135d003e0018206801b1dac001876d001a0bb40078460801b000c0ac84370019003e001815908660036103854c801705fc001815101f2000c0e680e301960ea42da400380060022003c2cb0dd20b52002c179034a198c0244003804a00140038bf700060e14b3096570b0a059cb24800d0c2d000e0058005000e00945fb941300320b1c001813f002a1c7cbc78171058a0a8461f800102aa0984a09825500c64d4cb1381790c962f340b740078172001c3508019004a002c013800f0356090412181f10276504c0f2839109a61cc409c911f124e2494495889f2302238c45c87dd187e1614018843f094e004c0ae966103360ddc88183c3077e00848ce8bf30bf2094c152946f046e49cca6b8137045a3502007c027004a00140058385005e0e4401c813d001e153c0148040801f00940078b3480730e44a09803f03721cc488f8925213e581c01c816700ae02bc10e403f872230fc02e86a1040a4544492909f2c0e04bc0b38057015e069a017c6a1033a07d4a0984d3038200bc49191332c0e30fc0ae963f0421009e00380250016009c01f81f1038206740f2859700b60174026821080b7016c127405d887e13548a689232266461cb03403f80160094003802707220a9c01f81e500ba04e426a8061187e07fc21f914d124644cc2c2855702ba42640cd4061800e002c01280270272079400c8543187e13540ff843f229a3edc7878923028644cc6c0946f0aad017601f81e5004a0a9c2a5965700ba5ca410483d280bb150c3a083551afa0f4a026c8e1070a07943a0854300ba152a01fc025054e0e440058007004e0064002815703562cd403c8003070a135409e803f008201340d4806b213e08f2026d2ef06aa4a9a020cb3509aa1a843be818322a210fc49389232266427c2ab8175047900fe59a86a10efa10f484f823d0c061a6c8a8892712461a3489983590aad009ea0984d9224a06ac3a08482800f0094002800b057a009cb07803f28260b0c0ce807b027a2c14003818c807f009cb078025001600fc0e08b35174e15f40dc403f804e583c005871f057a1a8400c802509aa01340f2803f00820e445d382a106f201cc3d78361066a05ec0ae858503360e8c1169726808301040058025004e583c26a804d007e079415e86a1003207b40ef81f5042200bc21f878d124e24942ce8577113e238c45c815d0336598488183770026018424e84a5186e4df4b9f844708f601941c686a725fe0a8a032c73101de02f419e85f880c34f745ed8678807f010400584d5004e583c01f821101e210fc0f29177124644ccba98556807f135438f839105420de4b778045007d013638f819d174e0a843d7818d008a06a2020c00b09aa009cb07871f057a00940028c3f033a01ec14b8ba705425bbc0c6872f024a019c0d4402780821a8400c802500165e3c0d69413043a13540f2871f057a093c10f8253174e0de410d96ef0b2e009c397849d044e01940d3914d087e02dc493892b00e6227c3ee833f08e227341e14041857a1a8400c802500165834399839329ce249c492892b06ee0de4471884d0fba0b44bc7800f052e070461f966109aa061c018401980320014026941304aa0104bc7968f0512002c16381a5027e0054162814900c630fc133871f09aa05e433181fb00931ce4bc6816e80330014026941304aa0104bc7968f0016012410f81c103e25834399829f09aa1c7c49292c910b2006415197b50252084c928404980820134a09968f051a0094005825300d20504b06892500c213f403683bb077a0122030c1410276015c0968c3f0cc60182036d68f008201a40a0960d12561f7449388e30e66002c026941302721354129978f049e00140f28289004e1274beb86a1214a5bbc1e086c30e320cd432582ce80d30104b4782532f1e093c02681e52826002c38f8ba706f201a4036821d043613542cb80270a861614b77872f044e1adc61d8bcf05b501a60058379174e1c7c020968f04a65e3c127804d03ca504c1468025077a012410e821b09aa1614b77872f044e12b40d3914d016e24940ae884d2d41012635082c900910136020978f2d1e0a34012800500162fdc0ce81ad03560a5c3508253066e01b40248ba705910106bc7968f05120094002800b0746587c020815717ee067403d81a90356333c39791430542003c4928fd116690106a0982890746587c6d4978f009a01041c881c104220a8c21f89f50afa07d2020c04d076a0014a0981e52d1e002c16380151ace2dbc0208de8809b0014a0983a32d1e002c02682c7002a36945b78e05008302a4020404da8260a241d1961f1b525e3cb47800b009a01845d381c1042230541514061827207fc60a8136809b0a241d1961f007e504c0028da905a65e3cb47800b0afa06e40fa813b040a135404d403f8afa096201cc23d282604d2017d12303e900b61ce83a3043d0096012802d000a16fc0ab800b001e0524017802902a900be2bc84a12d8201f437688d111aa454c0bc852f11c6460c46c803b0e8217343b7864b2eea19e433e869b076a35bc118909f027d00b601280050b7e055c0058391001e00a49148927124623948998867005a) (ReplayFast.packedGroup 6 0x1114858806a801b000c013800f000a01c445e8073001a00f40b581af07e2084c03a879d124a248c42c8015215e048c90681d30111003600282590022003404a4011800600040028039004e09643ce8923001e01cc00d801501660044006c003001e01cc00080050072009c3ce8923002a006c2bc8531001a008a00ac003011a1b8c0e9813a802301fc073830c801f000c01c800501720e2c0dc81c1174e074c09c400d893a0c32000c00302d200e401b8001037a003a000c003000214bc3a08185001213f401d8027007216b400681250022507400a8c5102021dba008c0030e820014008864b02a60064680958b052a08fa00cc005036609fc01640118eee0d2c012400d801200ec008803900910006004800d0032000400190630a8e00a2006c019001a00ec0088039000a009c09d81b920620e8c10d82df0119006600180010236003401d80110072001401385ad037200d404680210bde006481540358006001409d821b00aa0cdc0fa8379006a084c02340018006003401d80110072009c01b800f0e82000417180498092012e0028027002e022403f8123023a45343548337053e326c38e892526762134056837903cd012600180050272052c021821d229a1ccc14f892510b20c1c1098121008f000c07f81d6802f001400f843f03fe0b7c0d340018006583c01f8005000201c40209189011201fc03786a9074608ca000c13906f2000400b96f8808300142bc801f0eba01bc0ff403f800a08440e080fd010d00ee0018005071a00c41c88121062607d43a7825b009500c600183130015003601c84fd001a003a00cc1c30396072477580511c31004600880790049004600480110072003c00c8031069e0092018c0030eee0c2c084815b00620aec0e4923a8063000c0b4844503150046004800300621c9401c81e303c200ec007874105ce00443b8403b80060884018c0090006078c0f08238803b00141c882108037001400181d30006192c0a3815f02a6006c0a780270172007409b82a300de0e44016c01f01290076001814f004e192c09981470ece040405c8769021e05148bb8927230218cc109801d03e207dc004847f03ae00b419b804e803b000c3259177124e46043198213121a054c0808767028e04cc00e8009000607dc018975103ae07140ff877902610076001864b029e009c8bb8927230218cc10981f700621da4080810f0ece051c0a2813306f2002423f81d7015207141ab8c390472065c0ad401b8006006c1c6804a803702e409a81b302720704397871d06f20a849f690a51116006a00ad41d1572311a006c00302d227f2002c003001a007402980670c0a001400a805b00ba1d04125818102be083c10581fb217e010438f80b900ae01b43c085d527c60a24090830d05fa00c4268907300c6332c2998846803b000c0028015001a016c08b8215003a0134020829f00ba1c7c103824b0302009c0ea81fb07b61a3c05c833706ee012400582cd087e18a426a884d01b500160018015000a058401e818101fe0bd421482e8800b000c0068015049642fc0fd818100b20174269812101fe083c020871f0612115c17e803122320744034806d0ef6001200ac047002a00e600181e8804b000c090803f01ae06ea007c061006d003602e8003001e1d0c103802700125aec98a83032d86016437f84d10e2a01342988025007a014c26680df0c96084c0c9800d20ed0096181931508921604449400f8006009400a815f030200ec007805907da082c01c80d3147e151c0ee403980060d2c172830c804b002400781bf00b1003e012800f004d00960248039000615e429884fd0e321c7c38d804100ca0d1c3a180d30042013401280bb00a500e600180490af214c42df84fd00ee003485993890e8600ec010804d087e02ec27b805301f600f401292b10072005203bc077070a000c03b8531009200540c0824b02be0f6c314804d04c2098a03bc0090a6216fc27e910f00ee000c0368cb7201206f40304077801216fc001811480eb1ccc05540738a9e09c426a808c808f000c0e9400b849e011c02b40058016001201dc00b007501560058054802b002c00a406d80160b12023c00b008d01ae00589ae80d3002c619406780160932032c00b0461018e00583aa80c3002c2d9405d801617da02dc00b03490166005817880af002c0b84053801605ba026c00b02a9012600581488083002c09f4037806e000c0b482d8807f048414c811101ee035201cd2e905520bcc18e832e806f00240018037007207840ac80ff247500e600182d70072000c01b8053053100de001802706c6078416b8777006e00e60908224806f000c03b80d705da118a013c0090006074c01340338b5a0baa018c12101c1009e005833100060c4c0188bf7033a01ec0d5818d0e622fac42b8923006606bc013403380162fdc0018037042605ac013403180060c4c1988031035e0ffc194800b17ee067403d81ab0352060c59a82a10e3e181439796ed2e9500c60018313066200c40ce81ad03561ccc19b871f08fa03fcac3403180162fda017c00b03ee088c14e830503aa012c063866f0b6611fc1b64029823606240bb823900e9009e8a181a8804b0584128929905dd002e0018151001605cc00440218006046c00780090042113c2d3856f0a9a494c0a680b52edd0086004800f0033))) (q (ReplayFast.packedGroup 3 0x13f40028027000e04e4006821d0086052c51d873300be4bdc35481db157e4c7412f93f6800f000c0028013001613f4013804b002e092c044812303f60de43998ce7066e017c97b88492676001a009c003004e003c0e080050026003c0e08009001600140138031008a0ffc151801d281a021a009c1f103da077c0058071226a00fc0d182a3010e1cbc00f871f0dde039401540118066002a007c0092d76002a006c2c306f204e2005c0030072001401380b9001e00340058391035e021c0fa8259054615e4b5480e9215e1a94949821107e210f4009400d8006003c01c8005004e02e403888bd001a021c01f81f501ce) (q (ReplayFast.packedGroup 2 0x1400983910026009c005800d000201040444001801a003c0058009000e004c0018027000a000400d804100de01fc0d783a300321cbc1868163093a1e82006c003000a003c00580070026002409c800d02960a84354836107460574017400b800e00241ff800a800f002400380030021001e009800f0016) (ReplayFast.packedGroup 0 0x3040e000c050800303a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37752 : (runProg 6 (evenMask 217) (s37752,get4 s37752 0) p37752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h62 h64 h78 h86 h87 h96 h102 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s37752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,Z7755,(R u1 Z4 1)⟩,⟨Z888,Z4690,Z888,Z888⟩,⟨Z1797,Z6253,Z1797,Z1797⟩,⟨Z2506,Z7003,Z2506,Z2506⟩⟩,⟨⟨(R u68 Z172 68),Z3632,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5407,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2012,Z6462,Z2012,Z2012⟩,⟨(R u53 Z2728 53),(R Z7172 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3829,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R Z5752 u62 62),Z1358,Z1358⟩,⟨Z2209,(R Z6672 u64 64),Z2209,Z2209⟩,⟨(R u121 Z2934 121),Z7418,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z641,Z4344,Z641,Z641⟩,⟨(R u86 Z1535 86),(R (R Z6026 u64 64) u70 70),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6826 u47 47) u70 70),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,Z7783,(R u65 Z25 65)⟩,⟨(R u87 Z944 87),(R Z4951 u15 15),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1834 4),Z6309,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,(R Z7034 u47 47),Z2601,Z2601⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3686,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1242 57),(R Z5472 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6526,Z2038,Z2038⟩,⟨(R u53 Z2808 53),Z7232,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z532,Z3881,Z532,Z532⟩,⟨Z1381,(R Z5785 u106 106),Z1381,Z1381⟩,⟨Z2235,(R Z6719 u70 70),Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7442,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4408,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨Z1595,Z6080,Z1595,Z1595⟩,⟨Z2439,(R Z6851 u70 70),Z2439,Z2439⟩,⟨(R Z3237 u47 47),Z7643,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,(R Z7820 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5017 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),(R Z6346 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2660,Z7086,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3726,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5540 u62 62),Z1299,Z1299⟩,⟨(R u102 Z2067 102),(R Z6565 u64 64),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R Z7280 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),(R Z4092 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),Z5842,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2268 u60 60),(R Z6751 u70 70),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7467 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z746,(R Z4572 u106 106),Z746,Z746⟩,⟨(R (R u32 Z1629 32) u64 64),Z6138,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2465,(R Z6879 u70 70),Z2465,Z2465⟩,⟨(R u124 Z3296 124),(R Z7687 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3585,(R Z7846 u47 47),(R u4 Z155 4)⟩,⟨(R u86 Z1113 86),Z5322,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z6410,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2693,(R Z7136 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z3775,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5586 u62 62),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z6622,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u118 118),(R Z7382 u64 64),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4280,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1470,(R Z5966 u70 70),Z1470,Z1470⟩,⟨Z2328,(R Z6788 u70 70),Z2328,Z2328⟩,⟨(R u124 Z3092 124),Z7510,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z785 78),Z4636,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1735 u38 38),Z6193,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2489,Z6935,Z2489,Z2489⟩,⟨Z3352,(R Z7724 u47 47),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7760 u47 47),(R u1 Z12 1)⟩,⟨(R u86 Z901 86),(R Z4702 u62 62),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7016,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3639,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z5420,Z1182,Z1182⟩,⟨Z2018,Z6486,Z2018,Z2018⟩,⟨(R u53 Z2734 53),Z7191,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3835,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1364,(R Z5761 u106 106),Z1364,Z1364⟩,⟨Z2216,Z6684,Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z7426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4356,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1545 78),Z6038,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6833 u70 70),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7615 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R Z7788 u47 47),(R u65 Z29 65)⟩,⟨(R u87 Z954 87),(R Z4965 u15 15),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1848 68),Z6316,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2611 u118 118),Z7042,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u87 Z315 87),Z3692,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u121 Z1265 121),(R Z5486 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2050,Z6534,Z2050,Z2050⟩,⟨(R u53 Z2820 53),Z7242,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z541,Z3885,Z541,Z541⟩,⟨Z1388,(R Z5800 u62 62),Z1388,Z1388⟩,⟨Z2239,(R (R Z6728 u47 47) u70 70),Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z7452 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z734,(R Z4416 u62 62),Z734,Z734⟩,⟨(R u87 Z1599 87),(R Z6090 u47 47),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2443,(R Z6859 u70 70),Z2443,Z2443⟩,⟨Z3246,Z7658,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3563,(R Z7829 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5027 u15 15) u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6358,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2665,Z7112,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3732,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1307,Z5554,Z1307,Z1307⟩,⟨(R u102 Z2072 102),Z6570,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2884 u64 64),(R Z7287 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4104 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1429 124),(R Z5855 u62 62),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2285 124),(R Z6765 u70 70),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3038 121),Z7474,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z750,(R (R Z4583 u62 62) u106 106),Z750,Z750⟩,⟨(R u1 Z1663 1),Z6154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6892,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u124 Z3307 124),Z7697,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7851 u64 64),(R u68 Z160 68)⟩,⟨(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),Z5366,(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118)⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u124 Z2700 124),Z7140,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3787,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,(R (R Z5715 u62 62) u106 106),Z1329,Z1329⟩,⟨Z2147,Z6634,Z2147,Z2147⟩,⟨(R u57 Z2918 57),Z7390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4292,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1474,(R Z5982 u70 70),Z1474,Z1474⟩,⟨Z2336,(R Z6795 u70 70),Z2336,Z2336⟩,⟨(R u124 Z3096 124),Z7520,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4644 u62 62),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1739 102),Z6206,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2493,(R Z6945 u64 64),Z2493,Z2493⟩,⟨Z3359,(R Z7730 u47 47),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R (R Z7767 u47 47) u64 64),(R u1 Z16 1)⟩,⟨Z914,(R Z4715 u62 62),Z914,Z914⟩,⟨Z1817,Z6286,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7024 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3645,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5429 u62 62),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2024,(R Z6492 u64 64),Z2024,Z2024⟩,⟨(R u117 Z2743 117),Z7197,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3841,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1372,(R (R Z5772 u62 62) u106 106),Z1372,Z1372⟩,⟨Z2221,(R Z6700 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7432,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4380,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1557 32),Z6050,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2431,(R (R Z6838 u64 64) u70 70),Z2431,Z2431⟩,⟨Z3207,(R Z7622 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R (R Z7795 u47 47) u64 64),(R u65 Z33 65)⟩,⟨Z970,(R Z4975 u15 15),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6326,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R Z7067 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z322,Z3713,Z322,Z322⟩,⟨(R u121 Z1274 121),Z5498,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2058 102),Z6544,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7253,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z546,(R Z3966 u62 62),Z546,Z546⟩,⟨Z1392,(R Z5812 u62 62),Z1392,Z1392⟩,⟨Z2243,(R Z6737 u70 70),Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z7457,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨(R u32 Z1611 32),Z6106,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2447,(R (R Z6868 u64 64) u70 70),Z2447,Z2447⟩,⟨Z3258,(R Z7672 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3569,(R Z7834 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5042 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6374,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z7119,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z366 68),Z3738,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,(R Z5564 u62 62),Z1312,Z1312⟩,⟨Z2083,(R Z6600 u64 64),Z2083,Z2083⟩,⟨Z2893,Z7295,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4115 u15 15) u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z5862 u62 62),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2316 u47 47),(R Z6773 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3084 124),Z7479,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z754,Z4592,Z754,Z754⟩,⟨(R u65 Z1694 65),(R Z6168 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z6904,Z2481,Z2481⟩,⟨Z3319,(R Z7704 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1162 87),(R Z5375 u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2001 u47 47),Z6432,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z2707 124),(R Z7151 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3795,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5732,Z1337,Z1337⟩,⟨Z2154,(R Z6652 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2926 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4305 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u85 85),(R Z5994 u70 70),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2345,(R Z6808 u70 70),Z2345,Z2345⟩,⟨(R u124 Z3100 124),Z7567,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z825 1),Z4669,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨Z2497,(R Z6968 u47 47),Z2497,Z2497⟩,⟨Z3376,(R Z7738 u47 47),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R Z7773 u47 47),(R u65 Z21 65)⟩,⟨(R Z940 u23 23),(R Z4731 u62 62),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1827 4),Z6298,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,(R Z7030 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3680,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u86 Z1221 86),(R Z5462 u62 62),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2028,Z6502,Z2028,Z2028⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u118 118),Z7221,(R (R u117 (R Z2752 u85 85) 117) u118 118),(R (R u117 (R Z2752 u85 85) 117) u118 118)⟩⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,⟨Z1376,(R Z5778 u106 106),Z1376,Z1376⟩,⟨Z2228,(R Z6710 u64 64),Z2228,Z2228⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4396,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1591,Z6062,Z1591,Z1591⟩,⟨Z2435,(R Z6844 u70 70),Z2435,Z2435⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7631 u47 47) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,Z7806,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z5007 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6338 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2648,Z7076,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5505,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,Z6553,Z2062,Z2062⟩,⟨(R u117 Z2846 117),Z7261,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4068 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R Z5830 u62 62),Z1396,Z1396⟩,⟨Z2255,(R (R Z6745 u47 47) u70 70),Z2255,Z2255⟩,⟨(R u57 Z3015 57),Z7461,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z742,(R Z4548 u62 62),Z742,Z742⟩,⟨(R u32 Z1618 32),Z6122,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2451,(R (R Z6873 u64 64) u70 70),Z2451,Z2451⟩,⟨Z3263,(R Z7681 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3575,(R (R Z7841 u47 47) u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),(R (R Z5049 u15 15) u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1952 102),(R Z6398 u64 64),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2689,Z7128,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z379 68),Z3758,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z5577,Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z6610,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,(R Z7352 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z592 68),Z4254,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1455,Z5914,Z1455,Z1455⟩,⟨Z2322,(R Z6781 u70 70),Z2322,Z2322⟩,⟨(R u124 Z3088 124),(R (R Z7487 u47 47) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z758,(R Z4616 u62 62),Z758,Z758⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨Z2485,Z6917,Z2485,Z2485⟩,⟨Z3331,(R Z7720 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3617,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1172 87),(R Z5395 u62 62),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2008,(R Z6448 u64 64),Z2008,Z2008⟩,⟨(R u53 Z2721 53),(R Z7162 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3806,Z436,Z436⟩,⟨Z1346,(R Z5741 u62 62),Z1346,Z1346⟩,⟨Z2160,(R Z6662 u47 47),Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z7412,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z637,Z4310,Z637,Z637⟩,⟨(R u32 Z1501 32),(R Z6010 u70 70),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2349,(R Z6821 u70 70),Z2349,Z2349⟩,⟨(R u124 Z3104 124),Z7584,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z859 u85 85),Z4676,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1788,Z6238,Z1788,Z1788⟩,⟨Z2501,Z6986,Z2501,Z2501⟩,⟨Z3384,(R Z7747 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7756 u47 47),(R u1 Z8 1)⟩,⟨(R u86 Z895 86),Z4691,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1802,Z6254,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7005,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3633,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R Z5410 u62 62),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2013,Z6466,Z2013,Z2013⟩,⟨(R u53 Z2729 53),(R Z7187 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z464,Z3830,Z464,Z464⟩,⟨Z1361,(R Z5754 u106 106),Z1361,Z1361⟩,⟨(R Z2210 u47 47),Z6674,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2935 121),Z7421,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z651,Z4346,Z651,Z651⟩,⟨(R u78 Z1536 78),(R (R Z6028 u64 64) u70 70),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2384 78),(R (R Z6828 u64 64) u70 70),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7599,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R Z7784 u47 47),(R u65 Z26 65)⟩,⟨(R u87 Z948 87),(R Z4952 u15 15),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1836 4),Z6310,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,(R (R Z7035 u47 47) u64 64),Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3689,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1244 57),Z5476,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2039,(R Z6530 u64 64),Z2039,Z2039⟩,⟨(R u53 Z2809 53),Z7234,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z535,Z3882,Z535,Z535⟩,⟨Z1384,(R (R Z5788 u62 62) u106 106),Z1384,Z1384⟩,⟨Z2236,(R Z6720 u70 70),Z2236,Z2236⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7443 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 (R Z704 u70 70) 78),(R Z4413 u62 62),(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R u87 Z1596 87),Z6082,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2440,(R Z6852 u70 70),Z2440,Z2440⟩,⟨Z3243,Z7648,Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7824 u47 47),Z88⟩,⟨(R u4 Z989 4),(R (R (R Z5019 u15 15) u62 62) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z6348 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2661,(R Z7094 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3727,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5544 u106 106),Z1300,Z1300⟩,⟨(R u102 Z2068 102),(R Z6566 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2880 u64 64),Z7281,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4094 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1422,(R Z5845 u62 62),Z1422,Z1422⟩,⟨(R u124 Z2274 124),(R Z6758 u70 70),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7468,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z747,(R Z4576 u106 106),Z747,Z747⟩,⟨(R (R u32 Z1630 32) u64 64),Z6142,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2467,(R (R Z6880 u64 64) u70 70),Z2467,Z2467⟩,⟨Z3298,Z7688,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3587,(R (R Z7847 u47 47) u64 64),(R u4 Z156 4)⟩,⟨(R u86 (R (R Z1123 u70 70) u85 85) 86),(R Z5325 u62 62),(R u86 (R (R Z1123 u70 70) u85 85) 86),(R u86 (R (R Z1123 u70 70) u85 85) 86)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z6412,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u124 Z2694 124),Z7137,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5710 u106 106),Z1325,Z1325⟩,⟨(R Z2131 u106 106),(R Z6626 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2908 u118 118),(R Z7385 u47 47),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4284,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1471,(R Z5970 u70 70),Z1471,Z1471⟩,⟨Z2330,(R Z6789 u70 70),Z2330,Z2330⟩,⟨(R u124 Z3093 124),(R Z7511 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4641 u62 62),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1736,Z6194,Z1736,Z1736⟩,⟨Z2490,Z6940,Z2490,Z2490⟩,⟨Z3353,(R Z7726 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,(R Z7762 u64 64),(R u1 Z13 1)⟩,⟨(R u86 Z903 86),(R Z4704 u62 62),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1814,Z6274,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7019 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3641,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),Z5422,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2020,(R Z6489 u64 64),Z2020,Z2020⟩,⟨(R u53 Z2735 53),Z7193,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3837,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1368,(R (R Z5766 u62 62) u106 106),Z1368,Z1368⟩,⟨Z2217,(R Z6686 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2939 121),Z7427,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4361 u62 62),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6042,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2428,(R Z6834 u70 70),Z2428,Z2428⟩,⟨Z3200,(R Z7617 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R Z7790 u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z956 87),(R Z4968 u15 15),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1851 68),Z6318,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩⟩,⟨⟨Z316,Z3696,Z316,Z316⟩,⟨(R u121 Z1268 121),(R Z5492 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u38 38),Z6537,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2833 117),Z7244,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z543,Z3886,Z543,Z543⟩,⟨Z1389,(R Z5805 u62 62),Z1389,Z1389⟩,⟨Z2240,(R (R Z6730 u64 64) u70 70),Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7453,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,Z4420,Z735,Z735⟩,⟨(R Z1602 u96 96),Z6094,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2444,(R (R Z6860 u47 47) u70 70),Z2444,Z2444⟩,⟨Z3247,(R Z7659 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3564,(R Z7830 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5032 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6361,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2666,Z7114,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3733,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1309,Z5555,Z1309,Z1309⟩,⟨Z2073,Z6578,Z2073,Z2073⟩,⟨(R Z2885 u64 64),(R Z7289 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4108 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1430 124),Z5856,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2287 124),(R Z6766 u70 70),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3039 121),(R Z7476 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z751,(R (R Z4584 u62 62) u106 106),Z751,Z751⟩,⟨Z1680,(R Z6158 u47 47),Z1680,Z1680⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6898 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3314 u96 96),Z7699,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,(R (R Z7852 u47 47) u64 64),(R u68 Z161 68)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),Z5368,(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118)⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨(R u124 Z2701 124),Z7141,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3789,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,Z5721,Z1330,Z1330⟩,⟨Z2148,(R Z6642 u47 47),Z2148,Z2148⟩,⟨(R u57 Z2920 57),(R Z7391 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4293,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1476,(R Z5986 u70 70),Z1476,Z1476⟩,⟨Z2339,(R Z6797 u70 70),Z2339,Z2339⟩,⟨(R u124 Z3097 124),Z7522,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z809 u96 96),Z4653,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u102 Z1744 102),Z6210,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2494,(R Z6958 u64 64),Z2494,Z2494⟩,⟨Z3372,(R (R Z7731 u47 47) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R Z7768 u64 64),(R u1 Z17 1)⟩,⟨Z917,(R Z4716 u62 62),Z917,Z917⟩,⟨Z1818,(R Z6290 u64 64),Z1818,Z1818⟩,⟨Z2560,Z7025,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3647,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z5457,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2025,Z6493,Z2025,Z2025⟩,⟨(R u117 Z2744 117),Z7200,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3854,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1373,(R Z5773 u106 106),Z1373,Z1373⟩,⟨Z2222,(R Z6702 u47 47),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z7433 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4384 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1560 32),Z6054,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2432,(R Z6840 u70 70),Z2432,Z2432⟩,⟨(R Z3208 u118 118),(R Z7624 u47 47),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7797,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4977 u15 15) u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6328,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z7070,Z2635,Z2635⟩⟩,⟨⟨(R u87 Z323 87),Z3715,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1276 121),(R Z5501 u62 62),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u102 Z2059 102),Z6545,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2843 117),(R Z7254 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4060 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,(R Z5816 u62 62),Z1393,Z1393⟩,⟨Z2246,(R Z6739 u70 70),Z2246,Z2246⟩,⟨(R u57 Z3012 57),(R Z7458 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z739,(R Z4545 u62 62),Z739,Z739⟩,⟨(R u32 Z1612 32),Z6110,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2448,(R Z6870 u70 70),Z2448,Z2448⟩,⟨Z3259,Z7676,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,(R Z7837 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5045 u15 15) u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6378,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2673,Z7120,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z367 68),Z3739,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,Z5567,Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2894,Z7301,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4116 u15 15) u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z5864 u62 62),Z1447,Z1447⟩,⟨(R Z2318 u47 47),(R (R Z6778 u64 64) u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3085 124),(R Z7480 u47 47),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z755,Z4608,Z755,Z755⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6911,Z2482,Z2482⟩,⟨Z3321,(R Z7711 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3614,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1163 87),(R (R Z5380 u62 62) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2003 u47 47),(R Z6438 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 Z2709 124),(R Z7155 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3797,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5734,Z1338,Z1338⟩,⟨Z2156,Z6654,Z2156,Z2156⟩,⟨(R u57 Z2927 57),(R Z7397 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4306 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u85 85),(R Z5998 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2346,(R Z6812 u70 70),Z2346,Z2346⟩,⟨(R u124 Z3101 124),Z7576,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4672,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z6230 u64 64),Z1770,Z1770⟩,⟨Z2498,(R Z6970 u64 64),Z2498,Z2498⟩,⟨Z3378,(R Z7740 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7778,(R u65 Z22 65)⟩,⟨Z941,(R Z4732 u62 62),Z941,Z941⟩,⟨(R u4 Z1828 4),Z6300,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2583,(R Z7031 u47 47),Z2583,Z2583⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3682,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u86 Z1224 86),(R Z5466 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2029,Z6506,Z2029,Z2029⟩,⟨(R u53 Z2754 53),Z7223,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,⟨Z1377,(R (R Z5781 u62 62) u106 106),Z1377,Z1377⟩,⟨Z2230,(R Z6712 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2954 57),Z7439,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4400,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨Z2436,(R (R Z6847 u64 64) u70 70),Z2436,Z2436⟩,⟨(R Z3233 u64 64),Z7637,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,(R Z7814 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z5008 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6340 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z7080,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3721,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1282,(R Z5508 u62 62),Z1282,Z1282⟩,⟨Z2064,(R Z6557 u47 47),Z2064,Z2064⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7263,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4080 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1399 32),(R Z5833 u62 62),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2264,(R (R Z6747 u64 64) u70 70),Z2264,Z2264⟩,⟨(R Z3024 u60 60),Z7462,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z743,(R Z4564 u106 106),Z743,Z743⟩,⟨(R u32 Z1620 32),Z6126,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2452,(R (R Z6875 u47 47) u70 70),Z2452,Z2452⟩,⟨(R u124 Z3291 124),(R Z7682 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3581,(R Z7842 u64 64),(R u4 Z152 4)⟩,⟨Z1018,(R (R Z5052 u15 15) u62 62),Z1018,Z1018⟩,⟨(R u102 Z1955 102),(R Z6400 u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2690 u60 60),Z7129,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z384 u70 70),Z3759,(R Z384 u70 70),(R Z384 u70 70)⟩,⟨Z1317,(R Z5579 u62 62),Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z6612,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7358,Z2904,Z2904⟩⟩,⟨⟨Z595,Z4256,Z595,Z595⟩,⟨Z1461,(R Z5954 u70 70),Z1461,Z1461⟩,⟨Z2323,(R Z6782 u70 70),Z2323,Z2323⟩,⟨(R u124 Z3089 124),(R Z7488 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4624,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,⟨Z2486,(R Z6931 u64 64),Z2486,Z2486⟩,⟨Z3337,Z7721,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3619,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1173 87),Z5399,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2009,Z6450,Z2009,Z2009⟩,⟨(R u53 Z2724 53),(R Z7169 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨Z1347,Z5742,Z1347,Z1347⟩,⟨Z2161,Z6666,Z2161,Z2161⟩,⟨(R u121 Z2931 121),Z7414,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z638,Z4312,Z638,Z638⟩,⟨(R u86 Z1531 86),(R (R Z6018 u47 47) u70 70),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u102 Z2376 102),(R Z6822 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3105,(R Z7585 u47 47),Z3105,Z3105⟩⟩,⟨⟨Z864,(R Z4685 u62 62),Z864,Z864⟩,⟨Z1789,Z6242,Z1789,Z1789⟩,⟨Z2502,(R Z6991 u64 64),Z2502,Z2502⟩,⟨Z3385,Z7750,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7758 u64 64),(R u1 Z9 1)⟩,⟨(R u86 Z897 86),Z4692,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1805,Z6262,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3635,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),(R Z5413 u62 62),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2014,Z6470,Z2014,Z2014⟩,⟨(R u53 Z2731 53),Z7189,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3832,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1362,(R Z5757 u106 106),Z1362,Z1362⟩,⟨(R Z2212 u47 47),(R Z6678 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7422 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4350,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6030,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6831 u70 70),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7601,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z7785,(R u65 Z27 65)⟩,⟨(R u87 Z950 87),(R Z4962 u15 15),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1837 4),Z6313,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2607 u118 118),(R Z7036 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3690,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1248 57),Z5477,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2040,(R Z6532 u64 64),Z2040,Z2040⟩,⟨(R u53 Z2817 53),(R Z7235 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z538,Z3883,Z538,Z538⟩,⟨Z1386,Z5789,Z1386,Z1386⟩,⟨Z2237,(R Z6721 u70 70),Z2237,Z2237⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7449,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z732,(R Z4414 u62 62),Z732,Z732⟩,⟨(R u87 Z1597 87),Z6084,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2441,(R (R Z6855 u64 64) u70 70),Z2441,Z2441⟩,⟨Z3244,(R Z7651 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3548,(R Z7826 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5020 u15 15) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6350,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2662,Z7107,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z346 4),Z3729,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5546 u106 106),Z1302,Z1302⟩,⟨(R u102 Z2070 102),(R Z6567 u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2881 u64 64),(R Z7282 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4096 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1423,(R Z5848 u62 62),Z1423,Z1423⟩,⟨(R u124 Z2276 124),(R (R Z6761 u47 47) u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3036 121),Z7472,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z748,(R (R Z4581 u62 62) u106 106),Z748,Z748⟩,⟨(R (R u32 Z1632 32) u64 64),Z6146,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2469,(R (R (R Z6882 u47 47) u64 64) u70 70),Z2469,Z2469⟩,⟨(R u124 Z3301 124),Z7695,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,(R Z7848 u64 64),(R u4 Z157 4)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),Z5335,(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6414,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u124 Z2697 124),Z7138,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z404 1),Z3780,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,(R Z5712 u106 106),Z1326,Z1326⟩,⟨Z2141,(R Z6628 u64 64),Z2141,Z2141⟩,⟨(R Z2909 u118 118),(R Z7387 u64 64),(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4290,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1472,(R Z5974 u70 70),Z1472,Z1472⟩,⟨Z2332,(R (R Z6790 u47 47) u70 70),Z2332,Z2332⟩,⟨(R u124 Z3094 124),Z7513,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4642 u62 62),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1737 u38 38),Z6198,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2491,Z6941,Z2491,Z2491⟩,⟨Z3355,(R Z7727 u47 47),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,(R Z7763 u47 47),(R u1 Z14 1)⟩,⟨Z905,(R Z4713 u62 62),Z905,Z905⟩,⟨Z1815,Z6276,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),Z5426,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2021,(R Z6490 u64 64),Z2021,Z2021⟩,⟨(R u53 Z2736 53),Z7194,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,⟨Z1369,(R Z5768 u106 106),Z1369,Z1369⟩,⟨Z2219,(R Z6688 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z7428,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4362 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,Z6044,Z1553,Z1553⟩,⟨Z2429,(R Z6835 u70 70),Z2429,Z2429⟩,⟨(R Z3205 u118 118),(R Z7620 u47 47),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7791 u47 47),(R u65 Z31 65)⟩,⟨(R u87 Z961 87),(R Z4972 u15 15),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1853 68),Z6320,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2621,(R Z7052 u64 64),Z2621,Z2621⟩⟩,⟨⟨(R u87 Z317 87),Z3707,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2053 u38 38),Z6538,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2834 117),(R Z7245 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z544,Z3910,Z544,Z544⟩,⟨Z1390,Z5806,Z1390,Z1390⟩,⟨Z2241,(R Z6733 u70 70),Z2241,Z2241⟩,⟨Z2999,Z7455,Z2999,Z2999⟩⟩,⟨⟨Z736,Z4524,Z736,Z736⟩,⟨(R u32 Z1607 32),(R Z6098 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2445,(R (R Z6862 u64 64) u70 70),Z2445,Z2445⟩,⟨Z3256,(R Z7666 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3566,(R (R Z7831 u47 47) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5034 u15 15) u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6362,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2667,(R Z7115 u47 47),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3735,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,(R Z5557 u62 62),Z1310,Z1310⟩,⟨Z2076,(R Z6589 u47 47),Z2076,Z2076⟩,⟨Z2890,(R (R Z7291 u47 47) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4113 u15 15) u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),(R Z5858 u62 62),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2290 u106 106),(R Z6767 u70 70),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),Z7477,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z752,(R Z4586 u106 106),Z752,Z752⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6900 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3317,Z7701,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),Z5369,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z1998 u47 47),Z6428,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 Z2703 124),(R Z7142 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3793,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5723 u62 62),Z1331,Z1331⟩,⟨Z2149,Z6646,Z2149,Z2149⟩,⟨(R u57 Z2921 57),Z7393,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4294,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1479,(R Z5989 u70 70),Z1479,Z1479⟩,⟨Z2342,(R Z6800 u70 70),Z2342,Z2342⟩,⟨(R u124 Z3098 124),(R Z7530 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z811,(R Z4666 u62 62),Z811,Z811⟩,⟨(R u102 Z1750 102),Z6216,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2495,Z6964,Z2495,Z2495⟩,⟨Z3373,Z7736,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7771,(R u1 Z18 1)⟩,⟨Z926,(R Z4729 u62 62),Z926,Z926⟩,⟨(R u4 Z1822 4),(R Z6292 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,(R Z7026 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R (R Z225 u70 70) u85 85),Z3649,(R (R Z225 u70 70) u85 85),(R (R Z225 u70 70) u85 85)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5459,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2026,Z6494,Z2026,Z2026⟩,⟨(R u117 Z2747 117),(R Z7201 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,Z3855,Z517,Z517⟩,⟨Z1374,(R Z5774 u106 106),Z1374,Z1374⟩,⟨Z2224,(R (R Z6706 u47 47) u64 64),Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7435,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4388,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1566,Z6058,Z1566,Z1566⟩,⟨Z2433,(R Z6842 u70 70),Z2433,Z2433⟩,⟨(R Z3209 u118 118),(R Z7626 u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7801,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4978 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6330,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z7071,Z2639,Z2639⟩⟩,⟨⟨(R u87 Z327 87),Z3716,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u121 Z1277 121),Z5502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u102 Z2060 102),Z6549,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2844 117),(R Z7256 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4064 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z5821 u62 62),Z1394,Z1394⟩,⟨Z2247,(R Z6740 u70 70),Z2247,Z2247⟩,⟨(R u57 Z3013 57),Z7459,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z740,(R Z4546 u62 62),Z740,Z740⟩,⟨(R u32 Z1614 32),Z6114,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2449,(R (R Z6871 u47 47) u70 70),Z2449,Z2449⟩,⟨Z3260,(R Z7677 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3572,(R Z7839 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5046 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z7122,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z377 68),Z3741,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1314,(R Z5570 u62 62),Z1314,Z1314⟩,⟨(R u57 Z2089 57),Z6606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,(R Z7306 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),(R Z4118 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R Z5868 u62 62),Z1450,Z1450⟩,⟨(R Z2319 u47 47),(R Z6779 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3086 124),(R Z7483 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z756,(R Z4613 u62 62),Z756,Z756⟩,⟨(R u65 Z1700 65),Z6176,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2483,(R Z6914 u47 47),Z2483,Z2483⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3615,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1164 87),Z5386,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2004,Z6442,Z2004,Z2004⟩,⟨(R u124 Z2710 124),(R Z7157 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5736 u62 62),Z1339,Z1339⟩,⟨Z2157,Z6656,Z2157,Z2157⟩,⟨(R u57 Z2928 57),Z7405,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4307 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1499 u85 85),(R Z6002 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2347,(R (R Z6815 u47 47) u70 70),Z2347,Z2347⟩,⟨(R u124 Z3102 124),(R Z7577 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4673,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z6232 u64 64),Z1782,Z1782⟩,⟨Z2499,Z6978,Z2499,Z2499⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R Z7781 u64 64),(R u65 Z23 65)⟩,⟨(R Z942 u23 23),(R (R Z4942 u15 15) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1831 4),Z6302,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2584,Z7032,Z2584,Z2584⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3683,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1235,(R Z5469 u106 106),Z1235,Z1235⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,⟨Z2806,Z7227,Z2806,Z2806⟩⟩,⟨⟨Z529,Z3875,Z529,Z529⟩,⟨Z1378,(R Z5782 u106 106),Z1378,Z1378⟩,⟨Z2233,(R Z6716 u70 70),Z2233,Z2233⟩,⟨(R u57 Z2955 57),Z7440,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4402,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u87 Z1593 87),Z6074,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2437,(R Z6848 u70 70),Z2437,Z2437⟩,⟨(R (R Z3234 u47 47) u64 64),Z7641,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R Z7817 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5010 u15 15) u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨Z2658,(R Z7081 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3722,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5537,Z1288,Z1288⟩,⟨Z2065,Z6561,Z2065,Z2065⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7275 u47 47),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4084 u15 15) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5837 u62 62),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u60 60),(R Z6748 u70 70),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7465 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z744,(R Z4567 u106 106),Z744,Z744⟩,⟨(R u32 Z1623 32),Z6129,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2453,(R (R Z6877 u64 64) u70 70),Z2453,Z2453⟩,⟨Z3292,(R Z7684 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3582,(R Z7843 u47 47),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R (R Z5056 u15 15) u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1961 102),Z6406,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2691 u60 60),Z7132,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z387,Z3762,Z387,Z387⟩,⟨Z1319,Z5580,Z1319,Z1319⟩,⟨(R u121 Z2125 121),Z6614,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,(R Z7361 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z599,Z4272,Z599,Z599⟩,⟨Z1464,(R Z5958 u70 70),Z1464,Z1464⟩,⟨Z2325,(R Z6785 u70 70),Z2325,Z2325⟩,⟨(R u124 Z3090 124),Z7495,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4629,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1726,Z6190,Z1726,Z1726⟩,⟨Z2487,Z6933,Z2487,Z2487⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1174 87),(R Z5401 u62 62),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2010,Z6453,Z2010,Z2010⟩,⟨(R u53 Z2725 53),(R Z7170 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z456,Z3826,Z456,Z456⟩,⟨Z1349,(R Z5745 u62 62),Z1349,Z1349⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z7415,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z639,Z4316,Z639,Z639⟩,⟨(R u78 Z1532 78),(R Z6022 u70 70),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2378 78),(R Z6823 u70 70),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7586,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4686 u62 62),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1790,Z6246,Z1790,Z1790⟩,⟨Z2503,Z6997,Z2503,Z2503⟩,⟨Z3386,(R Z7751 u47 47),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3415,Z7759,(R u1 Z11 1)⟩,⟨Z899,(R Z4701 u62 62),Z899,Z899⟩,⟨Z1808,Z6266,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z175,Z3637,Z175,Z175⟩,⟨(R u87 (R Z1181 u85 85) 87),(R Z5417 u62 62),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2016,Z6474,Z2016,Z2016⟩,⟨(R u53 Z2732 53),Z7190,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3833,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R (R Z5759 u62 62) u106 106),Z1363,Z1363⟩,⟨(R Z2215 u47 47),Z6682,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2937 121),Z7423,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4352,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 Z1544 86),Z6034,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u78 Z2390 78),(R Z6832 u70 70),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7603,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z7787,(R u65 Z28 65)⟩,⟨Z952,(R (R Z4964 u15 15) u62 62),Z952,Z952⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2608 u118 118),Z7038,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u87 Z310 87),Z3691,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u57 Z1254 57),(R Z5479 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2047,Z6533,Z2047,Z2047⟩,⟨(R u53 Z2818 53),(R Z7237 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z540,Z3884,Z540,Z540⟩,⟨Z1387,(R Z5794 u62 62),Z1387,Z1387⟩,⟨Z2238,(R Z6725 u70 70),Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R Z7450 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,(R Z4415 u62 62),Z733,Z733⟩,⟨Z1598,Z6086,Z1598,Z1598⟩,⟨Z2442,(R Z6857 u70 70),Z2442,Z2442⟩,⟨Z3245,Z7654,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3550,(R Z7827 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z5025 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6354,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2663,Z7109,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3730,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5549 u62 62) u106 106),Z1305,Z1305⟩,⟨(R u102 Z2071 102),(R Z6568 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2883 u64 64),(R Z7286 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4103 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1424 124),(R Z5852 u62 62),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2278 124),(R (R Z6763 u64 64) u70 70),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3037 121),(R Z7473 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z749,(R (R Z4582 u62 62) u106 106),Z749,Z749⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨Z2472,(R (R Z6883 u64 64) u70 70),Z2472,Z2472⟩,⟨(R u124 Z3302 124),(R Z7696 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,(R (R Z7850 u47 47) u64 64),(R u4 Z158 4)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R Z5338 u62 62),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6418,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨Z2699,Z7139,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z415 65),Z3784,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5713 u106 106),Z1328,Z1328⟩,⟨Z2145,Z6630,Z2145,Z2145⟩,⟨(R Z2911 u118 118),Z7388,(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨(R u78 Z626 78),Z4291,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1473,(R Z5978 u70 70),Z1473,Z1473⟩,⟨Z2334,(R (R Z6792 u64 64) u70 70),Z2334,Z2334⟩,⟨(R u124 Z3095 124),Z7514,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4643 u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1738 u38 38),Z6202,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2492,(R Z6943 u47 47),Z2492,Z2492⟩,⟨Z3357,(R Z7729 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R Z7765 u64 64),(R u1 Z15 1)⟩,⟨(R u86 Z908 86),(R Z4714 u62 62),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1816,(R Z6282 u47 47),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7023,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3644,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5427,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2023,(R Z6491 u64 64),Z2023,Z2023⟩,⟨(R u117 Z2742 117),Z7196,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z503,Z3840,Z503,Z503⟩,⟨Z1370,(R Z5770 u106 106),Z1370,Z1370⟩,⟨Z2220,(R Z6698 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7431 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4364 u62 62),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1554 32),Z6046,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2430,(R Z6837 u70 70),Z2430,Z2430⟩,⟨(R Z3206 u118 118),Z7621,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7793 u64 64),(R u65 Z32 65)⟩,⟨Z967,(R Z4974 u15 15),Z967,Z967⟩,⟨(R u68 Z1854 68),Z6322,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z7066,Z2623,Z2623⟩⟩,⟨⟨(R u87 Z321 87),Z3710,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u121 Z1271 121),(R Z5497 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u38 38),Z6541,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2835 117),(R Z7247 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z545,Z3914,Z545,Z545⟩,⟨Z1391,(R Z5809 u62 62),Z1391,Z1391⟩,⟨Z2242,(R Z6734 u70 70),Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7456,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R u32 Z1609 32),(R Z6100 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2446,(R (R Z6866 u47 47) u70 70),Z2446,Z2446⟩,⟨Z3257,Z7667,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3568,(R Z7832 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5040 u15 15) u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,(R Z7117 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z365 68),Z3737,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,Z5561,Z1311,Z1311⟩,⟨Z2081,(R Z6597 u64 64),Z2081,Z2081⟩,⟨Z2892,(R Z7292 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4114 u15 15) u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),Z5859,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2295,(R Z6768 u70 70),Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7478 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z753,(R Z4588 u106 106),Z753,Z753⟩,⟨(R u65 Z1692 65),(R Z6166 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6902,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3318,Z7703,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),(R Z5371 u62 62),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2000,Z6430,Z2000,Z2000⟩,⟨(R u124 Z2706 124),Z7143,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3794,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5730 u62 62),Z1336,Z1336⟩,⟨Z2151,(R Z6650 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2922 57),(R Z7394 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4296,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1495 u85 85),(R Z5990 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2344,(R (R Z6805 u64 64) u70 70),Z2344,Z2344⟩,⟨(R u124 Z3099 124),(R Z7551 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4668 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z6222 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2496,Z6965,Z2496,Z2496⟩,⟨Z3375,Z7737,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7772,(R u65 Z20 65)⟩,⟨(R Z938 u23 23),(R Z4730 u62 62),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1825 4),Z6294,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,(R Z7028 u47 47),Z2581,Z2581⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3651,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u87 Z1218 87),Z5460,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2027,Z6498,Z2027,Z2027⟩,⟨(R u117 Z2749 117),Z7220,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3861,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1375,(R (R Z5777 u62 62) u106 106),Z1375,Z1375⟩,⟨Z2225,(R (R Z6708 u47 47) u64 64),Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z7436,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4392,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1590 87),Z6061,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2434,(R Z6843 u70 70),Z2434,Z2434⟩,⟨Z3211,(R Z7627 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R Z7802 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z5005 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6332,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z7073,Z2645,Z2645⟩⟩,⟨⟨Z329,Z3718,Z329,Z329⟩,⟨(R u121 Z1279 121),(R Z5504 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z6552,Z2061,Z2061⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7259,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4066 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1395 32),(R Z5826 u62 62),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2253,(R Z6744 u70 70),Z2253,Z2253⟩,⟨(R u57 Z3014 57),(R Z7460 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z741,(R Z4547 u62 62),Z741,Z741⟩,⟨(R u32 Z1617 32),Z6118,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2450,(R Z6872 u70 70),Z2450,Z2450⟩,⟨Z3261,(R Z7679 u47 47),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3574,(R Z7840 u47 47),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z5047 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1951 102),Z6394,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2679,(R Z7127 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z378 68),Z3756,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,(R Z5575 u62 62),Z1315,Z1315⟩,⟨(R u57 Z2095 57),Z6608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2902,(R Z7342 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z590 68),(R Z4119 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1453,(R Z5871 u62 62),Z1453,Z1453⟩,⟨(R Z2321 u47 47),(R Z6780 u70 70),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3087 124),(R Z7485 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z757,(R Z4614 u62 62),Z757,Z757⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z6916 u64 64),Z2484,Z2484⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3616,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1165 87),(R Z5388 u62 62),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2007,(R Z6446 u64 64),Z2007,Z2007⟩,⟨Z2715,(R Z7160 u47 47),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z431 65),Z3800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5737,Z1341,Z1341⟩,⟨Z2159,Z6658,Z2159,Z2159⟩,⟨(R u57 Z2929 57),(R Z7410 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4308 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,(R Z6006 u70 70),Z1500,Z1500⟩,⟨Z2348,(R (R Z6817 u64 64) u70 70),Z2348,Z2348⟩,⟨(R u124 Z3103 124),Z7582,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4674,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6234,Z1787,Z1787⟩,⟨Z2500,(R Z6981 u64 64),Z2500,Z2500⟩,⟨Z3382,Z7744,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z7782,(R u65 Z24 65)⟩,⟨(R Z943 u23 23),(R (R Z4950 u15 15) u62 62),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u4 Z1833 4),Z6306,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,(R Z7033 u64 64),Z2585,Z2585⟩⟩,⟨⟨Z281,Z3684,Z281,Z281⟩,⟨(R u57 Z1239 57),(R (R Z5471 u62 62) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,(R Z6522 u47 47),Z2036,Z2036⟩,⟨(R u53 Z2807 53),Z7229,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1379,(R (R Z5784 u62 62) u106 106),Z1379,Z1379⟩,⟨Z2234,(R Z6718 u70 70),Z2234,Z2234⟩,⟨(R u57 Z2956 57),(R Z7441 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4404,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R u87 Z1594 87),Z6078,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2438,(R Z6850 u70 70),Z2438,Z2438⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7642 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,Z7818,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5014 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6344,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z7084,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3725,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1294,Z5538,Z1294,Z1294⟩,⟨Z2066,Z6564,Z2066,Z2066⟩,⟨Z2859,(R Z7277 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),(R Z4088 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1406 32),(R Z5841 u62 62),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2267 u60 60),(R Z6749 u70 70),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7466,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z745,(R Z4569 u106 106),Z745,Z745⟩,⟨(R (R u32 Z1628 32) u64 64),Z6130,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2454,(R (R Z6878 u47 47) u70 70),Z2454,Z2454⟩,⟨(R u124 Z3295 124),(R (R Z7686 u47 47) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3583,(R Z7845 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z5317 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6409,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z2692 u60 60),Z7133,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z389 1),Z3763,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R Z5582 u62 62),Z1320,Z1320⟩,⟨(R u121 Z2126 121),(R Z6618 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u118 118),(R Z7367 u47 47),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4275 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1469,(R Z5962 u70 70),Z1469,Z1469⟩,⟨Z2326,(R Z6787 u70 70),Z2326,Z2326⟩,⟨(R u124 Z3091 124),Z7501,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4632,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1734 u38 38),Z6192,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2488,Z6934,Z2488,Z2488⟩,⟨Z3351,Z7723,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3627,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),(R Z5406 u62 62),(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2011,Z6454,Z2011,Z2011⟩,⟨(R u53 Z2726 53),(R (R Z7171 u47 47) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3828,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1355,(R Z5748 u62 62),Z1355,Z1355⟩,⟨Z2198,(R Z6670 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7417,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4328,Z640,Z640⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z6025 u64 64) u70 70),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u102 Z2382 102),(R Z6825 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7595,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4688 u62 62),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1796,Z6250,Z1796,Z1796⟩,⟨Z2504,(R Z7000 u64 64),Z2504,Z2504⟩,⟨Z3388,(R Z7753 u64 64),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37752 ok37752)
