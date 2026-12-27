import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s20929 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 981880385204600878) (lf 286725) (lf 286725)) (node (lf 12416589993) (lf 981886980865081402) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1022435875957178438) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 990910671452045392) (lf 2007251) (lf 2007251))) (node (node (lf 10403045515) (lf 139647037456496) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 981902374027870294) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 6125039686479826386958) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204511707326)) (node (node (lf 1237015) (lf 9297942734051098345516) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1022425976460066828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338141) (lf 8117360108436166410262) (lf 6510338141) (lf 6510338141)) (lf 3260711)) (node (node (lf 10805764239) (lf 9297996781644673400884) (lf 10805764239) (lf 10805764239)) (node (lf 13624713411) (lf 1022420480244023328) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 6789194543922755797030) (lf 909387) (lf 909387)) (lf 3506535))) (node (node (node (lf 1335443) (lf 981884783385329718) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8265069198701746569292) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 5682263784414951669772) (lf 62127843434569) (lf 62127843434569)) (lf 16980549861)) (node (node (lf 81605370723237347941498886) (lf 1144016568389681180) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 9298167939321234718810) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 846754800640425998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8121098337)) (node (node (lf 5972893717) (lf 1008900882047959084) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 1022435872199081998) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961569) (lf 6789194537325686030362) (lf 123709890961569) (lf 123709890961569)) (lf 3178809)) (node (node (lf 15100813457) (lf 1135006070466347060) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 1022438072698765348) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194661) (lf 8117396151526836600880) (lf 7584194661) (lf 7584194661)) (lf 3187075))) (node (node (node (lf 581639) (lf 1135020364855738446) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9371972922318135263308) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8559982881516640485388) (lf 1728659) (lf 1728659)) (lf 16577781975)) (node (node (lf 5436088337) (lf 981902372551442460) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730988573316399126) (lf 123153356292192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057741) (lf 6493974571253223391252) (lf 68725987057741) (lf 68725987057741)) (lf 3260685)) (node (node (lf 10404368996933625331722) (lf 8043618181331607306286) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216705583) (lf 124804502634516) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 6936768493214165762080) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 8043744286519220420662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1022425978875985968) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 990888681219424304) (lf 7584211047) (lf 7584211047)) (lf 102263507337244))) (node (node (node (lf 1384581) (lf 125353251962980) (lf 1384581) (lf 1384581)) (node (lf 3288719405) (lf 981897975981359182) (lf 3288719405) (lf 3288719405)) (node (lf 990910679371776148) (lf 7010591487311040937996) (lf 990910679371776148) (lf 990910679371776148)) (lf 8389566525)) (node (node (lf 10403111059) (lf 126451354222620) (lf 10403111059) (lf 10403111059)) (node (lf 833265998702641304) (lf 1144040757645934694) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690034775) (lf 8560081965106489327636) (lf 53332690034775) (lf 53332690034775)) (lf 3326231)) (node (node (lf 51131384569883) (lf 9298140893534214635566) (lf 51131384569883) (lf 51131384569883)) (node (lf 516153) (lf 1022407285701640218) (lf 516153) (lf 516153)) (node (lf 62129454243913) (lf 8560136014899087638560) (lf 62129454243913) (lf 62129454243913)) (lf 3391835)) (node (node (lf 3288670247) (lf 1135007169977974838) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1022424880169648188) (lf 13893197963) (lf 13893197963)) (node (lf 7584161873) (lf 891816085681651772) (lf 7584161873) (lf 7584161873)) (lf 783720902222528556)))) (node (node (node (node (lf 548875) (lf 1135002771930857477) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1008908579166224442) (lf 3154485291) (lf 3154485291)) (node (lf 43435743043599) (lf 124809065988176) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023635) (lf 127550328914000) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 927836086473162780) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 9371954913417183887446) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8560009904213916385294) (lf 1777753) (lf 1777753)) (lf 1040509)) (node (node (lf 10256777044238889312262) (lf 9371765739143089799212) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124061) (lf 124803965763596) (lf 4094124061) (lf 4094124061)) (node (lf 53332689952801) (lf 846759199626461206) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 12819062927) (lf 9298122882434240004148) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 7010591501604692099110) (lf 1958125) (lf 1958125)) (lf 3457387))) (node (node (node (lf 106501) (lf 1144014369970962486) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 963882477960216652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 6936642381429482881036) (lf 62128917192781) (lf 62128917192781)) (lf 16443547829)) (node (node (lf 13892706443) (lf 1026932871938015260) (lf 13892706443) (lf 13892706443)) (node (lf 6936804533563976614036) (lf 119854821408858) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126020867820241098) (lf 855762000834707470) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 10268893333) (lf 1026915280557473836) (lf 10268893333) (lf 10268893333)) (node (lf 103916332548268) (lf 1022401787740766228) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101296800) (lf 828746999200677914) (lf 15101296800) (lf 15101296800)) (lf 3440955)) (node (node (lf 12013838499) (lf 837769593765707830) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022418281623388198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 846773492338098224) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 1630343) (lf 117656804786262) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 1135019264605814860) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 8121032761)) (node (node (lf 11879456911) (lf 119854284357660) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 1144037459111116896) (lf 135802505339063) (lf 135802505339063)) (node (lf 12839366271999406604316) (lf 720657309608706068) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3244303)) (node (node (lf 14698111115) (lf 9371783754641110941742) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 1022407285433204758) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 792721501656055840) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601)) (node (node (lf 88858040197222780681601030) (lf 981884782378696758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 124806381682736) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 8560280138883256778800) (lf 7449927727) (lf 7449927727)) (lf 123151744991239))) (node (node (node (lf 1646737) (lf 1144039658604183652) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 1008919573745631310) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269854576788) (lf 846753701128798220) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 138546787516444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 138546787582064) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 8560117993903508357140) (lf 69825498701911) (lf 69825498701911)) (lf 3522845)) (node (node (lf 33537319477261) (lf 9298194936729743179822) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094107697) (lf 1022420479841370138) (lf 4094107697) (lf 4094107697)) (node (lf 62129454227529) (lf 882793493264105504) (lf 62129454227529) (lf 62129454227529)) (lf 3539291)) (node (node (lf 3825541157) (lf 8043699252721969889338) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 1044959920737026108) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225344864161882050265136) (lf 1044938474623057980) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1008900883457245228)))) (node (node (node (node (lf 1335429) (lf 927840488345157684) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1035930176930496570) (lf 11745468587) (lf 11745468587)) (node (lf 130855776895174) (lf 1022438076188426328) (lf 130855776895174) (lf 130855776895174)) (lf 1859795)) (node (node (lf 774698310208405636) (lf 927837185984806940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286629) (lf 9298194958719975735382) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 8560036925811680657422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1040497)) (node (node (lf 7896026202252887867526) (lf 8265060173910305767468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 1022401787338113038) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 8560280124589605617686) (lf 53332555800609) (lf 53332555800609)) (lf 3457327)) (node (node (lf 104464343318670) (lf 8486511179185817124916) (lf 104464343318670) (lf 104464343318670)) (node (lf 13758963909) (lf 1022408385884373028) (lf 13758963909) (lf 13758963909)) (node (lf 1958115) (lf 8117423167627042734118) (lf 1958115) (lf 1958115)) (lf 3457393))) (node (node (node (lf 1155205) (lf 112159112495180) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 981896876469731404) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461298454544) (lf 8117234002149041668108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121147447)) (node (node (lf 1140973581) (lf 963883575726948380) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 1144034160576233562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 5903633724897170210836) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 10805780629) (lf 1135001672419770412) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1022413882368851988) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 8560181047596826542106) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 918834387058524214) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 1022425978204897318) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 855780692532379696) (lf 7315497005) (lf 7315497005)) (lf 3539327))) (node (node (node (lf 598041) (lf 1135026961187028997) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 8043744299713359953998) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 8560009903114404757516) (lf 14832836805) (lf 14832836805)) (lf 1040507)) (node (node (lf 1204243) (lf 1035951066443415580) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9371981942711529554020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 6789140490831622602772) (lf 14832853197) (lf 14832853197)) (lf 3195157)) (node (node (lf 18143888236557) (lf 8043708253324154880046) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 1022424877619511318) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266394278) (lf 7231952427191074488352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)) (node (node (lf 127005875364007) (lf 9371954895824997842998) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107537483) (lf 1022424879901212728) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 8560136028093227171896) (lf 17114718439) (lf 17114718439)) (lf 126452897726492))) (node (node (node (lf 7379454317793767374980) (lf 126451891093511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318457409680) (lf 9298194954321929224270) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 990868890010124300) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820)) (node (node (lf 10182728842672787832836) (lf 1144052852273938460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 1022398488668962828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451407) (lf 8117423157731438084116) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 51129237020685) (lf 1135002771931463726) (lf 51129237020685) (lf 51129237020685)) (node (lf 499761) (lf 1022435873004388378) (lf 499761) (lf 499761)) (node (lf 128108541542600) (lf 87967239110688) (lf 128108541542600) (lf 128108541542600)) (lf 3277151)) (node (node (lf 7046897705) (lf 7896134307331279798330) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 1044959920871243838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958547) (lf 8560181070686570725444) (lf 958547) (lf 958547)) (lf 94566926450732)))) (node (node (node (node (lf 1597575) (lf 98964972961844) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1135009369001230394) (lf 11745452195) (lf 11745452195)) (node (lf 130855776862350) (lf 1044959922884509788) (lf 130855776862350) (lf 130855776862350)) (lf 8121131109)) (node (node (lf 918828891648401540) (lf 1144013269854748700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 1135024762164019286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 792711606051405838) (lf 15101272217) (lf 15101272217)) (lf 1024121)) (node (node (lf 3825410071) (lf 963864886311043116) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 1022418280012775438) (lf 4094009373) (lf 4094009373)) (node (lf 6510288977) (lf 720660608143589402) (lf 6510288977) (lf 6510288977)) (lf 3408183)) (node (node (lf 2214830105) (lf 9371981916323250487348) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 1022424878559035428) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859755) (lf 7010591507102250238000) (lf 1859755) (lf 1859755)) (lf 3424627))) (node (node (node (lf 1105927) (lf 1035941173053407310) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1008918474770874444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 6789095450437302304780) (lf 6107586579) (lf 6107586579)) (lf 7986667575)) (node (node (lf 2214731789) (lf 1035941170838618140) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 9371972933313251541088) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 6936669407425293664276) (lf 53332555816989) (lf 53332555816989)) (lf 3260681)) (node (node (lf 14563942553) (lf 9297969756748374245422) (lf 14563942553) (lf 14563942553)) (node (lf 4228309039) (lf 1022425976996937748) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 6789140497428692369440) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 125906229436579) (lf 8265069186607118663734) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 1044959919260631078) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 891809488611885104) (lf 16980484301) (lf 16980484301)) (lf 9060614149))) (node (node (node (lf 1384583) (lf 1135030260460388448) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 963883578008715342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 7231916387398939181068) (lf 14564237461) (lf 14564237461)) (lf 2089211)) (node (node (lf 10134659219) (lf 1144037459110920220) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1135032458745413732) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 6936768486617095995412) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 33537051025429) (lf 8043744282121173909550) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358201) (lf 1022438071759241238) (lf 4228358201) (lf 4228358201)) (node (lf 66527500755045) (lf 8560118000500578123808) (lf 66527500755045) (lf 66527500755045)) (lf 3227993)) (node (node (lf 8486322024707362447494) (lf 9298194941127789690934) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698520779) (lf 1022438074040942648) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 990893079265935416) (lf 17114718383) (lf 17114718383)) (lf 8053293063))) (node (node (node (lf 1812062219) (lf 9060679792) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 1135020364117508174) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 7305586271203111387150) (lf 119311441649815) (lf 119311441649815)) (lf 115457101795695841518534718)) (node (node (lf 10268876947) (lf 8043564137036567134252) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648923) (lf 1022407284762116108) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932668993614) (lf 8560280123490093989908) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3227941)) (node (node (lf 85837127663781805736280076) (lf 8264961099116549947444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466977) (lf 1022407286104293408) (lf 466977) (lf 466977)) (node (lf 128108541313192) (lf 8560280130087163756576) (lf 128108541313192) (lf 128108541313192)) (lf 3457381)) (node (node (lf 15637749927) (lf 9371873833230728282170) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 1022438074846249028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 108857960038470) (lf 679987) (lf 679987)) (lf 837765197128482862))))) (node (node (node (node (node (lf 548869) (lf 95666438012974) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 9298140900131284402234) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 1022438074980466758) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 118753564754000) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 138546787581957) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 9298140915524447191126) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 6493974567954688507918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148555360443678910)) (node (node (lf 10256632912558071889926) (lf 9371729710346070769708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 124803965648908) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 8560081966206000955414) (lf 53332690051105) (lf 53332690051105)) (lf 3309863)) (node (node (lf 12819112087) (lf 8486430114392524308532) (lf 12819112087) (lf 12819112087)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 792724799251415078) (lf 811051) (lf 811051)) (lf 3539303))) (node (node (node (lf 1597587) (lf 100064618741814) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 927853680941187148) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 5903624713299868942348) (lf 62128917192783) (lf 62128917192783)) (lf 2072821)) (node (node (lf 9961593105863934074886) (lf 927853678659469340) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103916265447573) (lf 1035947768579670106) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 846754801579950094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 991345)) (node (node (lf 3825475609) (lf 1008900882584829996) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021045) (lf 124804099981326) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101296856) (lf 792718202181648410) (lf 15101296856) (lf 15101296856)) (lf 3277113)) (node (node (lf 123156108083344) (lf 1144013269855305780) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 124805576376356) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 828759094768107568) (lf 7584194637) (lf 7584194637)) (lf 3219847))) (node (node (node (lf 1171591) (lf 981902375571374166) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1035940071998275660) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 6493974566855176880140) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 5436219409) (lf 117655261069340) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 1135030259722092640) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332555702301) (lf 6789122476433113088020) (lf 53332555702301) (lf 53332555702301)) (lf 3326221)) (node (node (lf 12550627475) (lf 837765195719196718) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309487) (lf 1044959918052671508) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003056068993060733092) (lf 7010555469509138186272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 963870383332311094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 124806381568048) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 96763332132912) (lf 7584211023) (lf 7584211023)) (lf 113254932381701))) (node (node (node (lf 1646725) (lf 125352379449349) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 981897976518230094) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854691476) (lf 828739302619283468) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8389369917)) (node (node (lf 14161207443) (lf 126451891093532) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 1135033558257041510) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332690034767) (lf 7010591491709087449108) (lf 53332690034767) (lf 53332690034767)) (lf 3162395)) (node (node (lf 18143888187405) (lf 1008901981559586862) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228259873) (lf 1022408385213284378) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243881) (lf 8117423164328507850784) (lf 62129454243881) (lf 62129454243881)) (lf 3440987)) (node (node (lf 3825541159) (lf 1144014369366933558) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 124807186874428) (lf 14698504387) (lf 14698504387)) (node (lf 7584161841) (lf 103360401899580) (lf 7584161841) (lf 7584161841)) (lf 837764097616855084)))) (node (node (node (node (lf 286739) (lf 1144009971790233646) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 9298167921729048674362) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 124809334456400) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023603) (lf 1044956066809102428) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 1008900880973791260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 1026938370838528086) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498056) (lf 8560027918612425900046) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8523817073)) (node (node (lf 14429659287) (lf 8043618180232095678508) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 1044959917515800588) (lf 8389107771) (lf 8389107771)) (node (lf 6510338081) (lf 891795195900248086) (lf 6510338081) (lf 6510338081)) (lf 3522861)) (node (node (lf 12819030159) (lf 981883682330198068) (lf 12819030159) (lf 12819030159)) (node (lf 11953832472922519257092) (lf 1022438072430329888) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941731) (lf 8560118003799113007142) (lf 1941731) (lf 1941731)) (lf 3506539))) (node (node (node (lf 172037) (lf 918836587491065914) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 963882478497087564) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843418129) (lf 7010429357724455305228) (lf 62127843418129) (lf 62127843418129)) (lf 2007221)) (node (node (lf 13892968591) (lf 1035940071326973980) (lf 13892968591) (lf 13892968591)) (node (lf 9002857885867424759972) (lf 1135026961187209306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020867820241050) (lf 990869989521752078) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3482023)) (node (node (lf 10805780631) (lf 1026915281094344748) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 1022405086275698708) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101264032) (lf 8117396139432208695322) (lf 15101264032) (lf 15101264032)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 9297996782744185028662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1022420480646676518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 8117414165925346115632) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 204817) (lf 117656804851798) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1144026463994773580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 720652911562194956) (lf 14698569875) (lf 14698569875)) (lf 8120901689)) (node (node (lf 10805715085) (lf 119854821228572) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 9372081019704308629600) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441746460) (lf 8117288049742616723476) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3260687)) (node (node (lf 14698373275) (lf 918829989012013102) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 1022413882503069718) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 8560081971703559094304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 9298140897932261146678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 1044959919931719728) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 1044931877553291312) (lf 8523735119) (lf 8523735119)) (lf 125353251864604))) (node (node (node (lf 1384601) (lf 126452763590758) (lf 1384601) (lf 1384601)) (node (lf 797232803100295312) (lf 1008919574282502222) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 8117414146134136815628) (lf 1761367) (lf 1761367)) (lf 1139548161054703836)) (node (node (lf 1220629) (lf 139646433361948) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 139646433427568) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 846758099175309332) (lf 69825498701903) (lf 69825498701903)) (lf 3178785)) (node (node (lf 51129505521677) (lf 95665565597742) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094107681) (lf 1022424877887946778) (lf 4094107681) (lf 4094107681)) (node (lf 66527500738633) (lf 8560172043696106668064) (lf 66527500738633) (lf 66527500738633)) (lf 3195229)) (node (node (lf 7046766629) (lf 8265060181606887161914) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022424880303865918) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 891817186132803646) (lf 974965) (lf 974965)) (lf 1026915281966759980)))) (node (node (node (node (lf 1138823) (lf 1008905281503756340) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 102262635364410) (lf 11611234467) (lf 11611234467)) (node (lf 113813011087502) (lf 124809066037336) (lf 113813011087502) (lf 113813011087502)) (lf 1859763)) (node (node (lf 918813498284261508) (lf 95665028186140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 117655798153302) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987383320) (lf 6789194530728616263694) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1040481)) (node (node (lf 1253401) (lf 918828889500385324) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1022405085873045518) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 6493974574551758274586) (lf 6510321745) (lf 6510321745)) (lf 3522863)) (node (node (lf 104464343285902) (lf 1008905280094470196) (lf 104464343285902) (lf 104464343285902)) (node (lf 15369609413) (lf 1022413883442593828) (lf 15369609413) (lf 15369609413)) (node (lf 1958091) (lf 891803991993270310) (lf 1958091) (lf 1958091)) (lf 3482023))) (node (node (node (lf 1220741) (lf 963883579015348302) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 981896877006602316) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461164236816) (lf 666609716973174796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523800663)) (node (node (lf 2214731791) (lf 981897974504865820) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 8486529217773582450784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 6789077440436839301140) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 12416393365) (lf 1144008871808729132) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 1022418280415428628) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 990876586591518746) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 918834387595395126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 124805710479398) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 882802289357127728) (lf 16980484325) (lf 16980484325)) (lf 113258757996549))) (node (node (node (lf 79791760605869320014184452) (lf 123154362925152) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 8265105228598277226574) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482329) (lf 6789194529629104635916) (lf 16443482329) (lf 16443482329)) (lf 1007707)) (node (node (lf 1543675923) (lf 123152819290140) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 125352379547748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 8560027921910960783380) (lf 16980353243) (lf 16980353243)) (lf 3227925)) (node (node (lf 33537319477275) (lf 8265069182209072152622) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325175) (lf 1022425977131155478) (lf 17114325175) (lf 17114325175)) (node (lf 9076870067985174806694) (lf 828750297735561248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135)) (node (node (lf 6715398561535624495238) (lf 1026920778652483638) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 1022425979412856888) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 8117423177522647384120) (lf 16040911055) (lf 16040911055)) (lf 8926396444))) (node (node (node (lf 1138699) (lf 1144040758115811430) (lf 1138699) (lf 1138699)) (node (lf 97318457376912) (lf 113257751642190) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 1044912086343876620) (lf 52232641372183) (lf 52232641372183)) (lf 9335178535360133824700)) (node (node (lf 10182836929063844724740) (lf 6715398563727063498796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 1022399588180606988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 8560145015501272629268) (lf 69825364418639) (lf 69825364418639)) (lf 3326241)) (node (node (lf 51131384569877) (lf 1144009971320422446) (lf 51131384569877) (lf 51131384569877)) (node (lf 499745) (lf 1022438072027676698) (lf 499745) (lf 499745)) (node (lf 128108541542568) (lf 1044923081460154400) (lf 128108541542568) (lf 128108541542568)) (lf 3318163)) (node (node (lf 11342766245) (lf 8265069188806141919290) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1022425980218163268) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 1044942872669454404) (lf 958515) (lf 958515)) (lf 1135001673023848492)))) (node (node (node (node (lf 1204363) (lf 1144013270325116980) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1144016568390189114) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 127558583386206) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131061)) (node (node (lf 1171471) (lf 100063074762780) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144031961552978006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 8560081961807954444302) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8389533793)) (node (node (lf 5972893719) (lf 9371909854331165917228) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 1022424877082640398) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 8117288053041151606810) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 6509830173) (lf 98964100481076) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 1022425978070679588) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7231952435987167510576) (lf 1663147) (lf 1663147)) (lf 3539315))) (node (node (node (lf 122887) (lf 113258624057422) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 9298167931624653324364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 6936669403027247153164) (lf 1761491) (lf 1761491)) (lf 17114783975)) (node (node (lf 3288473613) (lf 113257214492700) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1035951067114553440) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605901) (lf 8117261028144852451348) (lf 68725718605901) (lf 68725718605901)) (lf 3293449)) (node (node (lf 14564139161) (lf 9371756733043346669614) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 124804502519828) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 6789149504627947126816) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 125906229502117) (lf 927841586313281590) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 1022418282294476848) (lf 5973352521) (lf 5973352521)) (node (lf 16980484269) (lf 8117459201921619902512) (lf 16980484269) (lf 16980484269)) (lf 95666437472284))) (node (node (node (lf 1646727) (lf 1144037459580928096) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 9298122896727891165262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449493) (lf 792710505600253964) (lf 16443449493) (lf 16443449493)) (lf 2056411)) (node (node (lf 10403094675) (lf 1035953265466703900) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 1144039658134372452) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218701) (lf 7010555462912068419604) (lf 139103322218701) (lf 139103322218701)) (lf 3211543)) (node (node (lf 51129237069845) (lf 9298122879135705120814) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228358193) (lf 124804636852246) (lf 4228358193) (lf 4228358193)) (node (lf 57731273498697) (lf 846764696245076000) (lf 57731273498697) (lf 57731273498697)) (lf 3277145)) (node (node (lf 8486322024707295297670) (lf 100063612108854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 124806918553656) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 8560280143281303289912) (lf 16040714415) (lf 16040714415)) (lf 9060679708))) (node (node (node (lf 9597722763) (lf 138547391594608) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1144027563506466894) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 675618015739559950) (lf 135804250415255) (lf 135804250415255)) (lf 140204511772910)) (node (node (lf 12147925139) (lf 8264925065921484406828) (lf 12147925139) (lf 12147925139)) (node (lf 103916399583387) (lf 1022418279878557708) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 6789122477532624715798) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 10805797015) (lf 9297978767246163886132) (lf 10805797015) (lf 10805797015)) (node (lf 401441) (lf 1022408385615937568) (lf 401441) (lf 401441)) (node (lf 128108407095464) (lf 6789194542823244169252) (lf 128108407095464) (lf 128108407095464)) (lf 3408231)) (node (node (lf 11879653541) (lf 963872582355566650) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472097464460) (lf 124807723860036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111830139851395718072385586) (lf 1044943972181082182) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918829990421299246))))) (node (node (node (node (node (lf 155659) (lf 95666572230702) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 9371927876426256826426) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 124807858077766) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 120952588042320) (lf 2056439) (lf 2056439))) (node (node (lf 7453250302387237781643) (lf 138547391594616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 1008923971792142422) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270018969750) (lf 7305631307199385174030) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8523849849)) (node (node (lf 10256777027746147745798) (lf 9371756731943835041836) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124085) (lf 1022435872064864268) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018385) (lf 828744800177422358) (lf 53332690018385) (lf 53332690018385)) (lf 3375405)) (node (node (lf 12819112079) (lf 927840487338524724) (lf 12819112079) (lf 12819112079)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 8117360117232259432486) (lf 614443) (lf 614443)) (lf 3359083))) (node (node (node (lf 1597603) (lf 100064484589622) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9298086866831360507980) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 6493920523659648335884) (lf 62127843434513) (lf 62127843434513)) (lf 16980549813)) (node (node (lf 11745239183) (lf 981896874993221660) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 1035947769116541018) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584816600607743361050) (lf 8560136005003482988558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 991329)) (node (node (lf 5972959257) (lf 9298167914032467279916) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021037) (lf 1044959917650018318) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709823844512) (lf 8117360110635189665818) (lf 123709823844512) (lf 123709823844512)) (lf 3359035)) (node (node (lf 2617548835) (lf 9372080995515052818484) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1044959919126413348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 8560118009296671146032) (lf 7584194605) (lf 7584194605)) (lf 3375485))) (node (node (node (lf 1237127) (lf 1008923973335646294) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1035940072535146572) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 6789122472035066576908) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 9731956877) (lf 117655797940252) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 1144037459111051360) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057693) (lf 6936696429023057936404) (lf 68725987057693) (lf 68725987057693)) (lf 3162383)) (node (node (lf 14698111123) (lf 837765196256067630) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 1022401787874983958) (lf 12819325111) (lf 12819325111)) (node (lf 9003074083391570215076) (lf 792721500716531744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490127)) (node (node (lf 1368103) (lf 9298122883533751631926) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022435874480783408) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1044931877553176624) (lf 7584210991) (lf 7584210991)) (lf 113258757996572))) (node (node (node (lf 1253521) (lf 125353252028516) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 9298140911126400680014) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070428668052) (lf 8117396131735627300876) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 114852565098911132447113276)) (node (node (lf 12013756563) (lf 1144040757645852700) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857240) (lf 1144040757646000230) (lf 101717040857240) (lf 101717040857240)) (node (lf 69825498701915) (lf 828743700665794580) (lf 69825498701915) (lf 69825498701915)) (lf 3375389)) (node (node (lf 33537319477269) (lf 1008901982096457774) (lf 33537319477269) (lf 33537319477269)) (node (lf 516145) (lf 1022413882771505178) (lf 516145) (lf 516145)) (node (lf 66527500754985) (lf 855771896439357472) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 7046766631) (lf 9372080996614564446262) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1022438074309378108) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 1044938474622943292) (lf 62129454063665) (lf 62129454063665)) (lf 927836090298646572)))) (node (node (node (node (lf 1138821) (lf 1144009971924451374) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 9371972912422530613306) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 15234482256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056419)) (node (node (lf 81000833945388945089052676) (lf 94565516541980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 1035945569556414550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 7305658328797149446158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8523817057)) (node (node (lf 14429642899) (lf 837764096207568940) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1022398488803180558) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800657) (lf 990874387568263190) (lf 53332555800657) (lf 53332555800657)) (lf 3408175)) (node (node (lf 87971266216078) (lf 981883682867068980) (lf 87971266216078) (lf 87971266216078)) (node (lf 13758931139) (lf 124805307940896) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 846767994779959334) (lf 1941707) (lf 1941707)) (lf 3539307))) (node (node (node (lf 303109) (lf 927843786880041018) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 9371909871923351961676) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 7231790286609372577804) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023543)) (node (node (lf 7600842263877932630150) (lf 112158239719452) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 1144034160576168026) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820175514) (lf 972855591146553358) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3514795)) (node (node (lf 12416393367) (lf 9371981911925203976236) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198956) (lf 1022407285298987028) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709823844512) (lf 8117414153830718210074) (lf 123709823844512) (lf 123709823844512)) (lf 3506491)) (node (node (lf 55528357437477) (lf 9371783759039157452854) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 1022421580158320678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 846773493277622320) (lf 8389501005) (lf 8389501005)) (lf 3383707))) (node (node (node (lf 335889) (lf 119855693889626) (lf 335889) (lf 335889)) (node (lf 91277957943849737030778894) (lf 1135019264605880396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 8117288045344570212364) (lf 14564352197) (lf 14564352197)) (lf 66527500640313)) (node (node (lf 11879456909) (lf 1135026961187029020) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1035953266674679908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 720657310548230164) (lf 15101305051) (lf 15101305051)) (lf 3326223)) (node (node (lf 981886983751221386) (lf 918829989548884014) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 1022418280549646358) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 6936804522011184791584) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260753)) (node (node (lf 100617059360931) (lf 1008906379606097974) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 1022420481854636088) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 846777890384609336) (lf 8523735087) (lf 8523735087)) (lf 125353386082332))) (node (node (node (lf 1646745) (lf 126452897808486) (lf 1646745) (lf 1646745)) (node (lf 97318457409704) (lf 9371954909019137376334) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775721031) (lf 8560136003903971360780) (lf 52232775721031) (lf 52232775721031)) (lf 1139548161054703804)) (node (node (lf 29139004497941) (lf 138546787581980) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 1144052852273938544) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 8117414150532183326740) (lf 52232909938767) (lf 52232909938767)) (lf 3211553)) (node (node (lf 51131384602653) (lf 1135002771931398190) (lf 51131384602653) (lf 51131384602653)) (node (lf 499769) (lf 1022425977399590938) (lf 499769) (lf 499769)) (node (lf 66527500738601) (lf 891800692518862880) (lf 66527500738601) (lf 66527500738601)) (lf 3342685)) (node (node (lf 3825606697) (lf 918836586081779770) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1022438074443595838) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007733) (lf 104459913527358) (lf 1007733) (lf 1007733)) (lf 94566926385196)))) (node (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 1135009369001164858) (lf 12550774955) (lf 12550774955)) (node (lf 1071970524325265550) (lf 1044959922616074328) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 95665565057052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 1135024762163953750) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 792711605111881742) (lf 15101272279) (lf 15101272279)) (lf 8389599345)) (node (node (lf 1677910037) (lf 918828890037256236) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1022407284896333838) (lf 4094074909) (lf 4094074909)) (node (lf 53332555735073) (lf 6789122479731647971354) (lf 53332555735073) (lf 53332555735073)) (lf 3424565)) (node (node (lf 104463940632718) (lf 1008905280631341108) (lf 104463940632718) (lf 104463940632718)) (node (lf 8412634141899923931268) (lf 1022418281489170468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 990883183661285414) (lf 1958059) (lf 1958059)) (lf 3359091))) (node (node (node (lf 1351813) (lf 981897977524863054) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 9298140910026889052236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 8559955859918876213260) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 3288473615) (lf 1008919572671741980) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 1026943867859796064) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 5903651739295679725588) (lf 53332555817037) (lf 53332555817037)) (lf 3211529)) (node (node (lf 14563877013) (lf 1135001672419835948) (lf 14563877013) (lf 14563877013)) (node (lf 4228341807) (lf 1022420479438716948) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 1044919782925271066) (lf 1892579) (lf 1892579)) (lf 3342661)) (node (node (lf 99517413499043) (lf 9371864823832450269238) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 1022435873809694758) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 8117450194722365145136) (lf 15906676941) (lf 15906676941)) (lf 125353386082309))) (node (node (node (lf 1187975) (lf 123154228772960) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 8412679181188222074958) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836757) (lf 6936768482219049484300) (lf 14832836757) (lf 14832836757)) (lf 1007675)) (node (node (lf 1812111379) (lf 123153356161052) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1135032458745348196) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 8560036929110215540756) (lf 139103053766861) (lf 139103053766861)) (lf 3277077)) (node (node (lf 51129505521691) (lf 927837188266770478) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325167) (lf 124804636737558) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8117396142730743578656) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 8486285992611741450374) (lf 9371972910223507357750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 124806918438968) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 855785090578890808) (lf 16040911023) (lf 16040911023)) (lf 9060614172))) (node (node (node (lf 1006739467) (lf 1144040758250029158) (lf 1006739467) (lf 1006739467)) (node (lf 97318323159184) (lf 1135020364117442638) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151174) (lf 8560280119092047478796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 10182836931262867980292) (lf 7527055302971760164908) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124557991190806554) (lf 1022401787203895308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913153249393756520526) (lf 990873288056635412) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178789)) (node (node (lf 51131384569869) (lf 7600878312461798129716) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825606689) (lf 124804905287706) (lf 3825606689) (lf 3825606689)) (node (lf 1049465172316979368) (lf 8117540257918819696672) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342687)) (node (node (lf 11879653543) (lf 927843785336537146) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097464516) (lf 124807723745348) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 8560280149878373056580) (lf 974931) (lf 974931)) (lf 1144008872278605868)))) (node (node (node (node (lf 1335435) (lf 927841587856785462) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 9372080998813587701818) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 5903597691702104670220) (lf 53331750412365) (lf 53331750412365)) (lf 8389566565)) (node (node (lf 9961448974183116652550) (lf 1144014369366392860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996995749) (lf 1008926170815397978) (lf 103915996995749) (lf 103915996995749)) (node (lf 52233044189211) (lf 7305739393590442262542) (lf 52233044189211) (lf 52233044189211)) (lf 1024113)) (node (node (lf 2214797333) (lf 981879284283686956) (lf 2214797333) (lf 2214797333)) (node (lf 8389107741) (lf 1022425976594284558) (lf 8389107741) (lf 8389107741)) (node (lf 6510288929) (lf 720660609083113498) (lf 6510288929) (lf 6510288929)) (lf 3473719)) (node (node (lf 10625756950164750401552) (lf 1135006070466281524) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 124805576261668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 7305739412282139934768) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619))) (node (node (node (lf 188423) (lf 113258758275150) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 9371954907919625748556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 8117261023746805940236) (lf 1794259) (lf 1794259)) (lf 17114783959)) (node (node (lf 5435957261) (lf 113257751363612) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1035951067651424352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398229021) (lf 693635712783958036) (lf 51133398229021) (lf 51133398229021)) (lf 3326217)) (node (node (lf 1269787) (lf 9297978763947629002798) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1022435872601735188) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 8560036935707285307424) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375437)) (node (node (lf 6641602578041397330052) (lf 927841586850152502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1022420481317765168) (lf 7047094345) (lf 7047094345)) (node (lf 15906480301) (lf 891809489551409200) (lf 15906480301) (lf 15906480301)) (lf 95666571690012))) (node (node (node (lf 1187973) (lf 1144037459715145824) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 9371909873022863589454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 8117360102938608271372) (lf 14832672917) (lf 14832672917)) (lf 2056379)) (node (node (lf 12013707411) (lf 125351842578460) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 126451891175526) (lf 8120639541) (lf 8120639541)) (node (lf 16980353229) (lf 792714903646765076) (lf 16980353229) (lf 16980353229)) (lf 3227927)) (node (node (lf 33537051025421) (lf 981880383795314734) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228325425) (lf 1044959918186889238) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498665) (lf 8117414157129253093408) (lf 57731273498665) (lf 57731273498665)) (lf 3342681)) (node (node (lf 1384489) (lf 1135007169977909302) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1044959920468590648) (lf 13893198019) (lf 13893198019)) (node (lf 62129856716849) (lf 7305766440476973973564) (lf 62129856716849) (lf 62129856716849)) (lf 138547525812252))) (node (node (node (lf 10403029131) (lf 138547525812336) (lf 10403029131) (lf 10403029131)) (node (lf 12282405043) (lf 8265123247394833252438) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068102) (lf 8559964868217642598414) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1148555360443678910)) (node (node (lf 12147957909) (lf 783720900679024684) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 1022420478901846028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051161) (lf 7305658333195195957270) (lf 53332690051161) (lf 53332690051161)) (lf 3211559)) (node (node (lf 10805797007) (lf 9371765743541136310324) (lf 10805797007) (lf 10805797007)) (node (lf 4765294659) (lf 1022413883174158368) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 6936768495413189017636) (lf 909421) (lf 909421)) (lf 3424615)) (node (node (lf 12416524453) (lf 963872582892437562) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 1044959921273897028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 972886377472131142) (lf 2023669) (lf 2023669)) (lf 927837189810274350))))) (node (node (node (node (node (lf 286731) (lf 95666438078510) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1008908578629353530) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 1044959921408114758) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 1044956066809086032) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 139646903238776) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1008923972329013334) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 720654011073822734) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523849825)) (node (node (lf 84023517546404981246148614) (lf 7896026213243641315372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124077) (lf 1022438071088152588) (lf 4094124077) (lf 4094124077)) (node (lf 6510338129) (lf 846759198686937110) (lf 6510338129) (lf 6510338129)) (lf 3391789)) (node (node (lf 12819062935) (lf 9298086853637220974644) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 124805307826208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 8560081975002093977638) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 1144014369836744758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 8265105227498765598796) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 6789068428839538032652) (lf 62127843418185) (lf 62127843418185)) (lf 2007269)) (node (node (lf 13892722831) (lf 1008918473160097820) (lf 13892722831) (lf 13892722831)) (node (lf 103915996881045) (lf 9298194960918998990938) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 8117423154432903200782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 925793)) (node (node (lf 5973155865) (lf 9371954890327439704108) (lf 5973155865) (lf 5973155865)) (node (lf 139100905971885) (lf 1022399588717477908) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709823844512) (lf 8560081968405024210970) (lf 123709823844512) (lf 123709823844512)) (lf 3391803)) (node (node (lf 11208532131) (lf 8043618185729653817398) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022413883576811558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 7010609521500759752752) (lf 8389501029) (lf 8389501029)) (lf 3416479))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 112158240014412) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 6936696424625011425292) (lf 14430134419) (lf 14430134419)) (lf 8121032793)) (node (node (lf 10805715087) (lf 1008926169741606940) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 1135030259722158176) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718491165) (lf 7010483405318030360596) (lf 68725718491165) (lf 68725718491165)) (lf 3211535)) (node (node (lf 12550627467) (lf 9297996778346138517550) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 1022405086409916438) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 8117360113933724549152) (lf 57731273252903) (lf 57731273252903)) (lf 3178833)) (node (node (lf 56628540203047) (lf 981884781841825846) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1022438073504071728) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 990888681353740336) (lf 7449927759) (lf 7449927759)) (lf 117656804573212))) (node (node (node (lf 1384593) (lf 125352379449351) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 8486511193479468286030) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269451923604) (lf 8560117989505461846028) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 139104664395965)) (node (node (lf 14161240211) (lf 8053981212) (lf 14161240211) (lf 14161240211)) (node (lf 101717040758936) (lf 9372081023002843512934) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690001999) (lf 8117396136133673811988) (lf 53332690001999) (lf 53332690001999)) (lf 3490077)) (node (node (lf 51129505521685) (lf 9371972905825460846638) (lf 51129505521685) (lf 51129505521685)) (node (lf 516129) (lf 1022418280818081818) (lf 516129) (lf 516129)) (node (lf 66528037642341) (lf 7305793446681575456800) (lf 66528037642341) (lf 66528037642341)) (lf 3490139)) (node (node (lf 3288670245) (lf 7600977394952135344186) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 124807186989116) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 8560280145480326545468) (lf 7583965233) (lf 7583965233)) (lf 963864887317676076)))) (node (node (node (node (lf 1204357) (lf 819754097153851444) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1035930176393625658) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644899552838074382) (lf 127558583386192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056371)) (node (node (lf 81000834017446539126980612) (lf 1144008871808172060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1035945570093285462) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498008) (lf 8117315068041846112270) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1040505)) (node (node (lf 14429905047) (lf 837764096744439852) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 1022399588314824718) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321753) (lf 82469680971798) (lf 6510321753) (lf 6510321753)) (lf 3440943)) (node (node (lf 104464343318678) (lf 8412724202890844700724) (lf 104464343318678) (lf 104464343318678)) (node (lf 15369543875) (lf 1044959918857977888) (lf 15369543875) (lf 15369543875)) (node (lf 1941675) (lf 846767995719483430) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 565253) (lf 1008908580038639674) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 8265123241897275113548) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 666609716033650700) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121147479)) (node (node (lf 1187857) (lf 1135019264605519900) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1135026961187274842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 8560280120191559106574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 14563877015) (lf 94566053969964) (lf 14563877015) (lf 14563877015)) (node (lf 138551150149804) (lf 1022408384810631188) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 8560136011600552755226) (lf 827491) (lf 827491)) (lf 3522875)) (node (node (lf 55528894341157) (lf 7896125297933001785398) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1022424878693253158) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 8117423173124600873008) (lf 8389500973) (lf 8389500973)) (lf 3506559))) (node (node (node (lf 335897) (lf 119855828107354) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 1144026463994839116) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352149) (lf 720652912501719052) (lf 14564352149) (lf 14564352149)) (lf 1024123)) (node (node (lf 11879587985) (lf 1026943867054456860) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 9298194966416557129828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 8560009907512451268628) (lf 139103322218715) (lf 139103322218715)) (lf 3178773)) (node (node (lf 18143888236565) (lf 7896134300734210031662) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292335) (lf 1022420479572934678) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394310) (lf 7010591498306157215776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673)) (node (node (lf 127005875298467) (lf 1008906380142968886) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231115) (lf 1022421581366280248) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 846777891324133432) (lf 7449731119) (lf 7449731119)) (lf 126452763508764))) (node (node (node (lf 1646761) (lf 126451891093509) (lf 1646761) (lf 1646761)) (node (lf 797232803100295312) (lf 1035941171509903438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 8117423153333391573004) (lf 52232775720983) (lf 52232775720983)) (lf 1139548161054572732)) (node (node (lf 83417800140907063963435012) (lf 139646433427484) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 1144052852273938552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 8560136008302017871892) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 33537050976269) (lf 1144009971320356910) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094042145) (lf 124804905173018) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642313) (lf 990879885126402080) (lf 66528037642313) (lf 66528037642313)) (lf 3244383)) (node (node (lf 7046832169) (lf 918836586618650682) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 124807321206846) (lf 51132458639373) (lf 51132458639373)) (node (lf 958563) (lf 891820483728162884) (lf 958563) (lf 958563)) (lf 94567060602924)))) (node (node (node (node (lf 1335431) (lf 98964972896308) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1144016568390123578) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895118) (lf 124809334472796) (lf 130855776895118) (lf 130855776895118)) (lf 9224480056518695862450)) (node (node (lf 918828891447050372) (lf 98963563118620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661720085) (lf 1144031961552912470) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 8117360104038119899150) (lf 15101272265) (lf 15101272265)) (lf 8389599329)) (node (node (lf 2214797335) (lf 8265105209906579554348) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 1022413881966198798) (lf 8389107765) (lf 8389107765)) (node (lf 6510321697) (lf 6936696432321592819738) (lf 6510321697) (lf 6510321697)) (lf 3522869)) (node (node (lf 1318945) (lf 9371972909123995729972) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1022420480512458788) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 6936804530807277813808) (lf 1859787) (lf 1859787)) (lf 3391859))) (node (node (node (lf 1613957) (lf 1008919575289135182) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 1008918474234003532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 5903651734897633214476) (lf 6107619411) (lf 6107619411)) (lf 7986798647)) (node (node (lf 5435957263) (lf 1026933971449659420) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 1026943868396666976) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725987057755) (lf 6789095454835348815892) (lf 68725987057755) (lf 68725987057755)) (lf 3227913)) (node (node (lf 12416458905) (lf 1144008871808794668) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 1022424877485293588) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 8560280126788628873242) (lf 1859779) (lf 1859779)) (lf 3162439)) (node (node (lf 125905692565667) (lf 7896134305132256542774) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 1022438072832983078) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 8560172052492199690288) (lf 15906676909) (lf 15906676909)) (lf 126452897726469))) (node (node (node (lf 1253511) (lf 123154362990688) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 8486466157483194499150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 7010555458514021908492) (lf 16443449541) (lf 16443449541)) (lf 2072827)) (node (node (lf 1812127763) (lf 1135030259721961500) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 1144039658134306916) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 6789194534027151147028) (lf 15101305037) (lf 15101305037)) (lf 3326229)) (node (node (lf 15944730714125) (lf 9298086850338686091310) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298414) (lf 1022435872735952918) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454243941) (lf 828750298675085344) (lf 62129454243941) (lf 62129454243941)) (lf 3211609)) (node (node (lf 8486322021408760414342) (lf 1035927977907241014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 891813886658396216) (lf 17114718415) (lf 17114718415)) (lf 8926461980))) (node (node (node (lf 1812045835) (lf 8926462064) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1144027563506401358) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 8559955861018387841038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523604031)) (node (node (lf 10182836931263069331460) (lf 7895990184446622285868) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105016045559963) (lf 1022405085738827788) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932669026382) (lf 1044916484390387732) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195173)) (node (node (lf 85837127663781805736280084) (lf 8043600170231632674868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 1044959918455324698) (lf 466993) (lf 466993)) (node (lf 1049465172316979368) (lf 972865486751203360) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795)) (node (node (lf 12416524455) (lf 9298086856935755857978) (lf 12416524455) (lf 12416524455)) (node (lf 990904631520952460) (lf 1022435875822960708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 990900775847329862) (lf 811059) (lf 811059)) (lf 1144008872412823596)))) (node (node (node (node (lf 1597579) (lf 963870384875814966) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 8043708269816829296716) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 639588118269378572) (lf 62127843434573) (lf 62127843434573)) (lf 8389566517)) (node (node (lf 9961593089371192508422) (lf 102262098051100) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995733) (lf 1008926171352268890) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961290) (lf 828740402130911246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1024097)) (node (node (lf 3825410069) (lf 981879284820557868) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 124804099866638) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 8560009910810986151962) (lf 6510223393) (lf 6510223393)) (lf 3522871)) (node (node (lf 15100813465) (lf 1144013269855240244) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 1022435873675477028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 828759093828583472) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 319495) (lf 113258758340686) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 8486529206778466173004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 693631314737446924) (lf 1728707) (lf 1728707)) (lf 17114783927)) (node (node (lf 3288604689) (lf 1135020364117164060) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 9371981940512506298464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 8559982885914686996500) (lf 68725718605853) (lf 68725718605853)) (lf 3195149)) (node (node (lf 50031738724379) (lf 9371765740242601426990) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 1022438071625023508) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 6789194540624220913696) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 8412490009117514285188) (lf 9298086854736732602422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 8560181059691454447664) (lf 1957999) (lf 1957999)) (lf 100064484048924))) (node (node (node (lf 1253509) (lf 1035953267681312868) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 8265123242996786741326) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691524) (lf 8560081960708442816524) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2072701)) (node (node (lf 14161191059) (lf 125352379449372) (lf 14161191059) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 1135033558256975974) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1135030266232520908) (lf 8117360107336654782484) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3277079)) (node (node (lf 51129237069837) (lf 981880384332185646) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228325409) (lf 1022405086678351898) (lf 4228325409) (lf 4228325409)) (node (lf 66528037642343) (lf 846764697184600096) (lf 66528037642343) (lf 66528037642343)) (lf 3359067)) (node (node (lf 2751782949) (lf 1144014369366868022) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 1022421581634715708) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 8560145037491505184828) (lf 62129722695761) (lf 62129722695761)) (lf 783720902088310828))) (node (node (node (lf 13624254603) (lf 139646903238768) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 8486484176279750525014) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 8559982882616152113166) (lf 972895731106496662) (lf 972895731106496662)) (lf 140204511772862)) (node (node (lf 810731505810817156) (lf 783720901215895596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 1022424876948422668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690051153) (lf 792716003158392854) (lf 53332690051153) (lf 53332690051153)) (lf 3227943)) (node (node (lf 12819112091) (lf 8412553066105004310580) (lf 12819112091) (lf 12819112091)) (node (lf 13356277955) (lf 1022418281220735008) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 8560118002699601379364) (lf 893003) (lf 893003)) (lf 3457383)) (node (node (lf 15637749925) (lf 9298122885732774887482) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097415308) (lf 124807857963078) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 8560280150977884684358) (lf 2007267) (lf 2007267)) (lf 963865986829303854))))))
set_option maxRecDepth 524288 in
private def p20929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1241d443ad80920eb21d3c049074d0e9602483a4875701241d54e138092384a33fc6590cfd1a0632c86808d0719643414e118cb238420ecc04703b106fe01a81be895b196c25644ab8cb612aa180c65d060112c632d84b08953196c25444af8cb612ba707c65b1c1d19be32b866e812f00c404b40938062024a0d5c53903550e1e29b838681ff00cc07f40ad808602b22a9c5350aa504460228110812b00c404a4099806202622a0c5330a81150e29985428aa314d42a8454f8a6a153a0dec0350379070601a81c0838700d40e14395806e0e5217ec65d05f90bfe32e82fe8a8b14cc2a246738cae19ca338c6570ce119b632b866c8cd7195c3354787808e1e1a6b5c0371ad519ee32c867a8863030c2184ecd8e9610ca218c3b308612406766826504d22402766c96d04c224c2765c97104ca2ba2764c3a90a6e0e1430b4ec78c2e03a46cb44478b32087c10e8617088a111c0134d978b32165c042873e9a9b365c6a683771a81365e1bc837b1b2d3b16021804704ad3b0e024847e9bdb14e42cc81c10471358e1bb837b1aad33c61bc837b18a605446904c6f98de33c40b18d629bd704e40d14c3d829e058c61e4cc787aa105a624cc49198e05c46b14ca9995237b42028dea8e4b011402382d28a9714c42e48637038e152a358c6b10e491c3e387824a8e131e4c3844ec182ae2d7a689cd131982055c6214d89838e362272dc20d1cb5387e1068e1e8e871e4c3a14ebf9876311c0ab8d169877053c0b18c3a9d7b0a3c1954ebb9d123ada75cc20b060e396a74ac2611d293ade13b82d705793ad6388872a9c5b38b42fd4eb383be2ee2758c05d00c209aa74ac20904951de63c987788d6f1e7435b80528de71d3c0ce87310de510c62188e9500a53a860298ea10361093e12781d49d5f1d5436cc7a10db13aa63bf87649d4704dc75147978f4e1e5c2fd4a89833a3aa436e46d18f461b42536c0d30209297653684e109c6139452e4a6d9d5e29b42768a889d5f13bc2788a528d7f297c2798a7c89d313a42758a5081bf037c35f471b8f3e1c6a3ccc79f0f3217ea3acc79d0eb13ab637586c58f421b12755c19d0eb23aa63ce86ee9d1f3aa47478a829d5313bc2798a649d4f1dfc39547498e923a963d186be9d47033c038497f862e0c2c4bf4ea18dee1ad274fce210e313a7624986b980a61ae43ad4e9b80a610cc74ace950d6d3a661dd81250a36124c2198e978eb23a563ce874a9d27010c12e46f98f3a1be2748c13b00e13a3e2788a5a9d1b0bc439784a688d3079c0d8446188c218042344e298cb21764714472f8e5e1ccc3b4467d8cb218ec2e8867c9cb3196c72c4e578cae395a3a8c79f0ea1383e21e8e0e8e8b1ddc3a245f98caa04fc25e85f89d171ccc3974e898e3a1dfe3c9877e9d0f38ac3d24e5b8caa0ccc72d4e85886e138424f4e818cba3a0272fc5311cbd3a0e1cd85489d030bf4301866c9cff0f541fa4e7d879201c2371c7a10dc539ee35c80529cf307fc2bc4e77892a39b273ac65d06961a02358c6b10e091e263c4858687b7197430a828905160f6c2584e7384361672738c65d04360d2c2ec86830c160c02737c0ab082d39b621d84808ebf1eb43af443f887e11040134e6b8cba0d3434142718b2a39a2136c27100ce09b2734c65d069a1a02733c63d090b19741a6867e88ff1214304847e9ccb0f841ee80268a9b14c42a646ab87aa1aaa723c63d0cf538a61a5867c86a30d4433e47878a6a14e40ea47858d621e142c347678b0e092c3c387a70e191ab635687668ec31e9c3b043db87c6009a1ebc3db07ae009a39fc5370a72009a393c7930e7d1c4e26d8e288d5716f472346a98156086c1a48258881314c4393872b0d521aac386877b0f1209342a684090b0d1abe35787128efb0da415e470f8e1e1e7c3be4e63841a092a730c20904c6092a72fc39b0a9939762c387650f261e2272dc27b05d90bd6106827b05e9396631184d30cd5395e26c86230cd51cf624f83f10ebe1eb439e4e558bce17846e547118f261c4235cc78f0d71394e1bf83a6834f00d40f981a703810ace16382e085530aa430182b29ca3033c0d14091806208c40484e4f8da2037e3d186ec81bb037c06e86169c9b09fc17e4e158c863852724c1a7037d35ce31582ac9ad714cc29b83949ad339246b583b71ae5359e6b383b3076235a26b3cd6d076e359a725cb8507662e1a724c3bd077235a2723c65d042a1672722c5d307aa1672721c04703ee01c2720c0db01fd38fe06d813301fd0096034806700aa075c01283a89c7b01241e280709c77178c2f38d729c7308c413a4e378a6a196431d86169c6b036c15280fe9c6700c404846f78f461bda718c1f3008e069c0eb4737808e07d40ec457f8f421cda250c64f0e4a1cb435886ad0f4a1d9c25084a30be215fc33245f985e617e42524e2f8cae16cc310866c9c5b1e643cf87289c4f10f4266865b1c4d05260a28149004d38ae3d687249c2f385c258410f821e120229fc5330a7d38a62dc86709c4f0f7c2544e1b8cb6386a712c1bb1c4714cc1c985449c431e9c3934e1f84f20bb270ec6c50f421d1a70dc3df05cb110c25842e385ca01ac1714e19863202240bc4e178892112c0134e158a6a17540e885529c270e0c1d64e118c7e1a0a707c4d309513836032806b04e915ce106820b11fd15c62b8806f0ae5) (ReplayFast.packedGroup 6 0xfe606683f89f27032c1fd479f808a010c0ca43db82960f6c0a5879f06010f6e30a83da8f3f166c10e821f0f3d3e4623283f308c53c261918f089e1b10ec7864f8f835e0a623cdc5310f353e362eb8e6a9f173d640348dea9f1318f433f43db89620f941ed43a38746190423e4e4589ba19c2711c5351c8922563138e22912707541664785850a0bf22f9c5f3112517ee3c287048be71a8c44a4299853209dc2fd45ed8be617bc2f687750e563c141764f8784fa185a7c2c5551d0d38962de8e249f07182c1554f81854e11827bfc43b09353df61ef8ea2837716dc0dd44478cba111a7bdc35302213de614a81b09e0f0f542ed8f068e771cec3664f739ee619e21ffc0d301e50fde1ff858d07ed1bce06086f308593dde2db85409eeb0304377819c9ee71b640814f718b1e166c1fd4f6f82c603c220cc0d5029e03c2209c413083126b619e8335067226b27b6c5791ed701ac24d4f6980de3d9e03682e69ecb019424d4f1b80d63c6a7b1c103001607227b0c137034513461ec84d09ebf175c6634f5d8bb20d543404f5b8b12164c1fd4f078b7a3c1a7acc13909352a3e2ab8a8e9eaf07ec11e4f55819e09cc03581a29ea7032c6f54f51876a1ada7a7c06f04e5175631f867e83a3190c2ea81d10aa13d362dd86250ce53d2e22684570c2d0396072807d05f205327a4c0e50c2d3d1e06980f0835306a40e04f4581de001404547718d961dc27a1c07d01253d0603a809f011a3a943634f2581de3c940824f3f8c26181c1684f3d87be12c279dc1fb03810a6613b82d705313ce625d84bf114d39f601b8e7c9e6f02d40598d44826704cc15182e89e6b01e404f4c83818202dc6414f338776303a798c13305612ed66008bb50a8e30523d6c3c10f593cbe0d281b09e5b08bc0df4f2b84a603241354f29872e11da78bc2151e2e180c17f4343850a0d0a793c0cb01313c9636886da8e2b031404c429b8e2a0a6a791c1eb1cf53c8634986a515d53c7e14283471e1e3c42360c6c10da93c7613c830505dd3c6e032827286870d0c78cc21b06011b963af86e49e2f16ec192866c9e2b07441694f1393ea10744f64f118c7e0d1c3414f0f8b2a0c023d1c20d0f453c3631586169e1709dc3cc4f098c4a19b21a8c63f0bb20d42108c21104b13c1e108859c888f09fc2238e4c8e2f07ec1394311862204fc38b4ef58cfe1a043058ef49e0b0cc433f4f038c6e18c456e431f8c3e0c7a0ddc1bb0a813c060e3824a9dff18dc0e3854b1d133a2415e4efd8a6218dc3cc46878d0e1a5c3428ac48d0f2bac3438ac09c4b189c71246bd8d7a1e9277dc6b70d913be613d82ee8e2f128417745fb8e2e17ea77bc1f703b13bd62ca82fc9de701a41ca4ef1826e0b9a777c1bb1ddb16dc2a24eeb860e082c1784ee984fe185a773c2151c993966707858d1cb10a3631d85d10cf5007600e828c9dcb136c76947358ba218ec2a9854f03f215ea18fc31f0cc90e2e1c5873500a53b8e2d986210cd53b8610d825c9dab16cc76a4edf83fa0b9a76ec2050ae91c0e10285788d6b1ad438181c884b7096412d821903ad3b6e23a87510ec5037606e80fe9db3136c2944ed78c4e14fa76ac6210a7d3b4e2dc866a9da316343354ecf87aa1042268c4d11d4710f42544e998bb2391a746c5d90d013a1e2da8627072614fa742c5b909aa19aa730c20d1cc13a0e2d98e569cc30c443328e8705e138e63a187649c6b16e43364e1f8bae391a70bc5b909ba19aa6f6c5930cf530f6101857498770f4c24f4443888612a2536c2030af11d063a0875108e9104e2c984128f5b0dfc1d447a78bae19ea204c5cf081110c602084308f471954746473d8ca61cf23d0c5331bd917e61e885f88f3f196c70b479d81823a623cdc6351d05043e322810e86a319641a8479582ce30f23c9c16518751e4632a8e1e8f1f00f4536424f808e093a3c6c2011d451e2e3298e8488d300b423442b3825a0aca3c4c5c51cc10bd619f82f48eef04cc71a474d819a38e2178c65505e114f6297853c81df00ac07745498a6215220d9c02d036506c601681b0871700bc1c5408f8052023a045c02901150236014808c820f00f40834105807a0412084c03d0211040e01e810281e700ac079409d80760272050c03b0141027e01d809e814700ec05141cb807e072a0e4c03f039103de01580f681eb00ac07a40f1805603c21cec04107390e7e020839e8e0f1e9c38346bd8f5a1af2380c78f0e011b063c786c08d971e3c36547398f1e1d32399c78f0e711bfe3ce86fe8dbb1e7436e46d38f3a1b4a38fc7330e3d1c5e39987168e171ccc38546e98e661ba23a9c7770ea51b9e3bb86e68eeb1e4c3c447738f261e4238ac79f0e291cc639887748edb1cc43b647358e621cd23aec7310eb91d3e398874e8e771cc439d47038ee61c0a3b5c7a30ed51bee3d086fa8bf71e6c2fd46bd8f2a17ea2c3c78d0b0d1aee3c5858680a71af402946b58d76014a359c6b500a519e6359805285db195417642ef8caa0bba179c65505e5199632786648ca3194433c44a38ca6128a253c653094d127e329849e894b194c2524e758bb239d2723c6591c8d024606680909ca7012472946a98bb61aa2389c6570e250b9632d82e49c9b19747264e4983e6392271fc0331c7d39060198e4083a7011c0e941d5808e07520ebc04703ad076e02381da8753)) (q (ReplayFast.packedGroup 6 0x28a82fc505080e10b282ec1f1024e1ada82dc1270c9a124a82cc0cd1bf9415e70e842c9e830fbc7a047358e6a15c274fc281004d0b0613d82c11d3e0bb2774c65d1dd141562ec83550d051af618f82770d793d960348f648ce73934312858f0ce53d267a483f49c07032c6fec07d1c6532b66568e03080a37f27a4c5bd1c660fda6bec1af1af93d1e08a8f4681cf039c7a4505385620b8a827c075209d22562b885b58b6a2252828c06b00ce068a827c0b1011913d627f849d09e9413603c9026a097191c24950499cf61bc40ce423f829e067211ac2350b1e08fa7d0cfa10339411e09d82e6837b06f47d281c0a08b1784219477187e6024a27bc0b7080e13fc24e809f0ee213da81ec11d20792a2608b8a890209410e2c6841aa08301d4058809ea07f10cc34e84caa07b034c80b42c980f6031404942c385920b0c30b503b887a12aa81cc5d70d0140de10282e89ea301047a85035801e005403850338766100c2164f459d4a3d12818c06500d23dfa1c0c38107290e2e020837d071540be045800501e140b62e985508833047420c502b854638fa814c407013d409e202809ea04b091404e500180564002811c02b02420eec800502189b2407e311866ea03b0314719501b8876121a80cc031019601c23c8c305066a1e427a6c3271e993c8e016811b007a0efc79141b383be06940d940038e6639ec001839ca02f059c80ac19d1c9e03c2809c07901391e4e3c98c2102a630a2095c5bb0bfe04ac3364fff9ffe05a40a98af4846f08dc11e80cd012540462388b5c977b40445de8375179940461b5836f17753f16040873e919f3f14467500f96e2146c5b74fb39fca3eca806c04300aa0974139500b81662c7a804c5e5170d260e2a38982a00f045406981029ff7181c309818503020b4a759cffb17fa0edc6074b9197223acc5d25005852e3cba801c125023a2cf2800ce7b0daa03c27ffcb6902a22bf279dc07701152a3e29985391e752a2e299853515262a3c5454f3185c63cc41734b9183d607945c84ffd805e00b45cc4ffb877a0ee45fa4ea1834a3a827fcc0b901822c0a7a2c6d11e893fd6455855911513fc6015802f166d3f4e7e98afd02c62cd27e9c1651fa53f96009805501253f864718b769fbf0a947e04fdb981e146c60a4fd980f602b27e9c16915e13f467e88bcb03c22ee27e8c1ef03ca2e9a7e7cb3d0a362cea7e3c6df02093ef65c3814f16dd3ee61228b249f5b01b403782e89d5f17945e34ab3822e04745ab88d116790bbe17781770dce1cb24c8c1051d5e1232471c8e30d463f6246dc55f0ace236a4c7c75b0925037e0a880de91a304a446840df817201dc04580df0339234606c80fe825704ac3d0c5bb1cad04ae19385330a6a16ec7d68fdb11a22acc4c7812b16fe2e3c3d085770796192c5c447a191a216ec1938fad1fb62acc4c7812b171e080c7de412b8a6614d429c8fcf0f42068c036806b025604c40e085771fa63f445ee897985b625e24c7cab311a23f6c7d683270b7615544c78b7f1f9e1e846f58fdc931f14cc29a89910ab20b744c7499185ba2642559c8d11fb63eb419385330a6a16ec7dc8fc7171e2acc46885bb064e3ee47d68fc7171e3f6c7f84fc78a6614d4102857700da0ba2468cfad064e16642dd8fef1fea23447e08fe104713f0629985391f8123467d68fdb1fca23447fa83270a6a3f1c7ef84551fe2264416e8afb02c62cca7f8c5331fe12346299853511a215644674fc7832e3f1c7fb816b160a193457d4ff797b219346084fe59fea3fbc7d683270b763fdc7f28fe184020ba4036813b1ad63f827fbc5990a6614e411c8fc11f913fd67f78fdb1f5a08c47f9837b17953fce29985351fe22ace559856715753fc62ac855f15693fbe29985350ae13fb600d80929fd72d9c5b0829516513fa629d8b829fcf045c0824fe586f22f727f1c041007a2d4a7f0c6110bfe3f7409984649fbb3f747efc6470c922f5a7eecbdd0c9630527edc6a51f593f66299853511c2156446e40a7814e105a7ebcfd70a3614546084fd7981614446044fd59f5e3f526b5ce171ad53f565c38519171130f629985351dba30f47df4faf8a3a147c6044ebb8c6e0ce42a581c71d751ef63dd87bd00e13eb67d68faf1e431a9c7904fb580663ed27e9c6070c2614d429c82cf05a20d3c0ea4fd1974a2d0c14a8bdc9f9f017402f81a291c714cc29a88df91be239c2ab88e29f9b30645c7815502ce3edc5bb8b4300ae39027e5cfcb160e058c59f4fcb82ce05ac5784fc997ba0dd45e54fc79f8e2e2c583816302a22cfc7ca8b729f8f3f1c57b815502ce2bd47ca8af09f8f05ac0af817116be3e545954fc591a2155c4694fb99f7204dc02e81a29f6f30640aa8fb69f87303c2f38bca9f8307f40e04b3186f62cc235fc67514ba1afa7dfcfbb1f7b2dfc1bb8b7c9f770de41bd8bba96b73014609847116b53ee63d08f60886310142184fb796ee30640b3816b16862c2c7dac0db1f6701f439f47a180ce033c06587a09f6317fc3354faf8c0e164433d4fad9582181c2c8867b1f571a445644fa98bae38420ddc62903753e9e35c848c9f4b16dc29f4fa3825e11e40884fa18dda1b440774f9f83ee075a70bc6231c2d3e760668e3285130a1432182ce843b0a2410e82fc9f3704c407f4f998a8a07fc29f4f978b7a08f27cac1351c81) (ReplayFast.packedGroup 6 0x1c0a7b9c03f1ee51af630f86bc8ce316ec338510d92b625a41cd89569e4b08340e38f249bdb063c064819284b709ec12d8e5a8f53133c886866b0f5217f46f6510d8b12163433d860909510afe16d82bea2171a8c47551098d462a52514c6a31451441e3518a4a9da719fc34085fd0b1219b23ccc6a3133d160e3518aec85e71d8c3b487991d16160c17946258c4a3b4a865c6251dc916ce2d990ca8553018401a803300be0b9c1544f2588120bd24c5c0d31e4924764c5891ca20b0c2418588f0931743b44c551038b764406311866c9df30c2477c437f86fe0e527d2c6271f493cf621e8f3c9323046c4c84425884a103207ec62b08be118c1c880fca1ff164c1fe47b1878e119a07ec0fd00e1194624a85228b033a2c3d8872d0d5a10dc27786510b02129a320c43b092a11fc24085fd0c8243f67298464a1f7157c3cd43a388760e8a77cc13f1df143e6269903a874712541d14ed1827e129625e84a48b9712ac25686011da113ce2e584f30ca104a6094811085cb0b9472350df841a0c3c044826305da41e635890789d4f04f477c47a9a1be19aa14dc29b0f51096e0e387290e360af2052c067014a096a2a5c55f05ea3a9c2a546878d2a1a1a84ec3cf213939361918e4d0b1e3c22223c6250646111a87bc5ab0d75427e187820b0b4a427a2a7c6430a9d24462d285a3122143d6312866ea1e7026c12e50bf87a642fa878c0ab032543be7d48190a1db18942dd83270cd90b962c982e4853b0a7430b4f018412098478044438886164c72350eb806a00cc1584925851e0b8a18dc92506360c6446b50e98602182c34147678a6217240e38766924b249418e888a9d0b0f6474241f383e60752873c6a31589439639784a6831f064c0c780810159438e34786991595023e03a80b1011d1116240847f088a0e9a870cfa9031939ce32c85d91ce53a1626a8e8521bf180425450dd8d322b0a7a7c0691e9d436e31f83530cfd43661468abaa1af1a8c50350d58d462a12869c6251d09422e1a6814b211538461a98e1091f709a413288fa8f0b0c943c2505f8646417a868c16f186d3b9e1a68ee6a19f1c2c3b445458b661512866c3550cf9432e01b80350a89417e1a5905ea19318f423e497985ba25e2727c14f1c9d431e29885c707a61dd2862c20904c208a2861c5970c2d427e84f82f28a9f174c2a750c182ae313285fc5cf0ee942f602380490aa542ee2cd8238a1730724380c7010dbd06d60e281b48f13071c3c447498e9210b27d0cead0339393e06a811d1f410a1e727819c850314c41404219850e0862716c65504f63ae431c8e2ca16f04fc85ac335041a0bc2859c309041608a418480891dd60d8c0bc50b186663be22c2c58505e142be7ec8257215b0b1412c50ab81822a22695c14f1a5542a67068c6e850318d43cc41b5850206d2853c333066a24f2852c5d10c7615427bac6b71ee906d610981b4a1470f1c29250a187aa0fea84fc5f70ee93c2e3188f0a891f14c42474229811216c41144c6b99da31ac0b18d5ca13b16c43ba509b840209aa84cc16f02e2357284bc21504fe0c8417f4ebb8abe3aea84ac3211dcd424e1e984a6a123019c03282e692f725ec4d082d713c125ee16d897aa11f2b542ac8adea11b159c571508b860216542cd86830c1212c278cc34b1e31123e0e3848ea11305940b48c34894b0f442525087840609ca842c3d51cdd420606680989cff16242c983f498df08041734c498b7239fa482c319062a2412615cc6f1892059c0b58c2aa0f7420483d893298cb339c695815718c941f683e89a305ae278a6bec3131af941d62c984b09c93392412a825d03f641d2841cc9b081636fa840c26904c225ba78ac6431e2941fe2af8ad08107020c03e83faa0fb0b7416d897c842308ec1648210a0f709944814f99811217ea29fcf990af214fa83cc5a5045125ee16e897aa0ef0b9c1575075819209d2839c285068a0c02737c5db1cdd41c610d8349060141be1e885870eea3a2c3b285f8a0db01f404b471d841a09ec0e382bd04961c4438e4f838bfa3e0a82fc21b1c991c3e2e482650e1d086610c81cd0355112e25584ad08960f94013444988920f8c25441b5836a06aa387c1c70e1e417a835c1c71d1215642a54785842a1e120e8ce1503a20e961e283a48bf7098c10485fb04513a062dd82151d01417e2ab854aa02b047480a438b87620e2a806c0592019000e0208002a02f047480b4ec980923b2239ec3d10e7941761dd905ea0b70efc82e4f4181623d02544c0d7151113de03c84f68a07140c81e502580f2409211fc117047d3db61e58f6c862312fc188504d877e416a814c0b72099409e05b9026a03b02dc814500583be4012559c12515653ece0188fb29edf04747b74f7983d23de279cc4b71e711c66066871888f704bc23d4673864619ca797c1df1e5d1e6e2e3879a9e2f0c9478b4f2d83f63cb279bc0b71e6d320e0618c828f1f04543c7424f83ea093a17ac65505e91dde01987768e9b08043a64fd980f640727d4c0c51fb13bbe1a98fa88c5318a47774e458b723912729c3c11ca5392601a8e48a0d3176c055825ca0cf0d1c3c24e9f85063a7a832c4f109453a464ee8a15067e25b23cbc2011d211c660fd822f04e911ee23d8110891f1e5c38c82bc8917122c028848e8a87189c2a15063807a046c35b5061880e))) (q (q (ReplayFast.packedGroup 6 0xf4c2f790bf041a1cac2f68e5b0c7e276a1e6ceef0f4e175c4ed863b1eba1a0456e896b06621724106825a849b198417e85ef0bd6193c43c88770aa6436c887831f13b6284c1468f5d0e562b744b587110efe17240e3833f041a153412684090eea0e5c04d8a73079a175c20d45538d122baa18fc87910ee436c88789db14263d7472d896a85fb187c4cd861d15a616bc2d6892f1c4a291a012c60b1e3204f410d863d152618fc31d86070c0a21e443b910f0d5241a455488e7004a10dc78382fd148e1e943af84a4804b07d418f802504e90c7e128841285fb181c3059095042a1aac4cd88e705fa291c192831f15d10e9631f89db0c7a2a4c316867d15ba1a0474685bf0bae25ac5398339038e16143c186af0e3e3adc4cd90951d2a24ba176c67f15d509c621b90928497215c5608fab1eba259456082650b8a09c4504820d226e2b1c1768a9f0caa154c4ca87910e563a2c388824b1d0a0a3451c8abd0b4614c40e383a50b0d154e56085531eba25942e29137158e23541768a9f04e2282432a90d321da28e4488892321be02242fb827b0bf60e964e7863f0749154e89b8ac711aa09c4504830f061a154a12dc2f906ee096a2c2c635156d12c632d90c30961160631b825a85db0bb478243e187c202a420d448f866e13bc3198437061204fc25385810b090bb689b8ac71c321aec4919137158e43b44ca848f14d60bb4543827114123a647c4896506a62b041468305041a173c13289cf05f22af2247c27114121aec4919137158e43b44ca82790be2195470f8a87086e19cc77787a7139e0a347ae862d05ae2af424789648d7b188c33542ed85da1ab41388a09086e13b435e84a68d7744dc5638e190d7609c4504820b0caa2b042d28ac90eea1cac75c90db139d2b26298828d15791aee62b8ac08be30bb43568271141217c456486bb1471315e2e285c112ca433455e4ac9a26e385c56346bb9da22352312c5350a6615da176d14315820bb47d545538aa62652176c72d04e2282417689950f22397a2a9d0ed12450bb62a9872d04e22824876892304160c1c176455384e228242a9830911a9154e1388a090aa609ec4e78625227a2b22312c55304e20cdc504455384e2282413d89cf20ce2b24560872d06a2259410682f1226a2b041388a0904f6273c1a889650b8a083431f8279132a17dc32a90ed1246169435d83a51472189426a88d5027e2a7a1d2c3cf074915462978655041643da1d2c7a714d50e0e2a9855107060e9235ec13f11a919ce1388a090666440a17cc33f1cb6071c75a824a84e30be41388e711e0909c678282f9069a19cc13f8271060119ce17c89950ce63c7c171467385f219cc78f89ce8ce70d3435e892312ca098442b82d704da366217cd13f20ce2b241a6906715920be431f89cf226e2b1c35e892311aa0c6442b8ac104d219cc6d38323132a0b8c16b8d988ce7419c56482f90c7e273c89b8ac711aa215c35e826d20b23834854905f1c8239444ca82d718c2338c0b18d4e85f344dc56388d520ce2b2442b86bd12462b041348f8d096612f43398a391c8a0be4714826d20ca336c0b381711a86380c62b5065932a38fc4688d99059e0b5c4e74f8d8d7a248c8338ac9158209a442b9065228a3e346d75145a26e137456350658d7a248c8338ac9158209a446a8857147241b40448c571f1b38a41364767841209843b3438f871e119a70cc3d11c31215e42b8f05a0ce2b2270cce1714711b9625e84a30dca386242bc8571cbf3d744b24ab78b8e397a42bc33d15920ce44e7863f1e0921561e990648d7b1af455b9137158e0c94717431f898e16b418f46bd9f1a0c9456385a7228a265446a8855153e12fc18f87a50ebe193c2978857069a19f47c48abd150e18d4873843714d61af4881ceef139d215e7c68325223921567c6832510ae2154887911ca0cf1a445604f8d9f1a440c88e4f8d842a419c4e79147147245144ca82e305ae235418a834d05fa182c7c68a6b1582107c6e651479c8a450a8a2d0ed228744dc563514180fa009a89fc14b153d0bb6176913d0666273a89ec351066a2592450d10511420c7450e513b8c5600d401982aea0ef18ac03080350066017c83b4ea1807e3a8283ad0750d050f161e283a6a17f083485f51398c0217f424351378d3a2b0289ac69d158d44ce3458ad4a263157c2ab8ad8a25f1044896c3c30751284606782748d831b047a3473d897a1cf2507ca11141d1cf62d880890e79383e1ef8e0ea25710f426684a8a2531254087c43b021d449e2c48e5694231a8c5084ea183be3a827b1c6dd0dfe3d8a892c0750139448e01f8e7aa2431a7488fc6a311d944768888ac70d122b2288dc3c7006e010c0648796a23308c482c511781a64052756c4d90a4d08fe059823f1d5a404a338c3250ce143d619190f4a1cf10dc2768c3a9f0301b40d14715899a40ea2dac5b507263e0212fc25f0d1e1a94873425f8d1e1a642c186a305b60ccc347827b0c62385c72b90212216441c2c4858f0b760c0c499820b1d72022439587290e121c6c8628229057a25bc12f837b038a095c12a87150312061488b813f186d445e26c903b155944561848307111d444e0699000a2231a94871510f869a0f6a862c319218942660b19098a0bb02dc82e5061816e4182812c0b5204913ce31984f29d030c9474047038796) (ReplayFast.packedGroup 6 0x2940bf818307b63b1a2f6c53317961a6c2f68ad68efb04ac23f46618cc22e3a3bac5e70bc6303a38fc2eb0c2617fc181871f20a512860a184a08e3f1c7c02c80330bfe162c181866d0b32184c45082ff01b612860a3873e88ff128427d847e8e3f17fc18182eb0c263cc22d4cad70b52267a386c37b17051c2e29a8533040a0bac7b385768d5f1abc0b181511651189610186248b5f14cc29c85ae8e0f2bfc1f68bf48dcb14cc29a82050dc91b9e7c883948dcb0f242bb46bb8d32286a11dc1bf054208ea355c3730d551abe7608b2a8d570de45e6469b972614ec5df4697980614545ff46878a6a14dc23c83a88ce7135c1ca46619fd22de232dc0a9082d193e062807085d70bac319c4fb0b16395c25046059d5e3062175c2eb0c0a187e351824a8c0b1a9c17545f783f21e1a2fac6070c22184c30685ff030605fc76343c58a6a14dc1e245ef8a6a17ba2f8cbdd06ee2f2a2f7c5ed0ace155c57245ed8a6614d483f8ada8bd71a9c25045d9977a2e045bf836916f9173e2998539045a16be0fd81be8b472e3c8048b7c85d7168c4cf82eb142e162c78485ae8b470a3c2d18fc10a662b5c29a8ae10ae200942ac85af174a04ac2d4c1af12650bae17585a39fde0b462998ad70a6a2b842c585ff004a15647ee8bdd0b5e19ac1bc8527171e148456242cd859a060c16842eb8b4614cc56b853515c216a409982ea8b9b18442ff85bf878e118a2d6c0051edd04ce3a682010a662b5c29a8ae10ae200940998559168616bc585812b04ea033c5c7816311d50bae175853315ae14d457085ad0ae200942ac853315ae16fc7e0899f174a06bc499812b065516fe5e585910b320a845d285af025624cc83d8225215e2c2a2d7c0250d322bb22d6c5a30a662b5c29a8ae10b5300942ac857117d1168e183830b126604ac576458781c23f122c1cfb9177115f634e88ea8a3b1a9c49344f389e6147c28e8e008aa7154c012869b22622b8a2a9c6970d42423a293c6a50d4e0092279cd750a3235ba270c9a3132e15644cc44a18942160c57744a18d3a1a640bb447f88fe1a1c25090e288ff11fc12544a18d422bb2247d11d0d26444423fc69f15dd087e10f814720e5112e067909a88931c1c386443595ae1a9c55c440995961a9c57643df84c209a4401429b853619921edc2a305c10f362c49042874b155c50743518ba218ec85e4343878610420a4c4490292112a19ec68f00490cee0228049090d0cde41e883b004d0c7e0fd8a1086230bb456142f98d4a0092176c6990049096e0a5908b0c16185483a41798b9e09ec1998639038e16143bd87831c421abc38f8e5b0efa398a012c02502f2284c0bb834d1e4100960bc8a13004a2aa443c887707b505e60bb8f21004a2aa486d8f5d051a276c4b58add1e0605e418f87911d720c2c1764179867e071c2e4827b0e561ca4388871b1cc60ddc15e402582ee3c840bb833b11ce009417c896b06a2276c12d8a13027e09ec77c83110e5a2ba4356817884b7096c17cc2f9066e284a0bcc17711ce12e40bc42f982ee239c25c813f061242d439684a10d5a2ba40bcc4a307a205e2012c3310cfa2b74012896b06720d0c4ed402585f2284c198867d15ba3a64549821b0bb205dc47384b91c52009453985c707360cf417e81c521e50d0e19888e702ee12e42e48eef14e63e24549839b067a092417e433d87a61e2c75485848677138c2708a731c3e2a4a19bc34d074a19fa17cc335066625ac1a889da85db266c49790ed15d10b0626c90f48503394c23f425b9cea25aa126c5c905f105de12588e70676284c1ef8aa9027e0c24126868915d2096c39686ad0dce123c5498177097a05e670b8a4682ef0f7c554813f10aa29cc0bc8a471da210d424a84d90c46118c0758177032e149a0bcc4db0b7242840438179032e3b6212dc3371e3a3bac4cd90ed125d093619d8a1306120f7c554813f0ca62bac12d83cd0cfa0bb44ed8add0bfa18f413d90b115261ca439684370d5a0a042528a471dca0934574425b8676284c1ef8aa906620d4c1aa89db12d60b04523825b1c2e2ba212dc35512d604fc1a989db041a0cc418484bf049a0a347308add1e0615f412d42c187be2aa409f82f50e5a1ab410683091da217d421b8a930c7a39dc08082c1038e0a3456e433b86760d141e68aeb08120d0c4b5833b068a0f34575833d07be2aa43c2892f04da09846d884ef0b0d0d0e19d8343068a0f34575887910ee1a24574855314e60cec09e88e7068a0f3457583df155213c42d186ad0f5e0f4c3c2892f22522a4c27983671c2e1b9452345a387be2aa41e984a7086e161e8948a928aa70d0c0a1821b068a41a40e68e651cdd0cee2a9833b1eba2baa19dc4090aa60d2447389db07be2aa4726899b05c60cec16b8e1709b2291c25e8dd28aa7154c3448ae912d6173426c896b1dc62b4c70b8a470b0e19c449745878b520f7c55483d10a5e194c10485870e164314473455395d60d342a943df899a0f7a2a9caeb074a0bb2204c68915d10f7e72c8ae90aa61ea4574912b07b2291c2d683df14e6164c327867b0d020a3430586090c5a18fc56e84ab13b604f41988355211625ac7928a12879b19d431f82ec85fb0f4c8738e39081d093633085eb079a29cc12685cf0b8e25ac8668adc849b093455485eb0cc20f3453982fd0c9e10247ae896a8813)) (q (ReplayFast.packedGroup 6 0x72400081a51cf62e6475983b3006a07ec71e8bf28097078c1fc8b99034a0ddc5df837900962e0c37d83130b560722025c6f504ce1c841fc8b990096078c1bc8b8306022c6c0588aff06b23e7400d85d905be0a3c14a8f9b166d176615c85ab856e2d442bec18317d50d6611082311e5e0a445f0430186f22e0c37a83f9173206942cc861300860d64110812b1e5e3de41478291166e2f84040832b030a0c021acc04306f22e0c37a82670e420fe45cc804b03c61664309818517d60adc1ac82df17c20a3c14a8b3701020c0419444e1846209b2133c26707f30fe45df80b501760da458d8aff17c208cc7ec43f98b9e0db45f0426785ba2e64797822104ce2efc5fa80bd15fe0e6405b8b1a873301ec7ce43678c922ff217fc07b0121072e2e785af17c208840b4808a80172c6c05880870076002c17583f9030e05fc5a88bfb1706034c08b8b3706ce1b2437f81cb05fe2eba1b3c075203a2fd20e5c0290df2072c1b38bd083971b7430386130c1a14d42ff81e30572072c35b8109075e11ac1cc8ec917e50fe60688b6b01aa035c59b8b51006601146cb4367a0562f843bb8e3f17320a3c1138f2e8627078c15c81c885ff0bac06880870a6a14e402381d707b60c4c0308bd1177e365c0bf837517050bae5f582d18c0e164412acbfb0d0619dc05242538a6a14e4120824903b62eba0fec68922662b620d7c5590aae0092099c043008e0972052c47f035e04cc052833305d5029609581330662029430985330a7239340e1825304aa0b440fe42eb82660d840d781330662029417585910b320ce41b3836512922dfc5dd831304ba2ea40c082bb1699094e0d781330672094a12ac5990c2604cc1988301035e029412a874d0fee1fd425042558a6621a40fe41af85d6138409983310b2216641758255062615f449f825d0a66275405286130bfe04ac48485af07f22e540d7836712fa2dfc157889d1fb204c417f8afa87f30d8409942ff8112394477289b484ab04cc19880a505d616442cc857d127e095417f83f90be115f61758827105204cc19885990c2626b42508300826715f417581330cc2274435289e28afb0bac099857d13c9138627089e48afb0bac09984e18d32278a189c5350a7207d40eb41fd83fa011c2c8859906923a4c0fe4133826611fa0fec61303f90b4689d881a810300cc29c85370102036c013429b85ee0caa129c9030a66259c052853903861d3449d413385a20a6c1898323025604cc2c885970a6614d42b883f905b62fc44b98adb143624dc57280250b563ae431b85c104d21cac5e5877f0ee6094c2a485e9164a0e5c202841514f50b467f780a517ba17bc1684313862604ac2c585ff0cd624dc35284d9124d0c4e299812b014a14e40e18313172a04cc270857d179e1d341a48a0d04be2b6a2bec967035e240a270c79913450c4e16b831286af058c57c42ff8a6a14e40fc81d685370a6c17f8bde86270b6c4d142ff85fe2d3c0528bcd03060de45c042ff85fe02945e682eb0c2614cc29a85390bfe0ae45d581d71c6207e415584e117d10bfe05282d717990a6e14d82ff0256241444c8313111d0bfe17f89a5062a23c217fc31d062e226214dc5ff014a184c15585330a720a6c02c81bf025617ac440429b8c2604cc2cc829b05fe0d5c18586ba86af184c2cc813305360bfc17585350bfe02941558e310b2215f44a48a1d025616bc2ec8257030a095214dc29b06ae15f688a812b22090d5e052861322760d5c250894886af0294309913b0bfe0ab406d873f01020bac29a82ab1c6216442cc825704ba16bc095834914390a6e18e857c826714d417585390482076c0998357175a02943368bce826702942cc86130a6614d438e813305fe0c0c38f81c715a223943ba812b0462425c57389990c3a169c13b82d716ce2bec0af815705351dd6099871d0c26166417f85cf0e3e071c29a853315a20294496874d13320c8c3ba466d85b619b23bac535038e2b9c17582410d3219b23a6c2d7035e2e5238fc5350a720bac12081db026602945d4871f212e41f238fc71d048209b2099c5350a720bac12081db014a04cc5d48bad05ee05fc5d5836b16f504ce12082eb0a6a04cc0e3887309411c7612082eb0a6a1c7409981c710e6128405285990c260c0438f8bbb05722d2c0c18fbe8e3f184c2cc83010a6a071c052824504c224b484b899905ae2c640c28fbe8e3b14d429c82eb0482076c5d385350a720bac12081db014a0ddc5d4470b9f6a01546fe469b8c6e172419f871c8cdb2b944f181c712e50296052847e8cc3162c72b40a5814a35ac1758f688c67151c5ff451d8a3a2e122f6c4011ca50fe62f783f8877f17b41df83bd181117b67998c148a8f303c2a38bb28a3b2dec2a38b8e886b100c60d440987720efc5fb41b3973206cc5d743db8a6a14e47cf41fd894241c2099c82910ea071c40640a58a6614e405281fd0efa06fa052c70b0e3e02941ed83f902662fa21fcc53315ae14d4570855900490f6e05282010e16165c299858b0a6a17fc319869d0d4e10d42048abf025619b42ab82750a3a1d341fc8b0b11b2022451e40a585d618442c585ff014a0b8c23f866d05461192052c77d0e1617b483d837b05d614cc3ba887f15ae198423f813b0b32164476286070c22184c306858b0a6a17fc336866b0a423d8403380cb018e) (q (ReplayFast.packedGroup 6 0x210a082c001166e03ac04385970b16002c1fe8b1b17f22fec2c88bf5082e1c1c27f8407144103be30885ff08bd03ae02180808193245c0448a26818f000422a8b3680172fec0008b37026e031c5c1800b16d603245a8811701ae1b843ae80eb01dd03260638b8300162dac09b8001166e00cc02280d90e7e032403d8aff02a203bc5fa80c1024a3aac07540c980022cdc06c8033008a1cfc03980c7170604dc5fa8bfb0b22165c58d8417080e407445a86c908aa06643ac80eb17ed002e0638b83026e2fd45fd8001166e00cc06d845517ee049406480eb0eaa1b1436c800b008a161c082873e80172fdc0928001166e036c303861116a212047f38109108a0ad405180810015031e09b8bf517f6000459b86070b22165c30885350a6e04c40d18069018e04b458d841716d6101c1d3817b17e6121c5a8847314a504de5fa8bfb00022cdc28280ee8017002c57f412d80022cdc5fa8bfb006604f422a8bf7025a03ac3aa86c50db2035c5a8804501b204dc39f807b020b01cc80e8b1a81af035c15b8104826f00cc02280d90302365a096c001166e16642c5811b024e2d445e888d11fbe0a8c5cc8be1025a2bfc11e815d044e222a096c001166e04c406581a281df11545fb40eb97ea2fec0008b370776123415b80c901b22d42064cbfb00022cdc01985910b2e14d429b846b056e11b45a88bf3008a0eb432d873e814714e429b8031228101e60fa82510f0d012e1648afe8003000403c8b828003012c5e885350a7200045df804b06ee2f42000c001175e093c175407980960de45e8404b80f22efc38682eb00962ebc03c8bbf03c2072437b80a3007e0954015817f16d6060c0c28b511636045477d902480f3072437b804b175e028c12a8ea50056032458d807915fe01d40758b83026e0bac077904f01161c1c1108bf90b5e112c5cc824103be39440c18521224a2d445fb90630d9103be0ab817f16d503ae0648b1b00f22bfc03a81c90dee012c5d780a3007e09545fa8ea5005604740e581631732413c0ef86b70dde1b2404f841d033901e60648b1b0402072437b804b175e028c01f8255005616442cc85330a7217fc79680cd1732077c0758231223209ac5b5824104ba01e40778b83023a1adc364809c81df04dc0d18f2706923b9419640eb8a7214cc7968b99019208040258baf03921bdc36880eb0b22166430985ff17c20ac414b900504423e7403e8b6b01aa0564077811d022a2e0c5a8844b05660972064c1c90dee012c5d780a30da2010c0d38b99034a2e0c08e80c9006201ec39f80d105fe2f8414b816501dd03260258baf03921bdc05181a704aa06945c1811d0da23a9457f81630192088481740c99732077c064820104d63cac1208beb05560ad415d8b51025a31ba0d3c0430402072475285330a7200d47e081bf1e5a0a84147822115fe2f840b78f451e7604545b5858716a1069610081c90dee012c5d780a304aa2e640ef81a51e562fac015817d03022dac5a880d5022a0aec7b941a5975e2e640ef81a5026e080411081b1051e3fec17040a397ea14cc29c80c3016e02f45df8b1b15fe0bfc796839917c22e641109004809709545fa81f70f0e012c06180b7177e094458d404b81460f6c1658b51022a0b145f5804b005639ec36f82ad058d028e0fb8787048214cc29c82530dbe1b2c0d38bbf04a22c6c89280a315fe10042028f2d17e62e641e281eb17f9069e1ed82c517d614cc0f38b99034e0a841ad8be083931b6c0e4825384ce0f6a0e4c02b175e00fc12981c916a2045416682550d662fd406180c1177e2e0c1008ef084ab0ebc299853505a107260e48bbf025a094c63741c984aa2fac0e480bf05bd07265d781e104aa2fac5d7803f005614cc29a83010d660ebc0e48edd17f90c0608e82df83062e0a168cedd1d650b1e1b28bbe84ab0cc416842538c0e164412982c704aa2faa166c1e51fde2ff2129c2b50db6094a15bc46b0a6a14dc237847317ee44b45f942ad840214d429c81d704cf0b2c15a8253a00e2d42025c03f007a2ebc1658b508003000402582b50572094c5a8404b86b2012a129c18303022fac1298b1a80970b540e286070c263fbc1668bfd0a6614d44eb81af13a50006025826706b20ab41bc8b83019e04c400042ad824604645c18b510c0e16445fd867b014a19dc2be42ab807e2e647fe81a50d69099e16f804b0066078c01f85970b3214cc29c82b9056e2d445f5804501b21cfc2ec818b030e02145c18b1b16d63cb409182ad20263ff477d400197ea0b5430985330a7217fc133828f000202f405b8aff16363cb417f82aa85bf0b540e285330a6a0d6416f8b511e7e0ae41808bfd13a6156c4eb4301875e189216fc3af039218945fe42ad8166062c58d404b80960de45c141c9875e10241da868717e5012e16a81b30bb2012a0d9c6130bfe173c1568a8e80972cdc08f8ff103c6071401f8b99034a0a540e486fd0df61bdc39081b305be012c18086790ad62ff2133c1e3151e2e640d281c90df63ff401f8313166e047c02582670cf10c4e5478b9906f22e0c18981e3034a072437d872111a22d4408c835905bd0c4e14a831302622cda189c28f151e2e6414a8b37034a234407f8b5101a20ae408c83130e02040a1acc367060318941e5864b17ed099e1d786251d6500065fa81e3007e0b7c39087230df6) (ReplayFast.packedGroup 6 0x17fc1c88463026240d407f40d781ae289425f8a1e81af12f42638a648103165c00085910136105406b86070c22184c2ff84b1024203b422c845d08fa094c13583e701020b1c00085330a6e0e541e490290d921b343ac8731059a304424e84ff0096297a166c5330a6a11b428284f514aa295c2458559183102065ff8c0118061414025808084d71844303847d0c2617fc25885970b22026c20a82cd17fe30041358e1d20b90b3615b82c79812302c236849d14a10ade05b90290d9a1d3c82e903309fe3042129c6110c0e11f42cb8591013610545b88b6d16de2dcc23684ff0a46294a076c0010242165c2c8809b082a035c065803b0a6614dc1298259078e0e541f382b716da2dbc5948b73016e13fc1d98173085a2da43a587470e9e1be43629027005601cc0038e33012208841198b6516c2079c23480ed00a50ade15b8c03181602dc81486cd0e9e141c81942b782b62cec59c80b709fe0ecc159d057205109662ff861108c5094e30985ff0c0e184425880010196164422883f308fa0264095867b055a0292090c6130bfe181c30884b101962dd46028c0d04a62f9c12c8b410056056c60b845107e6046c60980991836048409582330462137c5d18bc909f6079c2f2843084b32dd46028c0d076602dc30985ff0c0e184425885970b22026c20a80d708b211746098c170a1a09ac366874f085a0f9c12c426b816e3cd212ccc17181a304c28685230101094e0ac81611682117460b40d78a6a002e2008e530015020e04d80010b22165c29a808301ae105c729800b0c0e094c11386110a6a00042c885970136105c7298487020e12a4701812b006e09ac1558259056619ec05242598c0e089c30884871c0604ac5a08c0502e62f9c88c817f1792026c2c885990a6a2fbc12c8247221a12fc4a842b38a6a000472986070c22121c2cb84a9055b1a2474742ab982e300c2398b5884d716442cb809b082e184425486071066294452d84bf167e305c6058b590f1e1b7c0bf84a10d961a0c5f689f120c20d0405242538002165c299858b0a6e094c2e6826787f60e5212ac0a50c0e184429a8e53090e297427486be84a7026c00085910b2e14d420b8e5304a6002e0058c0d080a3012129c00108a214d472986110c0e11f40bd8251047a181c2c8867b014a1a3452c423d8966294c330823c84a309445ad423d94b60c7411e425184a211b42378b5284a330042398b56847b14cc29a8a5514ae296c2d3861d0cca1eac3bc853d0aae15640bb40d78106026c00086070b22165c3088535171a105c5c38e53016e101c5c280d708a22e247ea847d08da14ac52941078a6614dc03e83f31de61dc206bc5351ca62e145958b87171a165c30884a9171605c40b984ff15ee2e0488c80d7044e2d1c23990a30a6a394c7258b85165618442ff8463092a041a113c045044d035e303861101ae20dc243822781c2028a0e5c02b0a6614e436986b701e607740f3828f03822de2083c53514ae14cc52a80d3022a14dc1ca83e714b2072c2ac86d50dbe2e3c07981070dca0b645bf41cb970e14cc29a8739000610bc0ee85770b45046e30885330a6e17fc1e486e6818f2e3c5c48b871faa072a041c001018e020a077cc1916b2191c2388a8a8107036c22e84590076026c2c885970c2214cc29a85371826305c5c684a9181a105c28683bb016e394c602840501060e547d983c91612306c01483ed02ea10b45f3874b2056416c5ed40838262390406d85970b160fec041870b029a05fc84a40c78002031c2cb845d0136164429a84171ca6002c22c86110c0e14d4729847d01b600dc299858b0a6e3044601846d14aa295c419873f01060e541e48c190ab22962063c0db0c0e16442cb8611096612a40638fb500fa012419d814d0822002c7358833106a13bc05240d78c0e164429a85390d7e299c052868320aa0d4c0bf895303b626e40e38b7a818f165c30884b30952000422c809b0b22162c29a841707f6394c005804b010213f427f8c088103288425e8a5e809712cc291400b880e102c5ff40018c0e16442cb86110b16000459b800b018e2fe406b804b163602045b580db17f612a424a8e5717ea0fd420b867b080e3ecc05287071d1e287c25f88a28103031c5fc8bfb093a18442cb813d095e012c58d85910b1617fc5fa84170cd6101c27b8a630d0a2992025cbfb01de031c2c5859707ea010c0008b3701022dac5fc815f009503be0638bf90086000459b808116d612742c5859707ea184425782c90e0e229206bc0ef018f031c5c182eb0306089c5b5800b018e2e0c2908bf717ea0eec30385910cf602945fd84fb16a20adc08d80d70dc21d743478490844f031c5c1817f05d5072e32385e102ed031e06381970a56002a0e4c6070c2201140248482834b3c8c4c741999e7206940cc41b18a6614d47fa41a78a2a05ac45341a5897212f451d41999e72235c25a88ae826f233426088a48213130c2628a34820b162c7d8400b8b2e18445fd800b17f212a40828b6b093a042457f815f0a02231a084c00b0b2e162c08483f5059104b653e88c1098a2a0a084c5910b2e105c58d8bfb0212101c5fa410997f6002c5fc810516d612742cb86110952297c27f8bf4820b165c308800b09522fec0008b370c0e164406d80eb020a2bfc7da807d008a012419d814d16a2106c73582b714ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4303867b014a19842cb86110a6614dc89584d7072a0f0423e80ee81fb14cc29b83c90ce501960fe85230c22165c25480650b1617fc33585330a6e08f41e4839501fa068a11ec6070b22165c3088099030219ec0938487014a03be20880ee80d7302c60c806b182107f61e38d6b08a2116411180370b22165c30885330b1614d41fd84a901da3fbc58f8b250aa617840128ff3092a331c0fe40fd8b2e162c7c940ed8a7214dc07e40a38002028c7f7845108b2088c01b85970b1603b41fd41fd8c0e164433d80a5055a2c8a076c5390a6e03b407ec04300f6009c3088613030205f407440a39fde000404c85910146181c2cb861101fa049c208847d025a01b472888bb11c63f0a0d6cff3049504b630385910cf602942998537072a35ac26880ee824f181c30885350f5a060424040fd8c0e164433d80a50b2e14cc29b852301fa1044090c3c10ce503f633080a3117a1a1445f40ef8a6614d40fe86891d1e304c60d8647035e2b8a076c8e31649028e7f785350802394c4718c0f086a301a04ccb2516422c7c035c5e10c8e0092005c06b0a6a002c0004081981e1014603406b80d6020404d80010b22165c29a80fd0b2e164404d84150a66000404c83c90a6a15dc04d85910b32080c0fc8bc11762095c12288908133026c2c885970242105460385330a6a028a040c06b013600042c885970a6614d41cb8081170e026420a8c0f014722e409388b6814304548894099872e026405885330a6e0f241ca809b0b22165c20a8b0307e601943e29019040607e40768bc3048a2eca04cc3970136026405180a100ea03b2050c09b072e028c04c85330a6e0f241ca83e701421b1c752808d01db14cc29b83c9072a16442cb8599082a2c0c1f987c500ca2244076901881470f243124099879209042fb8bb3048a18945e1408385960f6a040c06b0b2e0e5c2c8809b082a0204041800117161144299853701320f241ca84d71faa22d204cc535117214cc45b8127171d020e0408597072e164404d841500d600040418099072e181c2c885970c2212a460b88b3014604b44588487092a22d427280ee825b165c30884a91166305c3038591055613bc077c0a503061a0a051cc17072e181c3088c1108fa11b445840998196181c2c883f3013204ac45f867b014a1a1445e4083800201ac0408597072e164404d84150106028c22886070c2211f40bd812c814714d445c8533116e165c2c5853707f60e541e481271831020e2cb83970b22026c20a80010f8a00dc2c58d970146020c1fd8222810700041cb85970b22026c20a87c5006e365c05186070c2217fc309808301a202dc01d845101de12c423e8c13116622c427780a50bea1a0a077c00108a2222429988b7072e181c308853908fa22c42368b41204607740d681bf1745028e1cb86070c22116406c823c8107165c2c8841501dd02061cb83b300d6000404180810145088e30885330a6e17fc2df8394810312cc2cb83970b22026c20a80010a66162c29a8537116e22e404083fb072a228c1e483ed1616049e2ab88ba810300042598597072e164404d8415076602dc01d86110196096425788b30446049c25984b70101049e03287c5072240640ee83e70f8614d445c8533116e10b43a586b7024e2ca408f8b67117a1b942ac8b76824f11640938b708447228c04c84bb025622fa093c0cb006e0f9c1c8842d20321d2c0ee86f90d6e418c0938b4516ce23447ef878d1c860a3c1518b6116ca2d8c5b482231e5d09662cb83970b22026c20a8e0301df04ac07788be847b120c096c251116103be45e86951175028e2cb85910136105405b803b0a6614d45af80ef044e2d1c45b88b90f8a3ed40518b2b01a2045409683c7200207742ae8575171d04b6259825881df12cc05b85970a66162c29b83fb15ee0e5403a83ed011a0f1c3618b890e9e143421640838a26020a076c1f904ad020e2cb83970b22026c20a8083096618442cb813d095e03b445f8661116903b625d88b281070ecc05b82b28103162c2ff866b117d01ae00085970c22020c0358b5f01022e1c0778b8b095e056c595845901da0f9c07f8b85056e2e3207fc09b024103b65c3809b0b22165c2998537072a01a41e08099082a2e1409580ec81df114422e811b018d02065af8af70d5e057c22e8b8a80d7020c000808100d61174000809b00d60484077823d0b2e164420a812d000211441338157160a2c0c07f8b0884cf00042288b3b16822cf407fc40501fd094e5828b031612141435f423d82421144303861108f904b65808157167104862c885970a6a03f2077c00100d62dbc04d8b6d080a03ba07fc46d0a0a08f2077cb6d0b2e00042c8841516de11445b886070c2203bc23e8b7508da08f2077c50516e901ae04d80370a6a03fc729806b00b60ebc1e483c70b9a365c06880d9025a13ec2c5859707f617fc335812101de057c5798b01160a04c62388990825b184430384830b16165c1fd84af0bfe19ac09080ef02be06645798b01160a11c409640ef8c22181c2418c0301de3042090c6110b2e12bc5b68b6f16e603b620280d680d7165c299858b0a6e099a032c0370c2214cc29b806d00d6015c032813901da0e5207fc5970b22026c20d85970a66162c29b83c104cd020604d80010b22165c29a808101fb105c729408181060202076c0fd0c22) (ReplayFast.packedGroup 6 0x1ac000845d0016069412580c10226135c1648b0280db14cc29a802b167a193403641af800201ac090811b0a6614d401d81b10c9a219c0d7887083632c1459083f305910696035800b00021acc02986d10eba413459e8b050832041c5b84121834a07bc0f881eb177604845ca41a597ba07b40f48bcb174a048622e81b2823703e400580b90052072c000806b077e14d429c8121182a2f740c0845d02362d0c1af8fc905ba2fc407b824f0daa448c5dc4181801600040b1845d16850486035800b000204840c0816308ba2cca0c0c12117ae03e400580b90052072c1df8fdd0235048607c800b0396000403583bf0302048422e8b3c8243002c05c8029000214cc29b864d0496048422e8e9d00822ce20c0c00b02c6238a08dc7d91d3903e67d7800a80db21bc0d7886280d701ac00581970b2e162c1fd80f900da304458283ed0a5a069a036c00b01f2030400085330a6e162c035859707f60e541e083c9075e01bc03682231fae049408d848d0eae1d6c3b58739030206940d8816b02aa05b45808af515fa010472082a704a506c65838c03005205440b4804116e62f9473d902b03e22f620d2c739018206c40d2802907da300c0208e7b03e207ac5ec8fdf174106962998539160201040d28252836314cc29a88ab1152155c21941818016030400085330a6e162c2cb83fb072a0f241d7805b006e3edc60c81f7207d046e005812501f2000429985370b1601ac2cb83fb072a0f041e483af00de016c1118fd7006e14d408d8fb71832301c0fb88ab07361bca08dc58b0b2e0fec08d81f103d604b40c08bd902d60fb40d888ac830314d429c8fdf17222e6c0eb847105962d22096caf91fbe2bea08dc58b0b2e0fec08d85330a7204b40148181034b3f7c0e082a715f60dac57e411b8082300c580811b02d61f62096c12501823f5c093ce7b0eb6412a08dcc03160205ac1f681b081f3000429985370b1601ac2cb83fb072a0f041e483af0446002c7eb8c091606303c5ff8125005202e402080f901d63e9a07cc1f103d62f547ef8b9c81d711b4606406b8016000401b806b015e030405f811318162f0c021807b0e7e02445f1816d01d603b64718c0e81d7046c10180f91cf901ae30885ff00d6118a051c0a316e6053c59f40a382aa059c59440819816059c59d406b9fde002c2c8859700d603ac1138fb5009207247f2841507ce028c0768b250192020441940ed8092089c12883bf1fae03b4093812d0e9e1d742198c0917fe2d54238848c825b00e4299812d0ab215943da8052825b00e4299853510be1edc2b68052824f14cc29a85670abe217a076c049044e09441df8fd701da1d3c3ae849318122c846008405085903b62cb8591009210540238039044e09441df8fd70a6a03b47e880530f661ee43db823d0c6503b611382510a6614e479691191722099c029816d005a2e5a051c1c90092011c29985350fa21f343e38bb50c6603242ac85570f3901ae7f7800b1fae028c7ef80ed11a209640058ab3077e3f5c0cb8001006e3f34035853516e22d845a2802d03d600f47d3846b08e21eb45b640ed8146002c15180ed055605540a98be481db3fbc7f080a31fbe3fbc0058fd7032e14cc29a80ed0a4a233a076c001077e002c01b85390a6e30540768125008a0364096802700f62c92051c0011fde0efc0058fd7006e14cc29a85390a6e072c051825911c6011406c8b77004e01ec5928127025a09047968bcb03e6160a051c00b1fde028c035c15500d5028e0d2800b03963fbc1df8fd716ee2dc45b78b7316ce028c0b681f1004a2da42f282a716ca2d84048802d00f62c4401d86b92099069600581cb1fde0efc7eb85330a72234412c81a504d6070c11982ab96e605b45b4425984b23f82135c00b03963fbc1df8fd70a6614e40d2815502a6070c1198be484b3238c076c00b000214d45ae80ed151211ac3d641a58016065c00080371f9a0964133815516e22d840d28b4484cf30445d081a516b1096605181551fed095e24e8c0c84ab0eec2168e970919094e0c08b0b160a2c1c57c81250a2207ac7d34251824a045c5ab423d8bca2c5c2028bc083fb010401f8bb083ef303c1f68b0a839704940918bd6830300b40148af8825b00ec00580010a6a049c0ce82410dd61bc43628f350802394c0958e7b005a2e748148b9a825707743c38b90824f3e8480941138182402a07ecb0d16722cec078c4050de503be015802d165903b65bb8c0f16ba42ac064cc152022301a063c5330a6a290c5228567147d028e5b88b770c9a2d9a04cc0570345019602180370b2e14cc2c58537078e114409d83950c9e0fea005c00b000201945898fef01322e1c02180370b2e162c29c8537171e031c2f08459078e1144595822317160fec28980c500f6009c06880a316fa446c5bf86490049028e1f38b87171e0ef429a80c308661d2c36980f11e8e044c08f8b4700e22dfc34381f70a3a238204ccb87008600dc2cb858b0a7214dc7f78b8f018e0ef42f0845908a22cac1118b8b07f6056c0b983e70a2601ec5af8b81004e161c88c80d1168e2df408a80c3007a072c76640658002028c0778fef00ca07f404c845d006e181c2c885970c22184c2ff867b024e11f420880a5025a0e440c0817d01da09442588253047a09540958c0d1826146406440ef800201940fe85910002)) (q (ReplayFast.packedGroup 6 0x301c343804e80f3000c035800108a21164005808101d901ae000800300160f1c0cb8c3c80a700e400580c1017e2f0a028c00b007200040018459166100e6000800308a2116411185970b1600e41fd404f9836140c5ae404d8a2e002a01cc0390002000c228800b009a14542848c16809b002c000803900d6000a01cc03922320004026800308a2116411183e70016013c0608c0b16762dbc20c86d70eda095c264404f80724464000804d0006114422c822307ce002c0278b3b1652014c58680790d9a1b143a786eb033a014421680ff080a2ce203cc0010006116429a90291e6a17b459c40538a7214cc7968001000611640278b2d167600e488c80ef009a0f1c00580370c22184c021807b00f2446c39f8b2f166603a401f81df02461a1c59c83b31ee9013e000804d001600dc027804300f61cfc0689014809f00e488c80cd0a7214cc7968001009a000c1e3800b006e013c3cb808d00a6020c5a285390a663cb4000800308b2033401b83c70f2e00e488c8feb16de184c2ff82af0b22165c29a812f0d0e01c420a820303ea2d8c5b68b77080a260a041c0d52029014e005811d0002000c1e38b1916222c7c58a8b0f03d21a1c58e804107660692027c00b023a01140248083222e0004001845108b2088c1f3800b16a62c3c1d980f08073033429c85331e5a00040268003078e116400580370b22165c30985ff0562013c029911b0f2e044c0228049082a00e4041808d16a62c3c5a48b4f080a0a5c408408da22e002a041c00b022600040018451181640f45aa40398b2e16440248415008e00e4022800b02260474000800308b217fc30982b108a214d434b8083173a2f8c5aa8297131620541cd8810810700040018451001614541d98ba116b22edc0ef80a080db0ecc73d406b88a2145c60540538d56002a027c0010006116406683c7001600dc59a804f008a1e5c029404f801600040018459166a2c9c027805386d62cca027c00b022e000400184591676114459f8515019a013411183e7078e00dc88d879700922ce41d980fc809b0004001845108b2002c7e5804d2232013c59f816d1669013e000800308a2002c0b3816517c90136000800308a21164051800a80073fbc00585330a72000c046804d182a014c0f781eb178a3cb4063404d811a000c0ee806d000201ac1df800b0b221664299858b0a6a14e429b804d03d6013c1f98395078203241ed82c503aa020c0758fc1037e3cb4150821081d72cb45ce8b491736146c0698130819314cc29c8fd11e5a2e42027c00b011a000c02681eb00da07740f7804f018f238c7e985cf06ae2cb2027c5990a66162c29c8b9304763f02026c08d0006013c02681dd00da01ac00585330a723f6c5a180c71f8206fc14782a104422fa40b280c916163d14376819c819302345a1800b00d601b40018fdb018e3f041508be90a6614e4796836f1795031e026800b00022e440958ba507b609040f382b505962f2c5ae8079200e2c9436f823f0d962ddc892810716150236000845d00d5014e60a81eb173d000e000806b08ba000c59e800b200601b40298181000201ac60480c1077e06945b8808d020e2c12046c0030016400c59e8c090182014c0158c1518023d4437780f902c60672029c0f90016000403580031812030403682d5077e14cc29a85371ca60f04200839508ba135c1f383f320062cf42168b05025a058c3a587c90d6d000e00581971faa01b41df811b0192002c00183e700a602340c0812505aa04b4093408d80d600041df806d023614dc299800307ce1174029808d072a01a40c080c90016049408382c9012601cc063802b034a1adc5b68b110d92409a063c12516722ca45869029035e1b22046c181001604940758b3b00563e9a029c00b02260b247fc4003800201ac005812100d600041df80c90236000c029808d08ba2ce2046c45d1676100c5a0405380d600041df806d0192046c0c0800b024a00ac35980531d4a1b443a7808d03620fcc7d38e9d01d610cc2af80c683634114581408d8016058c2d6808c825b00ac0168029025a2bc20c0c1fd01063f8a001c00b024a000c0c080eb085a1d2c0d7c759209503ae0758bfe834b053c0d941818002002c090c0af02263fe403d87708007049424687550afe000c06080bf02262ffc5e1839f00f2151a001c48d0eb609540018bfe82370004035800b0a6614d429b8e5307821eb4200839508d611741f383f309ae03e47fc8125091a09543ae8b03167600a40b187c900a503260058125000214cc29a8537181e3f6c06080c91ca60f043d68401072a11ac1f382548193002c092806b1fb603245858181181e03041df8c07008200a482440c9980e0104005800100d6303c0608fdb024a0efc22e8b4300560322036c00100d60efc00585330a6e072c090811b00da30546078b0b1fb6030422e83f316860e5401583c1180e0104064cfa70d660324368822708322dda036c00100d6048408d800b03960efc299853708ba01b45eb8bd515f62ccc28d80c107e600ac1ca83c117a601047d386b308e21b445a68419044e2d9a036c00100d6117403681210236002c0e583bf035e01ac000845d001606c46048b3d160a030408381a50d66403c3688418836301ac000845d0016065c32681b10a363f3c58183f3020e0b247de900f022606ce06a90008363) (q (ReplayFast.packedGroup 6 0x78c0f881ed1b0d0a5e0f281f11a750a5669e81e31ab10a4e48a8a4513661e244a64291819205a43c9424582b2057461140c99d7e0322001c24500050a2e205800884d70ecc201800881171b0404542578816095a133c4371db6439a12dc62b0a6a190c7c342598c560a7212bc0b10011095620f873c835b1d943b487270e123a2c1f882290bba06b2073c04703f201c200ec0e70c2e00740a642538852107445d425191a6229c20f88b480bf017c7898a0680bf017c4f5842313cd093e12785e70bc634d2127cd230bc2349a096c30f025904ce2c78589026509361268de30a16356a126c5070a3e357a096c20b0b6204b2123c3391b11090e49586a3125108160ff8205020d09063d88462847f125412541038966066451783e70206131c0a4400784d209844a540058eca1da474581ac800707847b186c9013a00140038002847b044c23f423b869a3bd211ac3d1097a127a113c62308c908960eb83868447175c73442118c6a0e6c2e384ed07a610dc3a0840c829306640848aa0801b00340a441fd801a111a0fbc00d221d07ce0068e9e83cf003473241df801a0f5a0ebc00d087d0756006873e83a700347214027801a009a038c00d00e104860e981211b820fac6da412187de04820e9cc5d18b60fa462c4177823205da0d2c5c5034901b6020806c834f0fb40d341cb89da0bf2016c02d1d41072631882be8387194c85f4109897204220e0c5930705029e1ea80a680170ec40054037878600da0dfc34d04b506ce26d8c48836318ac77441af8c560ac20d6c655213d06962d285fa833718dc83541978b8610920c0c61b1e1505de017838a8263011c80640d386663be2036c0c100d9002608a80d308e600247e3412b8d26214a093c4711959046e68584051a1d041e31582ae81fb09f407e4103833212b446340fd8c8a3c32008c01111da2abc25e8a4c8023004426384bb119500263658733013e00241ce40f180d2019c2bc40c78156176c1a48ee081470edc1de8df0811b091c1228d9080c7325c6478243194d007e00f802302990186268814c80bf10a420f89f280bb3be439784a4806f11e47d180230751004645684bf14650036007800d002221ea01ac209061e08a43588e5a802300343518884801f1a74176400d820601740308273001a049c0818035001e0f7c0958d7d011a0042018c6a70c3d004640986a7102d003e0068031006a08d409387e90d4a1fc2006c011024e017c02e80f10346040c1938eb1064600c4007800d0ff220bc3f187c1033609840cb8c43029a0224083882a802304c4146801101460184031857680670ccc2c04011826203c419381770646003c00680fd029a436c09880f102060c9c7588011024e017c02e81a30c56028c0198031006e018403182e720ee1854232849b1f120cc40638cf1032e0f7c71d87ec818f040c3dd87cb0f7e1f3c38787d28023040c00880610cfa42940e982c5018d03fe33585bb065103e6106824c81e303fc334810300ba018413980f10262049c018803501f20ca411c85950cf503fe09380fe81e3018402f82e90262040c00880f10c7e3c4414283470ba2224a078c12700be01740d18103064a3ac403082e90146197c0188035006e018c0c0857701e206940d68d3f1a7231146a882250a76046a0d6c06100be0ba408183251d62049c02e81a300c6028c0c0857701e206941bd8033006200d401b8cd718a6366c6bd81630a761f2a0d2cd5906f636920cbc0330062344a0c0c28d026105de081820d04161f7a07fc62301fd013e0278dd1052e33a2098c113024e216c3528886824f049c095c0a310ca028c3518860824f028c081805f00ba01840318127100e1ef42bd812b1c2e1fea095c1031006159c089880b0f52200401884bd1cae13642dd8c7501121f7a093c1270a5e13ec0bb85a10b8a044c44387a9109a194c3eb8e171cae408441885bb06060f447cc87f0824f040c02e806104e6049c1328261025504b6329906e82571e843f6412789b2028c089806100c615ec351887f0fa6049c2ac828d10d5049e019803118be33840b88dc882271a3c08941258526334a090c3ed1b65013e148804e82371fcc05187ea814300f405041078b7200c401b83d909aa0ff2081c1070206044e3488024820f1a3c08140ff80be00cc01b806301fd040e7ae88870d4621fa07fc4611efe119a07ec43d006600dc31180fc81f3017c019803700c617f407c40fd89a6119a07cc6090c7a126c232408d811a0aa2078c0f110320b5c41240f185b60b7440740ef8c2a119a076c5fd0c12119a075cccb2182346a064cc29198a054465c40c784fa44ea051c6210b650236315827d21d5020602380430b36164c12e40798092010c209406ba09e10143a4406587820dfa029c143051641c2028c44f08b6185a027c29519dd01362448522807314840d1400b86fa0e72001d0b90205000600580390002000c228804d06f62f1a026c04d009e00e47dd800a809f162c01c806b00a60004001845108b2088c2cb83fb0016014408e802b07ce14d403c8065009e0ef40d688e3092a059c3d6860503023a6a027c0510002000c228800b1832013c0b3804107660202032c039000600042c885990a6a14e40ee8fd100ca075c85681d48103002c028811d034a02845bb822716b9013e0288001000611441e3800b1832) (ReplayFast.packedGroup 6 0xace15c8d4c807f1a74132803e855b0de40ebc36f02a2053c613415d833217842f3815d210e0e0a090c2b30559045e09082ca805b31f46488c8b022e00b20dbc2ff036e075a16ac16d048702e40b181e484570f2c2bc8735035201640fc81ab03ad05d60b88175045633ba036c06d20920b54121438f9a6a31fc2028d3083ff0f2c2bc81ff11290dfe0b9813702b6345a115c5e119d504a62de822b0b3902360b6824f011a053c09442d18f2a03ac0aa816b184105be67a85e719bd05761bf815d197e05bc620415d82b20574168422d865a0cac1169047020d0ade2c490fe853b0adc14e41199b82046405a8caa80d717842f3851f1b6e36fc0358c9a86e71a9c72742cb8d3a1a8c5264203819a080a15cc37306da34fa08cc1191b8107b608482a280831a7402040bf8cb20b8c31f80bf0d0502e605c85e303d9042608482b8857f0b341658157057d0e2e02d805709350ace08480ea83cb0acc2f181e4870f1a8c00842ad8d3a23b435088d682073db408182a28243179c09042a3855a0a8a035c3eb00d50df61189080855b179c15642b581aa1a9c80a42ad8bc23722151cdc10bc6381a122c8fb055a12d41514129856617940f240eb848a03aa046c24f02da0ad40a785e319ed018e0468063025236ba15acd2319ba053c6a2419999ea31c40ab8d3282db38ec15a41038212040a09bc16702da055465c4103833204dc081437586fa0e1c0b68374870f310c0ba8d4686fb36ac6a0816b18a905a61c3837d184a05a466c43879a82310c0b78cc0865f175c197832d0c560d348748e370b3644ba071c12f0222126c0718240870731746d5815d1a4904666868dd91b2a32ac001c11900050df60b1816518a90946128819c86d737a46978de709ee32920bbcdf51a22376c0bb8dfe864f0c9c67c816318e90c5e18b837d02d6059c612412386d6048a1bfcd2f19de055c636437d98ba058c66f437582d231721b8c2f706590ae60cc8137118d05261568121114904a61248d84821304240a484c7097e28ba062c6130c22031208fc1591a35036606c812880070ae4001403d807a047a16ac06d05aa4122148cce502c6318a12cc12f01c102ee12c80ba848b1e5465d81511861032614880c9048a434465a436f9872058c65b436ba11231b40b18cee80df01bc7b543698b1216542c8825904710a7e14f805086cf16dc29f429f853e037214bcfff17162e040b08b5e811b0234031419d852e067218bcd47062e33021afcd351bca0584703435d86ba0d7c636816d18e90d7e0b4816b1bcd0d766288d6102ea35e2180c30106ba05940b68cf886bb379c0b38cee8603358466781731af1075e0eb830086b70d7c1ad835d184605d4665435f86be05a40b2816d18610d7e635816702d630a21aec173213231321adcc4721323312129c34d0325048e6b08ccf02de3142061c1230185094612882530846228a1acc8db11bd0d5e1e183aa81bb04d406e43479e363d3c24d434185ae26f219dc4a90676007c1ca433b8b7a0fea193c16702d630d218bc17118850c4e0b88c5086170c2c1ae83751ac90c2e6d8835f1a910aae13482aa8603189c1c7802685ff189c7bb42fd8b1a42ea175cceb1bc237946838de3194231a412bc3b504ad0ba66d98dc11b7232546e18c5b08163d02112c225004d0b561dc83b51bdd0b0e8418dca842335c4643840b1ad90496020897f06160e92027c211009e04946bf4211862e0106898908d159d00fe4ab895b12d208444b0403b808200fc01d8c8c83ab08b413641a9879639e2017ced507960b82014c02b005e00a461640bb837a06a416a40b3816602ea051c1d50146090e6fd83b11be5047e02082428187047c6588119198502fe22d844f058502ce05f80b2817702cc06180bb189501d61ba826900e9030620983c30181028e1d980a283ab15a42b78561159903be30180ee818b03a40ea40ad818a01ec0564297852e37341b78d9e85c315e42b881ff0a8906766a28d5306d2356a060c5d7082e104c1ee83a880db03040ce86ef0de21adc03680a283e300f40f842df8816375a16cc47300150ade05f82b6853b0a7415b4123823a048a14ec0c30539080e101828685ab14e430b429786d60dd46d441f1808200fc67e41eb808e07d403841e983d233a40f58cd083d307a40f88cd283c735a40f182950d65047e08f811d022a33ea14ac2970529028666e8dc51b66367c0508cfe85a330bc2f08c34859b312c2f08c50814307c40504009883e109c6808dbb0012371a05ecc950bc2326a05ccc5f0bc2316a059c0b30172030462d40b3988602f46a240b1816602c405e80b7183902c662580b1190d02ce05c80c10166307a165cd1f0bc23462163cc870bc23222162c6a701ed0afe66485e1199d048e091811719650ade79b8c8319290ad66a285e11a950ace67085e119b90ac60fd8201020d0abe353869d10b10ab6134826511f10aae13288fe8553162429f42058c56081471b85788547001c13288f480eb33946318c9f00ea3412150c3711a990a7605a8c86850f15e41a88070848700ec63c40f7823a0a1c07b40ada0aa02b2045c269048501d603a808a83df09a413287e081430ee405040e181c204420f6c5e718e507962f38cf680171014814873b0015078e01f803b190107860f181e503de07846c541e583c636040f28da483c7)))) (q (q (ReplayFast.packedGroup 6 0x18c1294073809e00247ae80110cb206340218fa900f603142eb83d502523f62027c01100e6004403880cb027200247ae828d1c2e01dc0bf867f0bfa182c30480ed03fe09041c9808322321c6413981eb04020ac48908041009e376c1b68de6809f01040428cef19aa33cc63b8663009e092449c408582e6377c1b08dd0810701dc0bf867f001203b41c9828d20720d5c0ff80111c2e13440388f5d091207940208083007f00fc6e240838bce395405e8dbf1a0602dc13540778012385c00880711eba0a3433a81ff1d0e019c1368231007b4484020835f06d600f40b08173197d019e0359120807b17841b58cf902b234da004c011059201dc228800921b63d74008828d04a60634060807d1e8641b41ab8067015e3d9406680f121221e847d2803d03b213ec26681e502da030c05181e1029a00ac73d806d01a21b540b280f31d7a353203bc0110592004400480d51e86063203ac2a1056500260088071001201ce2908f5280e33d740c28063a0723ea2004c011019604e414680c106ae018c0388497040615c438180e71e863a0c38a838702de04642f382cb0856002464b4071851a03041ab80110196018c7a18f270e2a1e84890806b06fa08bc17f804105160d7a035c1e50546056c12740639ea600460318f5d051a00440ff8071068e385c74384d7051a4484020806a80e30a3400881ff00c60b5470b912080d70c9c6bc8313199d018e7ae828d002207fc07a8f5b07ee3dc433d8681078e17f4305834d1eb23b940d0836f04e609b415881fb06563e5a017c5e10bce395427b8c9a8053127472a8e08802300a486d8f5d051a004407a802f00c63b4c26c818900de3db41a380c105aa411c1284063802200a407a828d00c60f2c5368703224205a42f3819c80c7004401480f508a23d74146806304da3e9489080410245018e00880f5028100be014801101ea3d7414680c900c613647b683470d4e00ba031c029002203d40649120805f02cc0b681e50106093a008c029203e01c40358029203e08ec7ae828d02fe05f433f86810bfa18240768593048212a47ac81a1003e0e54017857914da07e4351869d0022018c4b8402f8b1200bc38b854080d700a480f828d207601ac0788f5d22420e1c0ae406b8052407c146806b207200b4038406b8052407c035807186b64482035c029203e436c09c806b00e218540cc40719ae63b7c0d7406b9eba0a341ab80292076407c11d806b030a060c017826d019e09cc0fd82ff05164484175812506bd01ae09c8029203e3d7433f86810f3e17f430485890b2a09047ac81a100e200bc7ab826c805f02e41518175224100a614680290f4e40e42fe860b0c120d34017807300d60624060407388a20f2c1708205065501ae0148f3d005e0a3481c802d069a1e9c30590db1eba01ac147807309b20d1c05982b880e70a3c26f822d09f602cc0f282d501ee05b2035c029005e0a3481c802d069a3d7403584d9068e0ca405c81e5049e05b4110811d0d4e037a035c02903c640e2017c0290bae0a343d380ed0f5a0f8430485fd048240e4016860b21b614a4060841107163db407181890b1a0e041ee80e90cd606dc197402d830a0302014cf5d051a01dc06b802f051e00a426c8f6d068e02cc0b681e505aa0b12014d121010a035c03b80ef21b60964229802f00d601d41968221051a15c414783571eba0b540ea8737045a37b41418189005213341a34029816207c42b882d5014600a426f849918de030c0a6808f00e60a440f883830bc200b404f86c90d6e07a40b1837918cd01d614685711eba0d346f6814080d73d74146862906e2063c3408069055100be04280d708a6436c12c80ef00ee0a341ab8f5d05c608ac26c802f1eca3db41a380a3031e02cc0b680b90312090c0358075014108ae7ae828d0536063c6f680f1028305b4121912081af01dc06b408581de01dc16680850456050412b84cd0061095e146832d0c5215c486d84df0932448404682bf18de0ab2116c2b1045908ae7ae828d09b23db41a3824f011a02cc0b682b503c90506166832a810b01dc16680ef01da40ec33d8589024218ac3358084824303fc311832a81df01dc22880d78a5200c206ac5291ec90216294812080ef01dc07a80ed0cfe05fc03b80f501da19ec2c985950b1219fc0c280ef051a0d5c81d80d50c56119c3358085088208ac06b40f58a423e2a06ac0ed0cfe19ec1a685890d7a0caa03bc451078e113422b8f5904ae09fc03b817f0cfe1a0430585890b260814335832d03760cea03bc27f051e13ec7ae828d05f6197c74190ed0ae209b405c81e50546093c0b8807701aa0d6407a86cf0dae1b8c3b68141099612741f68e0885f70a3432c832d033229b4102860b06d219ea0ccc4ab01af448406b83870331035e1c185e101ae34dc63a815719f109fe7ae827f06460c84102826d06dd095e09c828d06ae436c07f834d090a0b34340860b01c20bec0a181470b1219ac0a5817d04560a2c1c38d0d195631c467a8df71c0a095c703428b870e0b2c21584270bc2382c6ff8cf9195e0a2c6884383883e0b2a1b7c0b903ca0a8c0b8912081ff03fc19542cd869a1214340860b1e1d0b1e34e87dc85230de414842b982da093c1b981e4852b29c41e98aa683c70d34195408f81620b346b3829503c619e475286c5058e4104047841f0421) (ReplayFast.packedGroup 6 0xe2c0388009012207dc54e8a85069a3d94037824b1f1619f47b6809504ea436c12c89cd208e0b6c014809f09da43c4534409f939a2aec4b181d9048d02563118325042a425433885bb1c8a087411b84510379022e0eb808a810b10dc02e407d80e200241258a0700fa0d4c1aa89cd12c6021416d803321b101f604880710012122433e8e59207201f2049c27d05a5024603880090621023e16d803280e3092c3518070811b0cac00d408b998631140ab8d14810b0c2450340839946373c6848dad1b1e000e05a800280fb29a45428a9d09da01f203fca9d097a28da03ec8d3150a2a745348abb0c6a0e6c13384bf097a2b0c70b8a3680f713cc280850f0a2e35da03bcfd9012e01fc20b4073804a285c12f89de80e31a3c562406d80da333462781571a3901b60368cbd02a230ca036c163029e30fa035c2db05ba25d2033c1cf004d018e6b18da306f23522030c955137600cc5374051880e100c642404f829e3392020c26501f100ae0288603005500fe32990c6807b04541ff403b86721d9a01cc6a70d4608fa017c3c3074d00b61ea8f488057183c309829e80530c2c6d18dd506c6355a010c26504d223da00dc01b004200a46658153197500a609b81611969008600d837f02ca047a00dc01b198a04dc676401b86fe35740a78d2c802303ac1688011186e05c465a401182be056c61140098042002422a8f5d002214a41a34011802240e41a68021001211643d385fd051a006c1e585710e060b841b3832d00e9006e0108011001211547be87a70bfa175c09a852909360d0c2c683d50cd6006a010c01120720a340164011805e002401d8011019a0084031802900450086004803b08b211540178f5300220334146807706ae04d433a8f5d21b601c413682730e3200e463782310f42077411d802107ce39fc33d86811f0605fc890804106be0dac01581610cc60e3c01e402b82ee02dc6574021801200ec22c8455005e3d4c0088f5d04da1e841468077007201c406683571e860084015403ba1b60362017c02f0012115429480111eba0d1a01ccfa5063e150a017c011051a01dc004845908aa0fdc22d8011051a04d401c817f0d0216242c9866b1dae3a8c0174039a0763d741fb80cf051a09b40d18fa50f4200be02083871c0e31d46fa83eb059500ae0208e071bfe32bc6888e0b1bea0b6469b40239eba4382008c011001211547ae90db1f52036401180d5031a094c014c07d01b601847a140238022002422d8459051a008c1e581ff0ae20d9c7934023802200247ae8fa908aa1164146867509120a8c0108e1709a23a1c73f868102fe093c020802f007d0086065800908aa3d0c7938f5320761e841c3401b8a5207b2008c0110b121a047ae800908aa0a3400d817f004207fc2dc8e870b7a0dc4890835d06ea0aac2b3808a804300442c48681003606240bf800908aa16347518f5d08b20a341ab85291eda0a8c05c816d0212069c0b585bb048a0ba200dc00908aa11641fb800908aa00442c68ea31eba1164146801b0a52008c081401b8022002422a858d1d463d7422c828d0046006c381802080470a3477185bb0ae20a8c05c824f02be05241ac8028804300442c48681030a002422a858d1d46436c06c8459051a04d400d83cb01e2039c08b83870231004600484550022164c7518459056e0a3422d80230cd6006a008d0db1eba002422a8459051a19ec340860b0c0e004405f90471dee03ec152805900de00ac010817f0a5100ae1fe859b0356077a008c681069a0044015817f00e900ae004845508b20fdc010c28d0012116422d802308aa19ac0104023879614fc2b84021a076006e1c382a280230024146835708aa116c335845906560cb407d82a70c5208e417e8571042e084c751814d044a0b1c15180b902be093a004c28d0012004481c818b0181004601180091eba04bc008803900d63dec00d8021019a020c04940218022008c004803900d60a340978f7b003600840ff802a80430044004803900d6436c7ae8fa9053a061c12781e502da00844928372805703c40278094804300247ae80111f520a341ab812f007201ac7bd802121b6076c01d806700460a7422881e502da0784015811d00da13ec0184067801204bc008803900d63dec00d8187051a01cc046403d93ee0c144c3403980120044011812f019600e2011cf5d0022008c01e84e100ce385c14681ff1d0e01ea035c5d51d1a0964877403d8012060c81c828d001205ec03381ff0046004433a867f0baa1a0474685fd08f616247d4866b00363a1c048803c80cf004401180cd010a0022011c08f051a07fc00481e500ce061c035828d025e3dec011912d01a200847ae90db0306062c0ed852902da0a7401d806f0936047417383af03c24002033c08f051a07fc004867f0baa1a042fe82590b1219ac033408f801204bc008828d011e14a47b6849b054607940b683c701da19fc3d380ad1ef60a7406886a7202d023e00480110196021609790db1fda0442041c4d7068d01de1e58a6c809f1144027407383fe03c4049404f835215c42298eec801300441468f5d0012013c0ff807700e61c64136834704620bfc3d084d700f70104180912080ef04ec027800921b60b9c03784d70a5101ce0278075009e0044031800900e601dc70b832d065608cc083407789a20392031cf5d069a)) (q (ReplayFast.packedGroup 6 0x1ab409081c9051e28a425e83d100ba128c21c84f90ede1b4c36e803d1fce0bba010c3091386241c4d78021011d01061848a2b123202540124035938229fc184895900822a02003c5d70cf617f4772868106620a347ae8eef0f4200d409f84370612012c026805d0d46244c4a58a43000e03e2026c309027e013404884bd0eca1da438486e91d1642dc85988f2809b1a8c4d8404b827e15cc01282f10e561cb438886ad01220a4a01ac7a91dde3d742eb867b0bfa3b9426c902102420a3c01a804b0d4625744e380a31239012e3518a30806b28cc01289c912be247c1558034804f044c05c8001000a009c0258a9706121e84026891b145a0256134808f841608a4382875f1c5617e2046c6a3149d012e08980b900020014013813f0f4201340259107012212f43b287690e121ba474590b3010f1a8c4994085a19e4312025c309126e009426c820b04d2021452790850b724284025808720f102162d2820b027e024425e83d1011206b2026d0cb06521c4a013c0271c4e0cf455640279c1e1a8c013403f931a0b5c4e440278d222ac2002c001017200140138f5d051a436c507803f010a27d44fd894313520e6c2768635086e071c2c2877b0f021d843a990e708ea12cc0264085807e1ea4500403f801200b626c8522804f0014013833d142d009e05c8001000a00b401f8e171cae16ec01380738d46286a013c4f10d16009a01fce570b1a44ac3488a04805b1a444fc402793fa27bc013890e800b000405c800521b60a347ae87a90caa136472b87a11c2e40842c4859f06061a041948331051e148c004802d00e604fc04282f10e561cb401f86ad012a2a32042c20b041a23f2039c95d123a28c455180a1138d00b60478a61144602144dd4027886e0952006c6a31535001605c8001001a195c26c8005067a29dc54b802d1e9a01cc4998025013a18bc57085310736171c0138aad07a6025409687650d5a292c3bf85510a923e1456b402789b23d3487c912b028a009a016c33d152e29dc4cf830d004a18bc04f8e591559009e2c9859b069e00b47248026800b02e400084d90d2202347a68e570b1a44ac05386a30b862ac454d8937027e0f4c0028094804f0d3c10c8026814f1a8c53d409d9c2a07441c2825a811b136431180ff204100b61a780bf004d003670b800d06123964012868f14ee25bc54b8aad14960f3c19a80c8801b385c26c86231cb2003434886a3013a2a6a006c3030cdd000600780c5047a3d74007800d047a3bbc05c8e270002429c146808d06121a8c54c8971005a2782046c9dd152a2aac0428a48806f104c01b818c80eb0cac03a4079832603840c8402d9cb61cb4356807d148a024455240018bae19647af84d7014e3b3c03c80a9005a0e241c687ad000218ec33e8185031214947a5845903e60232042c13f010902765278ab112e642dc21b872f1da1023e4a789b714b2023c52b409b9c2a02c478a406f873614c421b8c3b039602cc3b2809b040e1dfc037825c809742dc4b9400d817208f4007800d013a27fc4fb8a151406170c004843709da0f4c025894706aa415433e862d141e28641cd90fb0ef61e043b087450ea6129c2078477027a026c080819480970a3486d8a0f1356071c2c2877b0ec2012c873409d801a027453a8a95155602543b48e8b01963d744b640cb827e0bd486d89dc813b3d7414690db013a2a64541895b1522033c4e2409d819a034404e80d521f61dec3b0809510a2272c19f80ca81ab2a9c4ec813f012a1cbc17a409d91062abc04e8ae281a329e45328a71137e033e09f854a819b25844ab8809013a25a2065c309019603340208961013a255a066c9cb013a26fa065ca71052a2a9c4b480c9886e04fc27687a2801b0034062ca1501871a8c50c400d801a03068848a98801b030453a887d004a18bc1848715099a44ac061813d001a164c4b68e1106aa277433e833321622b7c709872b0b8e0e6c6ee877f0a9a0cb40da832a81870cd43178a750e2a44ac09e8593216a384439489dd0e3609ec16d8179057a2b7c0e2863b038103067ae828d21b60c240608969127a255c4b8833321f61dec7108ea70e2903061848265018203e43518ae281831a8c4f0409d8736171c31a8531086e13b41e980950eca1d8c3a1877f0ea2103c20681970f3611d423b85df0842158c83181c3007e1b24107809c817f06e410c40bd8aaa06ec56a409589da025204fc437027e13b404f8094817300a403fc61f11a500a60388029069a40e41258071006200a40df834d1d0219f47ae8e170d462a1454e896314d22aec490807f146e194c2e490e70a62082484e8764816f172405740b584ee02da014c24b21aa092c86b8071016a00c41258eef017200a432a8e0f017a14c430f89cd153a09ec19980d3086e04fc394805d03023bf451b89930c32137472285b5156902f63518aba816b02d430f8a84816b02d430f8a06816b02d405e80bf086e04fc12586a3139a29a406984ed07a6439205fc61f153902f672c803081730a3403840b78c72071c19c8e890b0902d686d80708063092c01890dc81670f4c72e90e681630404794402787ca0f8c0408026815f43142248f008147098401a40a1879e00ea04fc2790c3619541794095827e09c2048c4371da101f6019837701f101be0e28584805301c400488d300e201f4166807d028e) (q (ReplayFast.packedGroup 6 0x3bbc748896d009a2b7c1d1804b11d101360cd80bd1dfd0106176803f8d3a387c353804b223d00f653a8eef13b900de182899c806300c464e8403193d00c620382de805b046c63d4023804600b2017c0451d8500ae1a68003005218f40fe40238c461364337802300560c8c001402b8046125427d800080471364311866b0b7616243378e83092a008c3d480091192230c012888d11ba18bc30c852f086e194c181802b113e0c8c78888971f1e226a015c4371c5a384444d402786da1a6a011c113221623ba010c3230475007e0bc889a803b1a8c461401ba2420bb4474400b801603f2007c00b1ce500360d8800b8c0e164433d81130149001e43e869f10a5000e003800b092a003417180028017001c001810f05c5000e00380030062002c006d0db0021002e003801b0016000c003802b006e00441468e471f12399c2c88187001a110c335801f00a200bc89c400d8c7a199c32b843b1cb20072005c0070036001c001800b001a00dc00790510cae00ac008863d1d320a347238f891cce16542c88f550af2060c1948067088a08e401f8deb009e40c431180531f4a02ea006c00d001e41447a990190216009c008400b800e002c00dce1f0021002e003802111a2006c003803700160ca473380108017000c31180370462000c78b8007004600ac01c8303004204347d1803d11a211ac335845100223a6414680ad007e002c0208e1700be018c1bd804d00c100fe293805c806f001c00191010057162472380108047008c01088d1000600ac333803700f60172015c00700422344008828d007d008e0018007007a008446886231c5e38d421d822700ca11f2010c003000e008c01e80210037022c036806f05ca006a010c6570876008424081050056407a01ec0070c7a0042011c023002100c626c8650804f18f414684448037009c02e84e30079004629380708007001c0018085000e01a429380308007001c03b80030022001c7aa8e99091d00460038011003608f470f86408023001c03580070022399c247401180220934018401b800e01ac003807300ea08f4003843b0c7a12047ca801a80eb001c03a802080d7020c1954003800e01ac001808583063e2411e40839cce08f203cc63d1ced000e003800300ef39dc03ac63d047901ce70f823c80d7001c0348003800e01ac828848f1d320a347c48e6721b607640c181850656004404180030a0e00c2037c05d20fa139427580271c3600f2035c007091e399c03a4069892a14aa005cd9f1b3a3484649800b1b35008621d802080cf00ac736405d92f2092a029c451050101462fe86010901013e632804f02be056c613404f987205c465b403d807a01ac1a0404d80a20842020cd29009e354a001cdcd1a0e36a465080031b19004618a80108037001c21d863d0cb2006c468818d090202b422d829701b900fe21d90fd2191008646884550901003e0348f80800f001c010800e807b01ac4c2400f8a4e003a010c527005200041a691270d01001e003823c80230c2418e8980800f149c01480072041003602a8098800f02e4000800f009a0044037830300823b8c70b8e570b12167c089805d007e00f40068653086e13b4029852f00ce00944cf8a4b0b5218bc30d84bd000e08d414c896f0ec6277c1a480210ea20a1404d8ae080cf0954046405d95621a8c55640539482095456b400d801a2a5a020c00f09b202e201fc087126d00f653d86a314ed00de01b803d02ce055465b403d9a56339a01bcd151aaa056c6614011801e000405c82c10172003c81080b90002003c01b834500de010410f8285068a00fc0a180110342067c0be817b1c8200f402984d91cae019c076405385a60b3c7d681d2807b0a1432182890e4a40dc01e4011807e00447ca8eac802301bc32e805304da087c04b84d9002100fe02e9072806f02e4000865d001e01bc0298037022600fa033c7ad0799004618b8365002100de03b85d3006d00fe05c8001007e003a02ec58f1cad014e029805c807f01bc01f84d900cd01be19290208023004417b8c2a80cf09b4171907b20fa314c6d0816b02be05c469f8d2119ae067c72040379e4e3f6483680370a5501762dc84db036642843d68fd90825014e2e985b909b6331c7118fd91ee10136267814b0b95003e11e800f0097088c000404184361aa42ed813104da014c06381cd03ce39ba01fc34901561aa40638e0d03ea284403c4027804e25dc16d898c807b190c2a7902d0742019a007c001047a0d340df867d001e00f484a8f5d21b6030401dc90104da00ec5558a7512da277427683391b6100ee3518aaf14f22b8c49a897113c2194c1e985a5007500f611e8f5d001e08f4000834d0cfa436c01a803d12b62a4454a89891d76271201ec03512f61a8c53a899d12da2b7c05a89dc806b2a644d08a7912e22b8c4f0897b0169009e16e803e804313b432985c700dd001e0428234800302e40008005000e00843d08f5d0bae19ec2fe8ee5051a283c34083311dde1ea401389ed121a250c05b89a8804f14c42e080270ca600d41e8803d063202240d286a3128900f6351890e806b1a8c4f74027921625044f480af134d0086003811300e6285a003c0b9000a100400080270cea1ea42eb8eef0d0219ec7ae828d066217f477280070f4200d409f83090082008413d80d30e521cb426c90210e36) (ReplayFast.packedGroup 5 0x240128699000e0004001800a8003001400d8113002a149c0108353000100160028113002a0d34000800785f20082002c00b004e0064009801d1eba005c0bc828d0021000e000849500090006746867d1f1240e486d867f0006002427d8001000e22ec44f85f3003e2382002c00d0a55000e73a80092072001431f863b037e0094007869900460d3484a8002800b18f400480250d3200140604027800a00ca011c005007500860028ac2803b001454a401b800a277200cc00514e9005e002896c802b00145764013800a2852008c00515bd003e002801a801b060c03c400b847a001600580230d4a0012005c02500131a8c353824b00461a7411e80091c8e3a642e88e6721b61a8c76580c315c625c44f0802701f1002611e8f5d21b608f400580330011002e146823c8013030411e86a312e2278453c8ae3006a05e450c823b037e0d34190803a800b004405c8e99000a187c4b140058c3e00140048a0700fe000c00589cd051a01f455d400580fe0c74184800d000a281a006c30300fe000c5058ee70635002e32c800a801301fc001863d08760032003c01d11890016015800f06a2001c0218049082600fc00a8013002e006400283371072000c02e8f5d004243b440e87fd105a1f94131830f01f10016017803f001200140144009801e00bc01884e7007a00240164031801e0d44003802f007e015402380591092000c02e8f5d084643b413787ff009e1f9c1318d82801f014c002c03f0006001c0218049082600bc27d82c10009001e11e803f005e001c02180490826015c02a805900b60d4401b8031108e000c0028061001e0a1c026909504e6017c16140378072010c024841300a22102018c03f005e001c021804908260154022805900060174002806104a606fc00790951de209cc02f803709da00c442782db104100b60248043008a108c020802c807b010c0248413107a0114016803f000600bc023835100ba012c43688231b260aec0e38ca906aa201201cc2ed10f9001e27d8006805f00f40248045005e00e480d8853004a18f4346888080a7014c095888080972124025883c80c30d34002405f83de1fbc130880480bb011c022863f06a6024a007c34b001d001e157800680a71a9c348885c801f0204099800e80a31a5441f404f903e1ffc0e38846809b21242af884a80970e6c4364041824e37e201bc049008600dc6de403f8fb61a8c3ea403d892a00ba01bcc99080a370a019cf5d007e088c200804112da285401e8527004a0b6c019804b1262240418380f9009900ce16d8037006601361468ade809700fc561802504462854200803d04f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20929 : (runProg 6 (evenMask 217) (s20929,get4 s20929 0) p20929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20929 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4222,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1013 68),(R Z5562 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,Z6634,Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z7833 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4720 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z5792 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),Z6933,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z493,Z5071,Z493,Z493⟩,⟨Z1499,Z6002,Z1499,Z1499⟩,⟨(R u64 Z2457 64),Z7234,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3503⟩,⟨⟨(R u79 Z736 79),Z5338,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1692 65),Z6310,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),Z7567,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5656,Z1076,Z1076⟩,⟨Z2036,Z6732,Z2036,Z2036⟩,(R u121 Z2977 121)⟩,⟨⟨Z304,(R Z4825 u78 78),Z304,Z304⟩,⟨Z1325,Z5821,Z1325,Z1325⟩,⟨Z2318,(R Z6995 u104 104),Z2318,Z2318⟩,(R u64 Z3281 64)⟩,⟨⟨(R u4 Z561 4),(R Z5174 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,Z6082,Z1531,Z1531⟩,⟨Z2493,Z7332,Z2493,Z2493⟩,Z3581⟩,⟨⟨(R u79 Z793 79),(R Z5415 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1803,Z6386,Z1803,Z1803⟩,⟨(R u53 Z2754 53),Z7639,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4548,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z5697,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6777,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z352 4),(R Z4868 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1367,(R (R Z5847 u120 120) u124 124),Z1367,Z1367⟩,⟨Z2362,Z7070,Z2362,Z2362⟩,Z3376⟩,⟨⟨(R Z621 u15 15),Z5227,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1568,(R Z6158 u111 111),Z1568,Z1568⟩,⟨Z2608,Z7424,Z2608,Z2608⟩,Z3683⟩,⟨⟨Z914,Z5473,Z914,Z914⟩,⟨(R u68 Z1848 68),Z6466,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),(R Z7674 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4678 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1184 32),(R Z5728 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2184 106),Z6830,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4894 u78 78) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1441 u96 96),(R Z5865 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2402,Z7116,Z2402,Z2402⟩,Z3430⟩,⟨⟨Z662,Z5290,Z662,Z662⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6238,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2672,Z7451,Z2672,Z2672⟩,Z3735⟩,⟨⟨(R u4 Z976 4),(R Z5506 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z6538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u64 Z2876 64),(R Z7748 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4245,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R Z5569 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1990,(R Z6654 u104 104),Z1990,Z1990⟩,⟨(R u121 Z2937 121),(R (R Z7840 u104 104) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z248,(R Z4757 u78 78),Z248,Z248⟩,⟨(R u121 Z1279 121),Z5801,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R Z518 u15 15),Z5101,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1503 32),(R Z6018 u111 111),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2463,(R Z7254 u111 111),Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u79 Z745 79),Z5388,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z7579,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4368,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5676 u120 120),Z1100,Z1100⟩,⟨Z2044,Z6738,Z2044,Z2044⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z322 79),(R Z4843 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1335,(R (R Z5832 u120 120) u124 124),Z1335,Z1335⟩,⟨(R Z2342 u111 111),(R Z7006 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R Z5179 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6106,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z7347 u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R Z5427 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6406,Z1815,Z1815⟩,⟨(R u53 Z2759 53),(R Z7646 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4608 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z5703 u120 120),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u68 Z366 68),(R (R Z4879 u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1374,(R Z5851 u124 124),Z1374,Z1374⟩,⟨(R Z2370 u42 42),(R Z7076 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3385⟩,⟨⟨(R u79 Z640 79),Z5234,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1593 79),Z6178,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2634,(R Z7431 u111 111),Z2634,Z2634⟩,Z3690⟩,⟨⟨Z938,(R Z5485 u124 124),Z938,Z938⟩,⟨(R u68 Z1860 68),(R Z6482 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z7683,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4690,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),(R Z5734 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2188 106),(R Z6842 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3204⟩,⟨⟨Z436,(R (R Z4899 u78 78) u120 120),Z436,Z436⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5869 u120 120) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2407,Z7126,Z2407,Z2407⟩,Z3458⟩,⟨⟨Z666,Z5305,Z666,Z666⟩,⟨(R u32 Z1617 32),Z6254,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2678,(R Z7462 u104 104),Z2678,Z2678⟩,Z3741⟩,⟨⟨(R u4 Z984 4),Z5524,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,Z6562,Z1935,Z1935⟩,⟨Z2882,(R Z7766 u111 111),Z2882,Z2882⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4272,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z5578 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6674,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z275 u78 78),(R Z4773 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1299,Z5809,Z1299,Z1299⟩,⟨Z2267,Z6969,Z2267,Z2267⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z543,Z5131,Z543,Z543⟩,⟨Z1510,Z6038,Z1510,Z1510⟩,⟨Z2467,Z7288,Z2467,Z2467⟩,Z3540⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5398,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u106 Z1749 106),Z6350,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2742 117),Z7601,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R Z5683 u120 120),Z1116,Z1116⟩,⟨Z2055,Z6744,Z2055,Z2055⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z335 4),(R Z4850 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1339,(R Z5836 u124 124),Z1339,Z1339⟩,⟨(R Z2347 u111 111),Z7038,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3341⟩,⟨⟨(R u68 Z583 68),(R Z5188 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7381,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨Z885,(R Z5450 u120 120),Z885,Z885⟩,⟨(R u4 Z1822 4),Z6422,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),(R Z7657 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4641,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,Z5717,Z1161,Z1161⟩,⟨(R u106 Z2173 106),Z6791,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z387,(R Z4884 u78 78),Z387,Z387⟩,⟨Z1391,Z5856,Z1391,Z1391⟩,⟨(R u106 Z2379 106),Z7084,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3413⟩,⟨⟨Z654,Z5260,Z654,Z654⟩,⟨Z1597,Z6202,Z1597,Z1597⟩,⟨Z2661,Z7436,Z2661,Z2661⟩,Z3719⟩,⟨⟨Z961,Z5493,Z961,Z961⟩,⟨(R u53 Z1879 53),Z6502,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),Z7695,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4699 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5745,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,(R Z6870 u104 104),Z2198,Z2198⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z462 u42 42),(R Z4903 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨Z2415,Z7141,Z2415,Z2415⟩,Z3472⟩,⟨⟨Z670,(R Z5310 u124 124),Z670,Z670⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6274,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7476 u104 104) u111 111),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3754⟩,⟨⟨(R u4 Z990 4),Z5533,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1948,Z6594,Z1948,Z1948⟩,⟨(R u57 Z2917 57),Z7801,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4302 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R Z5584 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6694,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z280 u78 78),(R Z4798 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1310,(R Z5814 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2281 106),(R Z6979 u111 111),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u4 Z554 4),(R Z5162 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1514 32),Z6058,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u64 Z2471 64),(R Z7301 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3574⟩,⟨⟨(R u32 Z770 32),Z5411,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨(R u117 Z2748 117),Z7634,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3837⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨Z1125,(R Z5690 u124 124),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6768,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z345 4),(R Z4854 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,Z5842,Z1349,Z1349⟩,⟨Z2352,Z7058,Z2352,Z2352⟩,Z3355⟩,⟨⟨(R u68 Z590 68),Z5206,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1558 32),Z6142,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7400,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨Z899,Z5457,Z899,Z899⟩,⟨(R u4 Z1834 4),Z6442,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),(R Z7667 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4668,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R Z5722 u124 124),Z1179,Z1179⟩,⟨(R u106 Z2177 106),Z6821,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z415 65),(R Z4888 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R Z5860 u124 124),Z1398,Z1398⟩,⟨(R u106 Z2386 106),Z7108,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3422⟩,⟨⟨Z658,Z5277,Z658,Z658⟩,⟨(R u32 Z1607 32),Z6218,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2668,Z7442,Z2668,Z2668⟩,Z3727⟩,⟨⟨Z968,Z5501,Z968,Z968⟩,⟨(R u117 Z1905 117),Z6518,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z7719 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4712 u120 120) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R Z5750 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,Z3237⟩,⟨⟨(R u106 Z470 106),Z5065,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1479,Z5974,Z1479,Z1479⟩,⟨(R Z2426 u15 15),Z7168,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3491⟩,⟨⟨Z676,Z5320,Z676,Z676⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6294,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7484,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3780⟩,⟨⟨(R u68 Z1006 68),Z5541,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1973 u104 104),Z6614,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2928 57),(R (R Z7820 u104 104) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4238 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),Z5564,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,Z6638,Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R (R Z7834 u104 104) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4721 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5794,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6934,Z2239,Z2239⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z514 u15 15),Z5072,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1500,(R Z6006 u104 104),Z1500,Z1500⟩,⟨Z2458,Z7236,Z2458,Z2458⟩,Z3505⟩,⟨⟨(R u79 Z737 79),Z5368,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z7572 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R Z5659 u120 120),Z1087,Z1087⟩,⟨Z2038,Z6733,Z2038,Z2038⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z306 u15 15),(R Z4838 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1326,(R Z5828 u120 120),Z1326,Z1326⟩,⟨Z2319,(R Z6998 u111 111),Z2319,Z2319⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u4 Z563 4),(R Z5175 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1533,(R Z6090 u111 111),Z1533,Z1533⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z7337 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3585⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5416 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1808,(R Z6390 u111 111),Z1808,Z1808⟩,⟨(R u53 Z2756 53),(R Z7640 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4592,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z5698 u120 120),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z6781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z4872 u78 78) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1368,(R Z5848 u120 120),Z1368,Z1368⟩,⟨Z2363,Z7071,Z2363,Z2363⟩,Z3380⟩,⟨⟨(R u79 Z637 79),(R Z5231 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1590,Z6162,Z1590,Z1590⟩,⟨Z2610,Z7425,Z2610,Z2610⟩,Z3684⟩,⟨⟨Z915,(R Z5477 u120 120),Z915,Z915⟩,⟨(R u68 Z1853 68),(R Z6470 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),(R (R Z7675 u104 104) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4681 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,(R Z5729 u124 124),Z1186,Z1186⟩,⟨(R u106 Z2185 106),(R Z6833 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4895 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5866 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2403,Z7119,Z2403,Z2403⟩,Z3441⟩,⟨⟨Z663,(R Z5294 u120 120),Z663,Z663⟩,⟨(R u32 Z1614 32),Z6242,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2673,Z7457,Z2673,Z2673⟩,Z3737⟩,⟨⟨(R u4 Z978 4),(R Z5507 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z6546 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u64 Z2877 64),(R (R Z7756 u104 104) u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4250,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),Z5570,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R Z6658 u104 104),Z1995,Z1995⟩,⟨(R u121 Z2938 121),(R Z7849 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z249,(R Z4761 u78 78),Z249,Z249⟩,⟨(R u121 Z1280 121),(R Z5804 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2263 u42 42),Z6957,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u79 Z526 79),Z5107,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1504 32),Z6022,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u64 Z2464 64),(R Z7275 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3534⟩,⟨⟨(R u79 Z748 79),(R Z5393 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u42 42),Z6334,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2738 117),Z7586,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4374,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R Z5677 u124 124),Z1110,Z1110⟩,⟨Z2046,Z6739,Z2046,Z2046⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u79 Z327 79),(R Z4844 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1336,(R Z5833 u120 120),Z1336,Z1336⟩,⟨(R Z2344 u111 111),(R Z7023 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3335⟩,⟨⟨(R u68 Z577 68),(R Z5180 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6110,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7349,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3594⟩,⟨⟨Z859,Z5429,Z859,Z859⟩,⟨Z1816,Z6410,Z1816,Z1816⟩,⟨(R u53 Z2760 53),Z7648,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4612 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,(R Z5704 u120 120),Z1151,Z1151⟩,⟨(R u121 Z2128 121),(R Z6787 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z371 68),(R (R Z4880 u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,Z5852,Z1375,Z1375⟩,⟨(R Z2374 u42 42),Z7078,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3386⟩,⟨⟨(R u79 Z641 79),(R Z5254 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1594,Z6186,Z1594,Z1594⟩,⟨Z2635,Z7432,Z2635,Z2635⟩,Z3691⟩,⟨⟨Z941,Z5486,Z941,Z941⟩,⟨(R u68 Z1864 68),Z6486,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z7685 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4694 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1229 u96 96),(R Z5735 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6844,Z2189,Z2189⟩,(R Z3205 u128 128)⟩,⟨⟨Z440,(R (R Z4900 u78 78) u120 120),Z440,Z440⟩,⟨Z1447,(R (R Z5870 u120 120) u124 124),Z1447,Z1447⟩,⟨Z2409,(R Z7131 u104 104),Z2409,Z2409⟩,Z3469⟩,⟨⟨Z667,(R (R Z5307 u120 120) u124 124),Z667,Z667⟩,⟨(R u32 Z1618 32),Z6262,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2680,Z7466,Z2680,Z2680⟩,Z3743⟩,⟨⟨(R u4 Z986 4),Z5525,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨(R u57 Z2914 57),(R Z7779 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4286,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R Z5581 u120 120) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6678 u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z276 u78 78),(R (R Z4780 u78 78) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1300,(R (R Z5811 u120 120) u124 124),Z1300,Z1300⟩,⟨(R Z2268 u42 42),Z6971,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z546,(R Z5134 u120 120),Z546,Z546⟩,⟨(R u32 Z1511 32),Z6042,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u64 Z2468 64),Z7295,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3543⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5399 u120 120),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u106 Z1755 106),Z6354,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2744 117),(R Z7615 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4520,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R Z5684 u124 124),Z1119,Z1119⟩,⟨Z2056,(R Z6745 u111 111),Z2056,Z2056⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),(R Z4851 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1340,Z5838,Z1340,Z1340⟩,⟨Z2348,Z7042,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R Z5189 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1554 32),Z6126,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7384 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨Z888,(R Z5451 u124 124),Z888,Z888⟩,⟨(R u4 Z1825 4),(R Z6426 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R Z7661 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3930⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4660 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,Z5718,Z1163,Z1163⟩,⟨(R u106 Z2174 106),Z6818,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4885 u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5857 u120 120) u124 124),Z1393,Z1393⟩,⟨(R u106 Z2380 106),Z7093,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3415⟩,⟨⟨Z655,Z5261,Z655,Z655⟩,⟨(R u79 Z1598 79),Z6206,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2665,(R Z7438 u104 104),Z2665,Z2665⟩,Z3722⟩,⟨⟨Z964,(R Z5496 u124 124),Z964,Z964⟩,⟨(R u53 Z1885 53),Z6506,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),Z7701,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨Z175,Z4706,Z175,Z175⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5747 u120 120) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2207,(R Z6872 u104 104),Z2207,Z2207⟩,Z3209⟩,⟨⟨(R Z464 u42 42),Z5058,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨Z2418,Z7143,Z2418,Z2418⟩,Z3475⟩,⟨⟨Z671,(R Z5311 u124 124),Z671,Z671⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6278,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7477 u104 104),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3756⟩,⟨⟨(R u68 Z999 68),Z5535,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,Z6602,Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R Z7806 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5585 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2029 u111 111),(R Z6702 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2950 57)⟩,⟨⟨Z281,(R (R Z4809 u78 78) u120 120),Z281,Z281⟩,⟨Z1311,(R Z5815 u124 124),Z1311,Z1311⟩,⟨(R Z2293 u124 124),Z6980,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u4 Z555 4),Z5164,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1515 32),Z6070,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2472,Z7303,Z2472,Z2472⟩,Z3575⟩,⟨⟨(R u32 Z774 32),(R (R Z5412 u120 120) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1782,Z6374,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7635,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4538 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,Z5691,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6769,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4855 u78 78) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z5843 u120 120),Z1358,Z1358⟩,⟨Z2356,Z7064,Z2356,Z2356⟩,Z3357⟩,⟨⟨(R u68 Z592 68),Z5207,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),(R Z6146 u104 104),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2576,Z7412,Z2576,Z2576⟩,Z3651⟩,⟨⟨Z908,(R Z5460 u120 120),Z908,Z908⟩,⟨(R u4 Z1836 4),Z6450,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2788 117),Z7669,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4670,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,Z5723,Z1180,Z1180⟩,⟨(R u106 Z2178 106),(R Z6823 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4889 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1401 32),(R Z5861 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2388,Z7109,Z2388,Z2388⟩,Z3424⟩,⟨⟨Z659,Z5283,Z659,Z659⟩,⟨(R u32 Z1608 32),(R Z6222 u111 111),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2669,(R Z7447 u104 104),Z2669,Z2669⟩,Z3729⟩,⟨⟨Z969,(R (R Z5503 u120 120) u124 124),Z969,Z969⟩,⟨(R u117 Z1907 117),(R Z6522 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),Z7728,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4714 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5751 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z6914 u111 111),Z2225,Z2225⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u106 Z476 106),Z5066,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1481,Z5986,Z1481,Z1481⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z3498⟩,⟨⟨(R u79 Z732 79),Z5325,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6298,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7501,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3786⟩,⟨⟨(R u68 Z1008 68),(R Z5555 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u104 104),(R Z6618 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2929 57),(R Z7821 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z5565,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z6642 u111 111),Z1984,Z1984⟩,⟨(R u121 Z2935 121),(R (R Z7837 u104 104) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z225,(R Z4722 u124 124),Z225,Z225⟩,⟨(R u121 Z1274 121),(R Z5798 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2240 u111 111),Z6939,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z515 u15 15),Z5087,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1501 32),Z6010,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2459,(R Z7242 u104 104),Z2459,Z2459⟩,Z3527⟩,⟨⟨(R u79 Z739 79),(R Z5370 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z7574,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4358 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5661,Z1088,Z1088⟩,⟨Z2040,Z6736,Z2040,Z2040⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z315 79),(R Z4841 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1328,(R Z5829 u124 124),Z1328,Z1328⟩,⟨Z2320,Z6999,Z2320,Z2320⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u4 Z564 4),Z5176,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1535,Z6094,Z1535,Z1535⟩,⟨(R (R Z2502 u104 104) u111 111),Z7339,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3589⟩,⟨⟨(R u1 Z814 1),Z5417,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z6394,Z1813,Z1813⟩,⟨(R u53 Z2757 53),Z7641,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4596,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5699 u124 124),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4873 u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,(R Z5849 u120 120),Z1372,Z1372⟩,⟨Z2364,Z7072,Z2364,Z2364⟩,Z3382⟩,⟨⟨(R u79 Z638 79),(R Z5232 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),Z6170,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2611,(R Z7428 u104 104),Z2611,Z2611⟩,Z3686⟩,⟨⟨Z917,Z5479,Z917,Z917⟩,⟨(R u68 Z1854 68),Z6474,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),(R Z7676 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4682 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),Z5730,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2186 106),Z6835,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3183⟩,⟨⟨(R u65 Z430 65),(R Z4897 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5867 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2404,(R Z7122 u104 104),Z2404,Z2404⟩,Z3451⟩,⟨⟨Z664,(R Z5295 u124 124),Z664,Z664⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6246,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2675,(R Z7458 u111 111),Z2675,Z2675⟩,Z3738⟩,⟨⟨(R u4 Z980 4),Z5508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z6554,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R Z7757 u104 104),Z2878,Z2878⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z5576,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,(R (R Z6662 u104 104) u111 111),Z1998,Z1998⟩,(R u121 Z2939 121)⟩,⟨⟨Z250,(R (R Z4764 u78 78) u120 120),Z250,Z250⟩,⟨Z1282,(R Z5807 u120 120),Z1282,Z1282⟩,⟨(R Z2264 u42 42),Z6964,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u79 Z532 79),(R Z5111 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1506,Z6030,Z1506,Z1506⟩,⟨Z2465,(R Z7279 u104 104),Z2465,Z2465⟩,Z3538⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5394 u124 124),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u106 Z1743 106),(R Z6338 u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),(R Z7591 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4380,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5679,Z1113,Z1113⟩,⟨Z2052,Z6740,Z2052,Z2052⟩,Z2999⟩,⟨⟨Z330,(R (R Z4846 u78 78) u124 124),Z330,Z330⟩,⟨Z1337,(R Z5834 u120 120),Z1337,Z1337⟩,⟨(R Z2345 u111 111),(R Z7028 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3337⟩,⟨⟨(R u68 Z580 68),Z5186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6114,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7358,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3595⟩,⟨⟨Z877,Z5430,Z877,Z877⟩,⟨Z1817,Z6414,Z1817,Z1817⟩,⟨(R u53 Z2761 53),(R Z7649 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4638 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1155,(R Z5705 u124 124),Z1155,Z1155⟩,⟨(R u106 Z2164 106),Z6789,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3072⟩,⟨⟨(R u68 Z372 68),(R Z4881 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1389,(R Z5854 u124 124),Z1389,Z1389⟩,⟨(R u106 Z2375 106),(R Z7079 u111 111),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3390⟩,⟨⟨(R Z650 u78 78),(R Z5255 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1595 79),Z6190,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2639,Z7434,Z2639,Z2639⟩,Z3692⟩,⟨⟨Z954,(R Z5490 u120 120),Z954,Z954⟩,⟨Z1871,Z6494,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7691 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4696 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5737,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2194,Z6846,Z2194,Z2194⟩,(R Z3206 u128 128)⟩,⟨⟨Z452,(R (R Z4901 u78 78) u124 124),Z452,Z452⟩,⟨Z1469,(R Z5871 u120 120),Z1469,Z1469⟩,⟨Z2412,Z7133,Z2412,Z2412⟩,Z3470⟩,⟨⟨Z668,(R Z5308 u120 120),Z668,Z668⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6266,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2681,(R Z7468 u104 104),Z2681,Z2681⟩,Z3749⟩,⟨⟨(R u4 Z987 4),(R Z5528 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6586,Z1939,Z1939⟩,⟨(R u57 Z2915 57),(R (R Z7784 u104 104) u111 111),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z5582 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2026 u104 104),Z6682,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z2944 121)⟩,⟨⟨Z277,(R (R Z4781 u78 78) u124 124),Z277,Z277⟩,⟨Z1302,(R Z5812 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2269 106),(R Z6976 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u4 Z548 4),(R Z5135 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1512 32),Z6046,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2469,Z7296,Z2469,Z2469⟩,Z3566⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5400 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u117 Z2745 117),(R Z7619 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4524,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,Z5685,Z1123,Z1123⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),(R Z4852 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1341,(R Z5839 u120 120),Z1341,Z1341⟩,⟨Z2350,Z7053,Z2350,Z2350⟩,Z3352⟩,⟨⟨(R u68 Z587 68),(R Z5190 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1555 32),Z6130,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7386 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩,⟨⟨Z895,Z5453,Z895,Z895⟩,⟨(R u4 Z1828 4),Z6430,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7663,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3950⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4662 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,Z5719,Z1177,Z1177⟩,⟨(R u106 Z2175 106),Z6819,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4886 u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5858 u120 120),Z1394,Z1394⟩,⟨Z2382,Z7105,Z2382,Z2382⟩,Z3417⟩,⟨⟨Z656,(R Z5264 u120 120),Z656,Z656⟩,⟨(R u79 Z1599 79),(R Z6210 u104 104),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2666,Z7440,Z2666,Z2666⟩,Z3725⟩,⟨⟨Z966,Z5498,Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z6510 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),(R Z7702 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4708,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5748 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2210,Z6879,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R Z465 u42 42),Z5061,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1473,Z5966,Z1473,Z1473⟩,⟨(R Z2423 u15 15),(R Z7159 u104 104),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3488⟩,⟨⟨Z672,Z5316,Z672,Z672⟩,⟨(R u32 Z1623 32),(R Z6282 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2715 u120 120),Z7479,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3757⟩,⟨⟨(R u68 Z1002 68),(R Z5538 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u104 104),(R Z6606 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2921 57),Z7813,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5586,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z302 u15 15),(R Z4812 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1319,(R Z5819 u120 120),Z1319,Z1319⟩,⟨Z2299,Z6985,Z2299,Z2299⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u4 Z557 4),(R Z5168 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1516 32),Z6074,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u64 Z2473 64),(R Z7304 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3577⟩,⟨⟨(R Z780 u15 15),(R Z5413 u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1787,(R Z6378 u104 104),Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z7636,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4540 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z5692,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6775,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4856 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z5844 u124 124),Z1363,Z1363⟩,⟨Z2357,(R Z7065 u111 111),Z2357,Z2357⟩,Z3359⟩,⟨⟨Z599,Z5220,Z599,Z599⟩,⟨(R u32 Z1562 32),Z6150,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2581,Z7421,Z2581,Z2581⟩,Z3671⟩,⟨⟨Z911,(R Z5461 u124 124),Z911,Z911⟩,⟨(R u4 Z1837 4),Z6454,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2789 117),(R Z7670 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4672,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨(R u106 Z2180 106),Z6825,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4890 u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1407 32),(R (R Z5863 u120 120) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2391 106),(R Z7112 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3425⟩,⟨⟨Z660,(R Z5288 u120 120),Z660,Z660⟩,⟨(R u32 Z1611 32),Z6226,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2670,Z7449,Z2670,Z2670⟩,Z3732⟩,⟨⟨Z970,(R Z5504 u120 120),Z970,Z970⟩,⟨(R u117 Z1909 117),Z6526,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2869,Z7734,Z2869,Z2869⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4716 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1265 121),Z5789,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2236 u111 111),Z6915,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u106 Z482 106),(R Z5069 u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1495,Z5990,Z1495,Z1495⟩,⟨Z2455,Z7220,Z2455,Z2455⟩,Z3500⟩,⟨⟨(R u79 Z733 79),Z5326,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u1 Z1663 1),Z6302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),Z7502,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩,⟨⟨(R u68 Z1010 68),(R Z5556 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,⟨(R u121 Z2930 121),(R Z7824 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4242 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5568 u120 120),Z1023,Z1023⟩,⟨Z1986,Z6646,Z1986,Z1986⟩,⟨(R u121 Z2936 121),(R Z7838 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z228,(R Z4726 u124 124),Z228,Z228⟩,⟨(R u121 Z1276 121),(R Z5799 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u111 111),(R Z6940 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u64 Z3267 64)⟩,⟨⟨Z517,Z5093,Z517,Z517⟩,⟨(R u32 Z1502 32),Z6014,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u64 Z2462 64),(R Z7251 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3528⟩,⟨⟨(R u79 Z743 79),Z5371,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,(R Z6326 u104 104),Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z7576,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z5673,Z1093,Z1093⟩,⟨Z2042,Z6737,Z2042,Z2042⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u79 Z316 79),(R Z4842 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1331,Z5830,Z1331,Z1331⟩,⟨Z2321,Z7005,Z2321,Z2321⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u4 Z566 4),Z5177,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1544,Z6102,Z1544,Z1544⟩,⟨(R (R Z2503 u111 111) u128 128),Z7341,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z5423,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6402,Z1814,Z1814⟩,⟨(R u53 Z2758 53),Z7643,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4604,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R (R Z5702 u120 120) u124 124),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6783,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u68 Z365 68),(R Z4876 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,(R Z5850 u124 124),Z1373,Z1373⟩,⟨Z2368,Z7073,Z2368,Z2368⟩,Z3384⟩,⟨⟨(R u79 Z639 79),Z5233,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1592,Z6174,Z1592,Z1592⟩,⟨Z2623,Z7430,Z2623,Z2623⟩,Z3689⟩,⟨⟨Z935,(R Z5484 u120 120),Z935,Z935⟩,⟨(R u68 Z1859 68),Z6478,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R Z7682 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4683 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),Z5733,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2187 106),Z6837,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3203⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5868,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2406,Z7124,Z2406,Z2406⟩,Z3456⟩,⟨⟨Z665,Z5302,Z665,Z665⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6250,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2677,Z7461,Z2677,Z2677⟩,Z3739⟩,⟨⟨(R u4 Z982 4),Z5521,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R Z6558 u111 111),Z1924,Z1924⟩,⟨(R u64 Z2879 64),Z7764,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z5577 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2003,(R Z6666 u104 104),Z2003,Z2003⟩,(R u121 Z2941 121)⟩,⟨⟨Z251,(R Z4767 u78 78),Z251,Z251⟩,⟨Z1288,(R Z5808 u124 124),Z1288,Z1288⟩,⟨(R Z2265 u42 42),Z6967,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u79 Z538 79),(R Z5112 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1508,Z6034,Z1508,Z1508⟩,⟨(R u64 Z2466 64),(R (R Z7280 u104 104) u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3539⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5397,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u106 Z1746 106),Z6342,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2741 117),(R Z7594 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4394,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5680,Z1114,Z1114⟩,⟨Z2053,(R Z6742 u104 104),Z2053,Z2053⟩,(R u57 Z3002 57)⟩,⟨⟨Z334,(R Z4847 u78 78),Z334,Z334⟩,⟨Z1338,(R Z5835 u124 124),Z1338,Z1338⟩,⟨Z2346,Z7032,Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R (R Z5187 u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6118,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7360,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩,⟨⟨Z882,Z5445,Z882,Z882⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z7656,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4640 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,(R Z5706 u124 124),Z1160,Z1160⟩,⟨(R u106 Z2166 106),(R Z6790 u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z377 68),(R Z4883 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,⟨Z2377,Z7080,Z2377,Z2377⟩,Z3412⟩,⟨⟨Z653,Z5259,Z653,Z653⟩,⟨(R u79 Z1596 79),Z6194,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2660,Z7435,Z2660,Z2660⟩,Z3696⟩,⟨⟨Z958,(R Z5491 u124 124),Z958,Z958⟩,⟨(R u53 Z1874 53),Z6498,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R Z7694 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4697 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1231 u120 120),(R Z5743 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2196,Z6852,Z2196,Z2196⟩,(R Z3207 u128 128)⟩,⟨⟨Z461,(R (R Z4902 u78 78) u124 124),Z461,Z461⟩,⟨Z1470,(R Z5872 u124 124),Z1470,Z1470⟩,⟨Z2413,Z7135,Z2413,Z2413⟩,Z3471⟩,⟨⟨Z669,(R Z5309 u120 120),Z669,Z669⟩,⟨(R u32 Z1620 32),(R Z6270 u104 104),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2683,(R Z7475 u104 104),Z2683,Z2683⟩,Z3753⟩,⟨⟨(R u4 Z989 4),(R Z5529 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R Z6590 u111 111),Z1942,Z1942⟩,⟨(R u57 Z2916 57),(R Z7797 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4298 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R Z5583 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6690 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z4795 u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1305,(R Z5813 u120 120),Z1305,Z1305⟩,⟨(R u106 Z2279 106),Z6978,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u4 Z551 4),Z5158,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1513 32),Z6054,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u64 Z2470 64),Z7297,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3570⟩,⟨⟨Z758,Z5407,Z758,Z758⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u117 Z2747 117),Z7633,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4528,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z5689 u120 120),Z1124,Z1124⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z341 4),(R Z4853 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1346,(R Z5840 u124 124),Z1346,Z1346⟩,⟨Z2351,Z7057,Z2351,Z2351⟩,Z3353⟩,⟨⟨(R u68 Z589 68),(R Z5191 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1557 32),Z6138,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7393,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩,⟨⟨Z897,Z5455,Z897,Z897⟩,⟨(R u4 Z1831 4),Z6434,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z7665,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4664 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,Z5720,Z1178,Z1178⟩,⟨(R u106 Z2176 106),Z6820,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z398 1),(R Z4887 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1395 32),(R Z5859 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2385 106),Z7107,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3420⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨(R Z1601 u96 96),Z6214,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2667,(R Z7441 u111 111),Z2667,Z2667⟩,Z3726⟩,⟨⟨Z967,(R Z5500 u124 124),Z967,Z967⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),(R Z7712 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4710 u120 120) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z5749 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,Z6899,Z2215,Z2215⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z466 u42 42),Z5064,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1476,Z5970,Z1476,Z1476⟩,⟨(R Z2425 u15 15),(R Z7161 u104 104),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3489⟩,⟨⟨Z675,Z5319,Z675,Z675⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6286,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R Z2716 u124 124),(R Z7480 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3763⟩,⟨⟨(R u68 Z1004 68),Z5540,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u104 104),Z6610,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2927 57),(R Z7819 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5655,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R Z6725 u104 104),Z2033,Z2033⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z303 u15 15),(R (R Z4822 u78 78) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1320,(R Z5820 u124 124),Z1320,Z1320⟩,⟨Z2316,(R Z6986 u104 104),Z2316,Z2316⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u4 Z560 4),(R Z5169 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,(R Z6078 u104 104),Z1519,Z1519⟩,⟨(R u64 Z2474 64),Z7305,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3579⟩,⟨⟨(R u79 Z791 79),(R Z5414 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1790,Z6382,Z1790,Z1790⟩,⟨Z2753,(R Z7637 u104 104),Z2753,Z2753⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4544 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z5693,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6776 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z351 4),(R Z4857 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,Z5846,Z1364,Z1364⟩,⟨Z2358,Z7066,Z2358,Z2358⟩,Z3373⟩,⟨⟨Z609,Z5221,Z609,Z609⟩,⟨Z1564,Z6154,Z1564,Z1564⟩,⟨Z2607,Z7423,Z2607,Z2607⟩,Z3675⟩,⟨⟨Z913,Z5462,Z913,Z913⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2806,Z7671,Z2806,Z2806⟩,(R Z3990 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4676,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5725,Z1182,Z1182⟩,⟨(R u106 Z2183 106),Z6827,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3158⟩,⟨⟨(R u65 Z422 65),(R (R Z4891 u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1418,(R Z5864 u120 120),Z1418,Z1418⟩,⟨(R Z2398 u78 78),Z7114,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3427⟩,⟨⟨Z661,(R Z5289 u124 124),Z661,Z661⟩,⟨(R u32 Z1612 32),Z6234,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2671,(R Z7450 u111 111),Z2671,Z2671⟩,Z3733⟩,⟨⟨(R u4 Z973 4),(R Z5505 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z6534,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2871,Z7739,Z2871,Z2871⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4718 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z5791,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),Z6930,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z487 u78 78),(R Z5070 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,Z5998,Z1498,Z1498⟩,⟨Z2456,(R Z7232 u104 104),Z2456,Z2456⟩,Z3501⟩,⟨⟨(R u79 Z734 79),Z5334,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z7520,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩,⟨⟨(R u68 Z1012 68),Z5557,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u104 104),(R Z6630 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2932 121),Z7828,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20929 ok20929)
