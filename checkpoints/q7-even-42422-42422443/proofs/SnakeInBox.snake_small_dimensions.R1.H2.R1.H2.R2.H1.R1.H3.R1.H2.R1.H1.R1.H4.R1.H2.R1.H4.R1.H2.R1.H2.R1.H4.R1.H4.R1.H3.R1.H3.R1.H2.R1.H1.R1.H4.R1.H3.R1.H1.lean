import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31831 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457325) (lf 1153024869035114522) (lf 90119)) (node (lf 1319071) (lf 9060434004) (lf 1319071) (lf 1319071)) (node (lf 1026930679425286276) (lf 126458199326806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803241) (lf 140754334122032) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1253521) (lf 3539291) (lf 7674638258362913259556) (lf 1253521)) (node (lf 3959775267) (lf 6862999530218191224862) (lf 3959775267) (lf 3959775267)) (node (lf 43435743043599) (lf 113258019897422) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 7674485122781442850828) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 86870478979102) (lf 999906882032795708) (lf 1812111379)) (node (lf 131953274978448) (lf 11543461932) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631495) (lf 1022420478901846028) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 7010483402019495477262) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 1026919677798547508) (lf 136901614280873) (lf 136901614280873)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491)) (node (lf 14093884496544902529086) (lf 999907978860085268) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3440955) (lf 6125057710773940551712) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1144031962157006934) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 131956831289446) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3342697) (lf 999895885439959078) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 10603888670) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 1080989262411497556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 6493974566855176880140) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981044251920580612) (lf 94563100622855) (lf 1044957172092174398) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 622638) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 1022413881966198798) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040055) (lf 999895883829346318) (lf 2040055) (lf 2040055))) (node (node (lf 12684894349) (lf 14362402902) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648939) (lf 113262180548666) (lf 103916399648939) (lf 103916399648939)) (node (lf 134705812644037) (lf 1044959918857977888) (lf 134705812644037) (lf 134705812644037)) (node (lf 3416479) (lf 7231844335302459260950) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3227975) (lf 999895885037305888) (lf 1613957)) (node (lf 10847144904496058220550) (lf 125353386279012) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 125351037141068) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1044959920871243838) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 3375481) (lf 8560118009296671146032) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 1144001175227039774) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948559) (lf 1026938371106963542) (lf 16174948559) (lf 16174948559)) (node (lf 974947) (lf 7010609501709550452748) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 125353386082350) (lf 1153049061244076102) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 131948912214062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 1022418280415428628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775325369) (lf 999917874062229518) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696870935) (lf 16644087928) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 1144016568389943354) (lf 12685107381) (lf 12685107381)) (node (lf 131407277777063) (lf 140754334023716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326223) (lf 999902481436082198) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204817) (lf 3473749) (lf 999906880153747488) (lf 204817)) (node (lf 7046832169) (lf 139646903238780) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 126452159529036) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 138003609157712) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3408255) (lf 999913478297354288) (lf 5435957261)) (node (lf 61026049777679) (lf 1080950779504443422) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308436063486623764) (lf 9371981942711529554020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 5682272792713718054926) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1116991671687872519) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 113261777895476) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826977) (lf 846759199962005526) (lf 1826977) (lf 1826977)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507))) (node (node (lf 122606218043535) (lf 125351037075463) (lf 122606218043535) (lf 122606218043535)) (node (lf 13356277955) (lf 13825163342) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 846773493613166640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490079) (lf 6936696432321592819738) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 1153025968546758682) (lf 155659)) (node (lf 2617548835) (lf 136347495596039) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 139652339056726) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150634525732254580904) (lf 1022431476971077688) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646745) (lf 3391845) (lf 1153024869706203172) (lf 1646745)) (node (lf 12550758563) (lf 810734800385507358) (lf 12550758563) (lf 12550758563)) (node (lf 12322920480632667160590) (lf 9371972923417646891086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 1080950780913909790) (lf 1153035866433257532) (lf 10134659219)) (node (lf 12550840499) (lf 11543740460) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 6125057700878335901710) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805797013) (lf 1089612) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 963869284625989684) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876195) (lf 792721501991600160) (lf 1876195) (lf 1876195)) (node (lf 9445881521099734106302) (lf 1153049057888632852) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3195197) (lf 7674584212968361459744) (lf 1597579)) (node (lf 125906229436579) (lf 131950321729626) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 136355548954736) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 138003608993852) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3506539) (lf 8560118003799113007142) (lf 1155085)) (node (lf 103915460059301) (lf 126454441230366) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 126452159529044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789224625) (lf 999887087601975308) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 1080958477495304236) (lf 999907982081310788) (lf 12147957909)) (node (lf 93091568025198314593222676) (lf 737326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691900403601361141784) (lf 1022421578547707918) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16577781975) (lf 999902480899211278) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220749) (lf 1106010) (lf 1220749) (lf 1220749)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497435301) (lf 1022413883442593828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 1153009475603660822) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3457357) (lf 7969822190140798730272) (lf 319495)) (node (lf 15503532199) (lf 1117019160485757030) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 139646433132620) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 124809469526084) (lf 8389533805) (lf 8389533805))) (node (node (lf 711647915559436422) (lf 3473785) (lf 1153024870511509552) (lf 711647915559436422)) (node (lf 8707709976289488486540) (lf 8486430102297896402974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948497) (lf 1144031961553010774) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 999903580276637708) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 131950455947310) (lf 1153049061915164752) (lf 1677910037)) (node (lf 12819308711) (lf 1035945568885194798) (lf 12819308711) (lf 12819308711)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111)) (node (lf 141303956185305) (lf 1153049057485979662) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10551816850382935736334) (lf 1015815) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 13825065036) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1022420480646676518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 999903580947726358) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3424599) (lf 7969930276531855818784) (lf 598041)) (node (lf 12416524455) (lf 6862963501421172195358) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 139646433460300) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 124809469689944) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 3539327) (lf 1153040263674527792) (lf 9731956877)) (node (lf 1450033) (lf 1026907584781385758) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1144046255204171888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 7305586271203111387150) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 12482723847) (lf 12416458905) (lf 12416458905)) (node (lf 1107989973884518550) (lf 125356405981236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14966988961) (lf 124809469149206) (lf 14966988961) (lf 14966988961)) (node (lf 2056379) (lf 6789194534027151147028) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843104918) (lf 136348502523980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 13825441870) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205487591464) (lf 936845486160740400) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277089) (lf 999887088541499418) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 1153030366593335322) (lf 548899)) (node (lf 11476983971) (lf 139647037456468) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 16643981402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 140754334187576) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3359079) (lf 999907979933827108) (lf 1006739467)) (node (lf 33538124898341) (lf 837756397210255390) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609573945543) (lf 1080981565829988436) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419363561) (lf 6493929530858903093260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 1144001175697211422) (lf 1153049060572987452) (lf 10403111059)) (node (lf 1466531) (lf 1144008871808499756) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 140752723214348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 13825064967) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 8486529193584326639668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 1022420480244023328) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 7231817313704694988822) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 139646903238746) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 139654620758136) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 140750105632828) (lf 1958115) (lf 1958115))) (node (node (lf 9731940491) (lf 3441009) (lf 1153025969352065062) (lf 9731940491)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 136347764326484) (lf 44535523155985) (lf 44535523155985)) (node (lf 8892402629997261095088) (lf 1153011673955860492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517438318590189256710) (lf 376839) (lf 8560226106682844512324) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 16643981358) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 1022435872199081998) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295513) (lf 1153025967741452302) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 12483264570) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 1130506871569350692) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 999890386807996438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3490127) (lf 999902482107170848) (lf 1368199)) (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 126450683035724) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613))) (node (node (lf 927828394254614662) (lf 3391869) (lf 7674728336952530599984) (lf 927828394254614662)) (node (lf 34637904994347) (lf 1080950779504394270) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107603027) (lf 1117019159478976602) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1153030365653811212) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 139647037456430) (lf 2214797333) (lf 2214797333)) (node (lf 16577405095) (lf 8322236462) (lf 16577405095) (lf 16577405095)) (node (lf 140202699579599) (lf 124809469132820) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445854497302812360920) (lf 999881590580625428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014166282391) (lf 17046683655) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216607263) (lf 15301640268) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870067985174806694) (lf 1022431475763118118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 999907978994302998) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3227993) (lf 999917875270189088) (lf 1187975)) (node (lf 15637749925) (lf 774706003366477854) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 963883575995449422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 140754334449752) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 86870478667806) (lf 1153024871048380472) (lf 11879456909)) (node (lf 62125695672337) (lf 94564040163372) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110882003) (lf 1022399588180606988) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 5903651735997144842254) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 963872580610506759) (lf 1269787) (lf 1269787)) (node (lf 1405189058262892568) (lf 12080611380) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 2105553) (lf 1022405086678351898) (lf 2105553) (lf 2105553)) (node (lf 1711436586065690684) (lf 1153018271562596372) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1297054836638023696) (lf 139647037456460) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042021443) (lf 15301640276) (lf 55531042021443) (lf 55531042021443)) (node (lf 136905372803303) (lf 972874283179769904) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 1153012774407028762) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 1153040262198132762) (lf 1335429)) (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 131956697071716) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007727) (lf 891816086956720188) (lf 1007727) (lf 1007727))) (node (node (lf 9597722763) (lf 3506535) (lf 1153049058962374692) (lf 9597722763)) (node (lf 33538393350157) (lf 8855274911780210950174) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 136347495645268) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 5903651734897633214476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 11543814188) (lf 1153030369009254462) (lf 14161240211)) (node (lf 1482805) (lf 98962086723630) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1022401787338113038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 7674593210272011567118) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269901) (lf 688135) (lf 1269901) (lf 1269901)) (node (lf 94905178124557991190806554) (lf 9150620987438333214772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 1022431475360464928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304291852528) (lf 6493974572352735019030) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 565253) (lf 3293509) (lf 1153012774809681952) (lf 565253)) (node (lf 8412526040113757855876) (lf 1080989262411497479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 113258019799116) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1022431477373730878) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3391859) (lf 999913477626265638) (lf 1171471)) (node (lf 130304007577741) (lf 86867459014686) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540187664) (lf 1035945568885227606) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 7674638245168773726220) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 117656804573230) (lf 1153035867104346182) (lf 118208171548823)) (node (lf 134702591025301) (lf 131948912148526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117012018962432152) (lf 140754333843470) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164280) (lf 8560181040999756775438) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022421519) (lf 16107044869) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810925) (lf 1144016568389894202) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1022435873675477028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 999895884366217238) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3260753) (lf 999903581618815008) (lf 204807)) (node (lf 3288670245) (lf 131950456045680) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1080989262411497548) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1044959921408114758) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 3506557) (lf 1153029268558086192) (lf 3288473615)) (node (lf 34637904994319) (lf 8855401012569777553438) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1144050653250650202) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 140752387670028) (lf 2056439) (lf 2056439))) (node (node (lf 5972959257) (lf 12080701492) (lf 5972959257) (lf 5972959257)) (node (lf 12819161239) (lf 1144046255204073518) (lf 12819161239) (lf 12819161239)) (node (lf 1144036915261587614) (lf 1022401787874983958) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9445854497302006923448) (lf 6493974571253223391252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122606218076311) (lf 9060384844) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 1015884) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642343) (lf 1044959919260631078) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326231) (lf 1153035863883120662) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1153049058693939232) (lf 1187973)) (node (lf 1400875) (lf 927828389891784734) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 963883578277150798) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 140753059471464) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 10603446279) (lf 999917876880801848) (lf 14027202705)) (node (lf 97318323159184) (lf 11543347244) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 999883789201260558) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579283) (lf 1080966174076698682) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 1144013269854945332) (lf 12416622745) (lf 12416622745)) (node (lf 14564335777) (lf 1022431474957811738) (lf 14564335777) (lf 14564335777)) (node (lf 1720444884832141422) (lf 999902481301864468) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1297054836638023696) (lf 113258758373454) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926681079912863791333380) (lf 1015892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 1044959919931719728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 1153018271965249562) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3522861) (lf 7231979445490303877146) (lf 155655)) (node (lf 1319065) (lf 125353386082388) (lf 1319065) (lf 1319065)) (node (lf 125357547602052) (lf 131955757547606) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063176) (lf 846777891659677752) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1384593) (lf 3318163) (lf 1153018272636338212) (lf 1384593)) (node (lf 11611234467) (lf 98966650126366) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551622) (lf 1144027563506221134) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913489) (lf 999877191997177868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 963857190736281630) (lf 1153029269363392572) (lf 3422724115)) (node (lf 1080961228892078224) (lf 125355869110316) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 1022424876948422668) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 7674566188674247294990) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 1144016568389681159) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614280857) (lf 1116991671688134708) (lf 136901614280857) (lf 136901614280857)) (node (lf 843875) (lf 140752723329050) (lf 843875) (lf 843875)) (node (lf 141304358887647) (lf 1153035863748902932) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3473723) (lf 6789140497428692369440) (lf 1597575)) (node (lf 99517145063587) (lf 125353251864666) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 136354877866086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 972880880249536572) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3359083) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 97318390292645) (lf 117658348077086) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 1117018059967332436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347121) (lf 7010483400919983849484) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840614172431630340) (lf 94566926155820) (lf 140752388079678) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 13825065006) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691760790363645214744) (lf 1022418280012775438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 1153018271159943182) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319053) (lf 737285) (lf 1319053) (lf 1319053)) (node (lf 103916399583387) (lf 12482936890) (lf 103916399583387) (lf 103916399583387)) (node (lf 134705812644005) (lf 140752723378208) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1153018272367902752) (lf 1105927)) (node (lf 10847144907794660253702) (lf 1144039658738401380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 126450682986572) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 140750239850558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113809185431691) (lf 3408249) (lf 1153022671488221232) (lf 113809185431691)) (node (lf 6936768500368374268044) (lf 927828390294700062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 9371972927815693402198) (lf 14027448465) (lf 14027448465)) (node (lf 974931) (lf 999902480764993548) (lf 974931) (lf 974931))) (node (node (lf 14429708439) (lf 126450682675207) (lf 999917878491414608) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 8322187310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 846758100450377748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641238745) (lf 1153040261392826382) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 16644104312) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 8486529196882861523002) (lf 12685107373) (lf 12685107373)) (node (lf 128108608413863) (lf 1022413883576811558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 1153024868766679062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3490133) (lf 1153029267484344352) (lf 335889)) (node (lf 7046897705) (lf 139646433460231) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1144040757645852748) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 1044959922079203408) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3441023) (lf 8560226095687728234544) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 86869740830750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 9372026978707803340900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 5903633721598635327502) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 12080283700) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14967054545) (lf 1022420479572934678) (lf 14967054545) (lf 14967054545)) (node (lf 1007707) (lf 999887088138846228) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592727) (lf 126452763508812) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624713411) (lf 125358150811726) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1022420481317765168) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 999906879751094298) (lf 286731)) (node (lf 11208532131) (lf 8926494804) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 15301640282) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 1022435875017654328) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1646761) (lf 3424613) (lf 7674701308757696561188) (lf 1646761)) (node (lf 12550758539) (lf 8855247890182446678046) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 1035941172315209806) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 7674512144379207122956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 1080950781048127518) (lf 999917877149237308) (lf 10403094675)) (node (lf 12148170915) (lf 139649520484396) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 136355885383860) (lf 7305649321597894688782) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10805797005) (lf 622599) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487979) (lf 9371909858729212428340) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579)) (node (lf 9445881521099733975230) (lf 5903651740395191353366) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3309885) (lf 999889287967440928) (lf 1335443)) (node (lf 99517413531813) (lf 136348502523994) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 16107143280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 1044938474623098940) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 1153022670817132582) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 1144040757645852756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419117745) (lf 1153009474932572172) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810731505810817156) (lf 94566926483500) (lf 8560181070686570725444) (lf 810731505810817156)) (node (lf 103916265447603) (lf 15301640238) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384969) (lf 1022425976594284558) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 1153024868229808142) (lf 2023655) (lf 2023655))) (node (node (lf 1548437) (lf 15301910628) (lf 1548437) (lf 1548437)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705543946405) (lf 1022418281489170468) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 999889287296352278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3490125) (lf 999900283083882528) (lf 581639)) (node (lf 15503515811) (lf 126452763689062) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 1026938369496236108) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7674701315354766327856) (lf 7600770206283894702214)) (node (lf 8707709974640019669132) (lf 9150512888952648220702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823360086160) (lf 1035953265466703962) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 679987) (lf 1153025967607234572) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 136348502523950) (lf 140752388292696) (lf 2214797335)) (node (lf 12819308695) (lf 1117010363385823278) (lf 12819308695) (lf 12819308695)) (node (lf 17114587343) (lf 936830092997951508) (lf 17114587343) (lf 17114587343)) (node (lf 141303956185273) (lf 5903633724897170210836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615255) (lf 1106044) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576082975) (lf 688204) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 1130506871703568422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 1153025968278323222) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3473751) (lf 999913477223612448) (lf 598057)) (node (lf 15637749927) (lf 94568603549726) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1035941170838667342) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 138003609223256) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 125353386082309) (lf 140752387964976) (lf 10805715087)) (node (lf 62125695688749) (lf 1035914784036143134) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788950) (lf 138001326563388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1728691) (lf 7674521152677973508110) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 12483354682) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (node (lf 1777873) (lf 138003608682518) (lf 1777873) (lf 1777873)) (node (lf 1711436586065756268) (lf 7674638249566820237332) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843104910) (lf 8926494796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14161633475) (lf 139651802185806) (lf 14161633475) (lf 14161633475)) (node (lf 108807751488355205353373736) (lf 1022431476434206768) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326241) (lf 1153009475872096282) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 999913476820959258) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 1015898) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 855787289937690684) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 3408231) (lf 1153030367264423972) (lf 1812045835)) (node (lf 33538124898317) (lf 7600896314765679738910) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 117656066375764) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 7010438364923710062604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1144001175226662919) (lf 999906882167013438) (lf 12013723795)) (node (lf 1466515) (lf 1144008871808548908) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 140754333827084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1153011674090078222) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845205) (lf 13825531982) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 8855464075059188760628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930430971941) (lf 1022421579755667488) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067257) (lf 7674539171474529533974) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 106501) (lf 3195205) (lf 7674593220167616217120) (lf 106501)) (node (lf 8412490009117514285188) (lf 139646433181703) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 17046683772) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 140752723607612) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3457393) (lf 999906880556400678) (lf 11610988683)) (node (lf 130304007577765) (lf 927828389892030494) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434513) (lf 1144050653250650196) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107209818288) (lf 7674593209172499939340) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777027746147745798) (lf 1105966) (lf 140752388128836) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 1015854) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043033) (lf 124809469083662) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440164409) (lf 999906878945787918) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18144022454295) (lf 15436128358) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003056068993060733092) (lf 1130511269615927332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 1153012774138593302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3178833) (lf 1153024869437767712) (lf 1630343)) (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 8322236492) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3416479) (lf 7969876242132420296752) (lf 1187857)) (node (lf 26941189349391) (lf 86869740781598) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 126452159529050) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 999913475881435148) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 12080021509) (lf 3825410069) (lf 3825410069)) (node (lf 16577405079) (lf 139646433181742) (lf 16577405079) (lf 16577405079)) (node (lf 122609976598687) (lf 1044959918052671508) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445854497302812360888) (lf 1153003977911222292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282383) (lf 17046757502) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 15435874380) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 1022435873809694758) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 8560181045397803286550) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3277145) (lf 8560262115688654241824) (lf 1253511)) (node (lf 12416589993) (lf 774706005648179230) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 8412679181188222074958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 127558584352872) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 837756396002066439) (lf 999903583229427768) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748167) (lf 1022401787203895308) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 6936669404126758780942) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738740763) (lf 963872583899070522) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308765289616048152) (lf 139650057355316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1712289) (lf 846761398985261082) (lf 1712289) (lf 1712289)) (node (lf 14020088513050675347516) (lf 7969822183543728963604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297054836638023696) (lf 963883579015348302) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042054213) (lf 15435874388) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404873) (lf 1022435874480783408) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260709) (lf 7231916395095520575514) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 1044957169676255258) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 117656804884566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 136354743648356) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 1022425979681292348) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3211625) (lf 6789194543922755797030) (lf 10403029131)) (node (lf 33538124849165) (lf 837756400431480862) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 8322236500) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347177) (lf 6493947545257412608012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 11543085063) (lf 999913479236878398) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 98964368425006) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 999890386271125518) (lf 17114800375) (lf 17114800375))) (node (node (lf 1548443) (lf 1106004) (lf 1548443) (lf 1548443)) (node (lf 105016045559987) (lf 9150666023434607001652) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162371) (lf 6789122477532624715798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3342661) (lf 7231916398394055458848) (lf 1155205)) (node (lf 1368103) (lf 1080989263955099748) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1144027563506122828) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1022435875420307518) (lf 1859755) (lf 1859755))) (node (node (lf 43432789811215) (lf 3424627) (lf 1153035864956862502) (lf 43432789811215)) (node (lf 103915460010125) (lf 1026907583170576414) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226405969936) (lf 1117010363385856086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 999895883695128588) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 6040174597) (lf 999917877820325958) (lf 14429659287)) (node (lf 134702322458773) (lf 8322121774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558312547387064394) (lf 1022405086275698708) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636831121431) (lf 16107217008) (lf 34636831121431) (lf 34636831121431)) (node (lf 1423171021246464044) (lf 963872580879171642) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108203214782563847118798918) (lf 124809469263908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 1153018271696814102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335879) (lf 3342673) (lf 1153025968949411872) (lf 335879)) (node (lf 3825541157) (lf 1144046255204073479) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1117018059967332428) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 140754334302278) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957263) (lf 3539325) (lf 999907980739133488) (lf 5435957263)) (node (lf 25841409253391) (lf 9150548917749667250206) (lf 25841409253391) (lf 25841409253391)) (node (lf 117661905731730) (lf 139646433460314) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023651) (lf 1153049057351761932) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 98964972601396) (lf 5973155865) (lf 5973155865)) (node (lf 16577454231) (lf 102266661453876) (lf 16577454231) (lf 16577454231)) (node (lf 1827033) (lf 1022405086409916438) (lf 1827033) (lf 1827033)) (node (lf 9445854496202495295672) (lf 6789122476433113088020) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031887) (lf 117656804573260) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044446) (lf 17046683724) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500755017) (lf 140752723427366) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162395) (lf 1044957169407819798) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3440987) (lf 999890387747520548) (lf 1253509)) (node (lf 3154485291) (lf 86867056115742) (lf 3154485291) (lf 3154485291)) (node (lf 44535523139599) (lf 1026933971449757774) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 140754334580840) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 10604306462) (lf 140752388030520) (lf 7674638256168252850316)) (node (lf 131953275011240) (lf 113261241024556) (lf 131953275011240) (lf 131953275011240)) (node (lf 122610110881943) (lf 1022413881831981068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 1153006176531857422) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579275) (lf 1080966172666970119) (lf 10671579275) (lf 10671579275)) (node (lf 16711622837) (lf 8486430114392524308532) (lf 16711622837) (lf 16711622837)) (node (lf 17248755873) (lf 1022435873004388378) (lf 17248755873) (lf 17248755873)) (node (lf 14093884496544902529086) (lf 1153024868632461332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 158331889188880) (lf 1144027564110495822) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681115941660810297348) (lf 17046683732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 140749300326448) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 999900282681229338) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286727) (lf 3408175) (lf 7674701303260138422298) (lf 286727)) (node (lf 1319057) (lf 126452763508820) (lf 1319057) (lf 1319057)) (node (lf 125357748953220) (lf 136353804124246) (lf 125357748953220) (lf 125357748953220)) (node (lf 9150666052579048063144) (lf 1022420481854636088) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1646737) (lf 3514795) (lf 7010609514903689986084) (lf 1646737)) (node (lf 12550774955) (lf 810734799445983262) (lf 12550774955) (lf 12550774955)) (node (lf 100949364581849158054887438) (lf 8486529207877977800782) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 1152999579327774732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 86870479028254) (lf 1153030368875036732) (lf 1812127763)) (node (lf 3959857203) (lf 126455380754476) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1130511268005314572) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 999887087736193038) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776331) (lf 1144016568994218042) (lf 102815008776331) (lf 102815008776331)) (node (lf 1116994424494424216) (lf 98964368687156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811075) (lf 1022407286104293408) (lf 811075) (lf 811075)) (node (lf 141304358887615) (lf 999917874464882708) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3506491) (lf 6936714450018637217824) (lf 1204363)) (node (lf 99517413499043) (lf 125353386082394) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 15436054630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 1022435875286089788) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 3391851) (lf 1153018272770555942) (lf 13624369291)) (node (lf 103915728511147) (lf 10603937822) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781587041621250719886) (lf 1080990361923141716) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 7231844329804901122060) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 1026915281966759980) (lf 1153049060707205182) (lf 10182981059645284720644)) (node (lf 93091568025198314593337380) (lf 688174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048106303450790821912) (lf 846754801915494414) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783959) (lf 999900281875922958) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548449) (lf 1089626) (lf 1548449) (lf 1548449)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 140754333990944) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3342663) (lf 6936804522011184791584) (lf 122887)) (node (lf 10847144907794593103878) (lf 1080990361923141639) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399367) (lf 131948912214092) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 140754334236734) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3424633) (lf 7010609521500759752752) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 7896134291938117009438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595473) (lf 1035945570361720918) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 1153024868095590412) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 126452897726510) (lf 1044957173300133968) (lf 7895918115861830975622)) (node (lf 12819308723) (lf 139646433132590) (lf 12819308723) (lf 12819308723)) (node (lf 14967038159) (lf 1022420479438716948) (lf 14967038159) (lf 14967038159)) (node (lf 136905641238713) (lf 1044957168870948878) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636696838159) (lf 1015813) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 9371972912422530613306) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 1022418281623388198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 7231979443291280621590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3359063) (lf 7674737335355692335136) (lf 598033)) (node (lf 11342766245) (lf 139647037456508) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1117024657037197388) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 140752723771472) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 3473791) (lf 1153035865627951152) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 1144001175227154462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1144039658134405220) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 6936651389728249266190) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675349635222) (lf 117659824472116) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967054497) (lf 1022425977131155478) (lf 14967054497) (lf 14967054497)) (node (lf 1007675) (lf 1153009475469443092) (lf 1007675) (lf 1007675))) (node (node (lf 7010483411371519295630) (lf 126452897726540) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161584323) (lf 131955220676686) (lf 14161584323) (lf 14161584323)) (node (lf 108807456308923179341512744) (lf 1130506872374657072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211553) (lf 7231844337501482516506) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 1153029267081691162) (lf 548875)) (node (lf 11476967587) (lf 9060712532) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 15435874394) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052578913616040) (lf 1044959920468590648) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 999903581887250468) (lf 7379454317793767374980)) (node (lf 837764100167843978) (lf 810734802667208734) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609573945547) (lf 9371981930616901648462) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488242360368) (lf 5682272791614206427148) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 1116979578067157022) (lf 1153040264479834172) (lf 12013707411)) (node (lf 12148170899) (lf 94564040409132) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 124809469067276) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7674584203072756809742) (lf 2023543) (lf 2023543))) (node (node (lf 12684894363) (lf 1105996) (lf 12684894363) (lf 12684894363)) (node (lf 34638576115739) (lf 98964368736308) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779)) (node (lf 9445881521099197104318) (lf 6936669408524805292054) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8560027928508030550048) (lf 1597587)) (node (lf 125905692598437) (lf 8926494810) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 1153024869840420902) (lf 9887797105876965343236)) (node (lf 103915460059277) (lf 136350046027806) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1117024657037197396) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 7010501415318493364236) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 102263641554990) (lf 1153030369411907652) (lf 1237015)) (node (lf 101716973740197) (lf 15435874350) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885015) (lf 936826794463068174) (lf 16711885015) (lf 16711885015)) (node (lf 2023639) (lf 7674701296663068655630) (lf 2023639) (lf 2023639))) (node (node (lf 1548429) (lf 15301640199) (lf 1548429) (lf 1548429)) (node (lf 9224218816401005428890) (lf 131953878499386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 846766896543399972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 6789149499130388987926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3440975) (lf 8560118000500578123808) (lf 1171591)) (node (lf 1035920284480454790) (lf 126452159528967) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1080981565829988428) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 140752723673156) (lf 8389501029) (lf 8389501029))) (node (node (lf 927820697673220230) (lf 3219847) (lf 999903582692556848) (lf 927820697673220230)) (node (lf 8707709976289488437388) (lf 927828392979054622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 125352647884890) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1153029266142167052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 139646903238702) (lf 140753059430504) (lf 3825410071)) (node (lf 16577454265) (lf 125351037190190) (lf 16577454265) (lf 16577454265)) (node (lf 14966972575) (lf 1022431474555158548) (lf 14966972575) (lf 14966972575)) (node (lf 141303956054201) (lf 6789077440436839301140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521357615247) (lf 17046683653) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 14362001484) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 1022425978204897318) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 999906879482658838) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3490135) (lf 8560226086891635212320) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 774706002426953758) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 113258019848270) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1044959922616074328) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 131950321729543) (lf 1153049059767681072) (lf 11879456911)) (node (lf 62125695688745) (lf 9372026940224896368670) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713690646) (lf 1022395190134030348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9224480056518695862450) (lf 999881590177972238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 102263507484730) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119913) (lf 131953475846196) (lf 66524279119913) (lf 66524279119913)) (node (lf 2105561) (lf 1044959918186889238) (lf 2105561) (lf 2105561)) (node (lf 14020088513050675347516) (lf 7969786154746709934100) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843072142) (lf 9060712524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8338874188302428700867) (lf 14362001492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 936845487771353136) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178789) (lf 999889287564787738) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 1153035864151556122) (lf 1138821)) (node (lf 1351717) (lf 1080981567239487574) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 17046683738) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 882808887701962812) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 3424615) (lf 999917875538624548) (lf 2885787659)) (node (lf 33538393350181) (lf 837756397747126302) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 1144031961552699476) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074417) (lf 999881590043754508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 1144001175831429150) (lf 1153029269497610302) (lf 14161207443)) (node (lf 12550824099) (lf 12080021550) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6494001589552452780046) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269909) (lf 688133) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 9150611980239078457396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249067249) (lf 999883789738131478) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 172037) (lf 3227973) (lf 999890387479085088) (lf 172037)) (node (lf 8412526037914533249156) (lf 139647037456474) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 113255335444556) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 140754334220348) (lf 1958091) (lf 1958091))) (node (node (lf 11611021453) (lf 3482023) (lf 999907980068044838) (lf 11611021453)) (node (lf 103915728511117) (lf 86867056361502) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 139646433460308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464106941382832) (lf 999890386136907788) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10256777031044749778950) (lf 113258757996590) (lf 999913479773749318) (lf 10256777031044749778950)) (node (lf 101716973625493) (lf 17046683694) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 1044959917650018318) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 1153029266276384782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022454287) (lf 15435874311) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 102262903504954) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074083391570215076) (lf 936838889090973732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 7231916392896497319958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 57349) (lf 3211601) (lf 7231979448788838760480) (lf 57349)) (node (lf 3825541159) (lf 1144040757645852679) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 139646433181772) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 124809469542470) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 3441021) (lf 999906881227489328) (lf 1140973581)) (node (lf 34637904994343) (lf 1144001175227105310) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 1144040757645852762) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 1153035863212032012) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 12080685108) (lf 5972893717) (lf 5972893717)) (node (lf 12819259543) (lf 1117019159478976558) (lf 12819259543) (lf 12819259543)) (node (lf 140202699579551) (lf 140752723279892) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445854497302812229816) (lf 999883789603913748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87421577519247) (lf 113258623778892) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 16107044940) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 122056931565606) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 1153030366324899862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3342681) (lf 1044957170078908448) (lf 1384583)) (node (lf 15637815465) (lf 10603577374) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 8486466157483194499150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 17181728990) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 837756401169678366) (lf 1153025970560024632) (lf 11879587985)) (node (lf 132503030833321) (lf 810742496027377708) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 1022405085738827788) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 7010456380421731205134) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707979) (lf 102260621656071) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405189058262794264) (lf 98961684267060) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2105505) (lf 1022420479841370138) (lf 2105505) (lf 2105505)) (node (lf 1711436585663037500) (lf 8560117993903508357140) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 158331889238040) (lf 1026933973798649934) (lf 158331889238040) (lf 158331889238040)) (node (lf 55531042086981) (lf 16107044948) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 124809469362224) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 7674638252865355120666) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 140752387784730) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1144031962022789206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 15301836900) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1130512370738184252) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3260777) (lf 7231916401692590342182) (lf 11476770955)) (node (lf 59927477723149) (lf 10603823134) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609439662223) (lf 139646433181780) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856721) (lf 7010456379322219577356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 11543830572) (lf 1153035866567475262) (lf 1220629)) (node (lf 33538930286613) (lf 12482723886) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1022407284896333838) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1153012773601722382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 14362386518) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 1144013269855338548) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307766132933) (lf 124809469231136) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195139) (lf 6936696430122569564182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3162439) (lf 7674638256163890004000) (lf 1220741)) (node (lf 56628003282983) (lf 1117018059967332359) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 117653516222540) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 124809469476926) (lf 2056395) (lf 2056395))) (node (node (lf 43433863667727) (lf 3473779) (lf 1153049059096592422) (lf 43433863667727)) (node (lf 130304812884133) (lf 1080950779504328734) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 117656066408534) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 1153018271025725452) (lf 958547) (lf 958547))) (node (node (lf 10671546515) (lf 6040174599) (lf 1044957172629045318) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 963883575726948398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547387064346) (lf 1022407285298987028) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 13872496542763149099064) (lf 999913476015652878) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 34636831121423) (lf 16107044871) (lf 34636831121423) (lf 34636831121423)) (node (lf 1423205656064114732) (lf 963872583160873018) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 999900282412793878) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598023) (lf 3375445) (lf 7305793446681575456800) (lf 598023)) (node (lf 7046766629) (lf 136348502556792) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1080990361923141708) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 1022435876628267088) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 3359103) (lf 1153030368069730352) (lf 2214731789)) (node (lf 34637770743823) (lf 963857189998084126) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933972254741) (lf 9150621013826612281444) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 999880490666328078) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 98961684070407) (lf 10268893333) (lf 10268893333)) (node (lf 16577257623) (lf 7896044232040197341236) (lf 16577257623) (lf 16577257623)) (node (lf 1827025) (lf 1022408384944848918) (lf 1827025) (lf 1827025)) (node (lf 2056315) (lf 6936696429023057936404) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 8926216268) (lf 122606218076303) (lf 122606218076303)) (node (lf 1597507) (lf 13825114190) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 140754334040102) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195163) (lf 140752387751958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3473755) (lf 1153012775078117412) (lf 1384581)) (node (lf 3959791659) (lf 86867458768926) (lf 3959791659) (lf 3959791659)) (node (lf 61028331806791) (lf 1035941170838716494) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 5460875833932270125068) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 86870478913566) (lf 999903583497863228) (lf 1204243)) (node (lf 1080961228892078224) (lf 11543412780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 1130500272888872972) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 6493974567954688507918) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660251) (lf 102263507877946) (lf 12550660251) (lf 12550660251)) (node (lf 16711622825) (lf 927840487606960180) (lf 16711622825) (lf 16711622825)) (node (lf 17248690337) (lf 124809469181978) (lf 17248690337) (lf 17248690337)) (node (lf 1720444884832141374) (lf 999903580813508628) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805829785) (lf 117656804573268) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943860034904068) (lf 14362034262) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835899593) (lf 140752723509296) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 1153022670011826202) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 999903581216161818) (lf 548871)) (node (lf 1335331) (lf 126452897726548) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 14362312790) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 936849884207251512) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384601) (lf 3375461) (lf 999902482375606308) (lf 1384601)) (node (lf 11611234443) (lf 7600869293167915466782) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 1026933973060452430) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992464) (lf 5903624713299868942348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422773267) (lf 1035914784774340638) (lf 999913479102660668) (lf 3422773267)) (node (lf 1482931) (lf 136350985551916) (lf 1482931) (lf 1482931)) (node (lf 135804653068487) (lf 1022425976460066828) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114357) (lf 1153009475066789902) (lf 16712114357) (lf 16712114357))) (node (node (lf 837756402512576650) (lf 622597) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 1144013269855010868) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 1022408385615937568) (lf 811043) (lf 811043)) (node (lf 9445881521099734106334) (lf 140752387735572) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3522875) (lf 7231862355198526914592) (lf 1335435)) (node (lf 125905692565667) (lf 126452897726554) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 139653412798566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 122058407960636) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 999900283486535718) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 125354929586206) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 1117019159478976596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314353) (lf 7674566187574735667212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925139) (lf 1026915279751708679) (lf 7674737355146901635140) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 14362001454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 1022420479036063758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089207) (lf 1153022669206519822) (lf 2089207) (lf 2089207))) (node (node (lf 12684796045) (lf 737287) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 12482986042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134706081079461) (lf 1022408385884373028) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 999887088273063958) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3375437) (lf 7674674284960909033504) (lf 188423)) (node (lf 11342766243) (lf 1080990363466727526) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 8322187340) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1022431477776384068) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124955787) (lf 3449251) (lf 999902483180912688) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 8412643126002923978782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948553) (lf 9372026971011221946454) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 131948911902727) (lf 140752388227152) (lf 1253401)) (node (lf 12416606359) (lf 117653784674350) (lf 12416606359) (lf 12416606359)) (node (lf 17114587351) (lf 1022421578950361108) (lf 17114587351) (lf 17114587351)) (node (lf 136905641107641) (lf 140752387686414) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551816850933027127310) (lf 1089660) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 103916332548268) (lf 9372026955618059157562) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805189808295) (lf 846767996055027750) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 7674701301061115166742) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3408215) (lf 999907979665391648) (lf 335897)) (node (lf 11879653543) (lf 6641602572536254922782) (lf 11879653543) (lf 11879653543)) (node (lf 113263322349706) (lf 1144046255204073548) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584210991) (lf 140754334384208) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 3506559) (lf 999917876343930928) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 8486529181489698734110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1144040757646032998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7010438366023221690382) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 12483338298) (lf 14563877013) (lf 14563877013)) (node (lf 1107989974287171734) (lf 12080332852) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 17248805073) (lf 1022435872735952918) (lf 17248805073) (lf 17248805073)) (node (lf 2089211) (lf 999890386673778708) (lf 2089211) (lf 2089211))) (node (node (lf 8191075032088930599054) (lf 131948912148487) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13624729795) (lf 136353267253326) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 1130511270421233712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244321) (lf 7674566195271317061658) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 999907979262738458) (lf 548883)) (node (lf 12013838499) (lf 139646903238740) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 16107044954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 140752723574840) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 3506533) (lf 1153025969217847332) (lf 1138699)) (node (lf 1417261) (lf 102265185058846) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1144027563506499662) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 5903633720499123699724) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161191059) (lf 86870479306782) (lf 140752388063292) (lf 14161191059)) (node (lf 1532083) (lf 1080958476085723180) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 999889286759481358) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319067) (lf 13825515598) (lf 1319067) (lf 1319067)) (node (lf 32439015923739) (lf 1144013269855060020) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859747) (lf 846764697520144416) (lf 1859747) (lf 1859747)) (node (lf 9408965512754617893054) (lf 7010456384819777716246) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3547567) (lf 6789149504627947126816) (lf 1597603)) (node (lf 125906229502117) (lf 9060712538) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 16644014200) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 1130531062436134972) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 999903582021468198) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 10604216350) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 1144046255204073556) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014896) (lf 7674584201973245181964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256524826167014998022) (lf 1089582) (lf 999913479639531588) (lf 10256524826167014998022)) (node (lf 101716973740181) (lf 16107044910) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 1022431474152505358) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 999903580410855438) (lf 2039929) (lf 2039929))) (node (node (lf 846764701211852940) (lf 15301927012) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 1022420480512458788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3457359) (lf 1153022670414479392) (lf 1237127)) (node (lf 1384489) (lf 126452897906790) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 125351037190220) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 140754334285892) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394321764486) (lf 3375485) (lf 1153025970023153712) (lf 927828394321764486)) (node (lf 26941189349415) (lf 9371873817837565493278) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 1144039658134208602) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 999907978323214348) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 139646432821255) (lf 5972893719) (lf 5972893719)) (node (lf 12416508055) (lf 126450683035694) (lf 12416508055) (lf 12416508055)) (node (lf 17114587295) (lf 1022435872601735188) (lf 17114587295) (lf 17114587295)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521357582479) (lf 17046741118) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705567) (lf 737356) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076843046387410583718) (lf 936839988602601510) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 1153029266813255702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3211609) (lf 1153035864554209312) (lf 1106053)) (node (lf 12416524453) (lf 774706002963824670) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162573) (lf 1144027563506171982) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735119) (lf 140752723837016) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 86864505847815) (lf 999902483717783608) (lf 14026940559)) (node (lf 62125695688721) (lf 11543101484) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419007622332438) (lf 1022398488668962828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 1153003977508569102) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 102263507550266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 136351522422836) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777825) (lf 140754333909014) (lf 1777825) (lf 1777825)) (node (lf 1711436586065756220) (lf 999895884231999508) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1318945) (lf 139646903238732) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 737364) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1130517867491098672) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195173) (lf 999890387076431898) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 999917874867535898) (lf 1204357)) (node (lf 55528894308389) (lf 1080981565829988359) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 126459138850916) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 1022424880169648188) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 3457383) (lf 140752387866660) (lf 1812062219)) (node (lf 26941055082509) (lf 8412553054010376405022) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 131948912263252) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419363505) (lf 1153003977374351372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 810742499852582956) (lf 999907981678657598) (lf 12013756563)) (node (lf 12550824083) (lf 963869282075574318) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 7305658328797149446158) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 1089620) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 8855473082258443518004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 1022425977802244128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249018097) (lf 1153006177068728342) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 303109) (lf 3260741) (lf 8560036935707285307424) (lf 303109)) (node (lf 8412526040113556504708) (lf 1035953267681312868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 963883575726948428) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 936853182742134846) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3359091) (lf 1153030367398641702) (lf 774698310208405636)) (node (lf 130304812916909) (lf 963857187447865374) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901283135817486237712) (lf 1026938369496268886) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818463007429755056) (lf 7010555458514021908492) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671562903) (lf 117653515911175) (lf 8560226107782356140102) (lf 10671562903)) (node (lf 134702591025317) (lf 6040420398) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 140752723230734) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 999907978457432078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636831121435) (lf 15436144742) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860077) (lf 1144016568389828666) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 1022431475628900388) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 7674638250666331865110) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139271) (lf 3244369) (lf 7674701306558673305632) (lf 139271)) (node (lf 7046766631) (lf 131950321827952) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1035953265466703948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 138003609075782) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 3473789) (lf 8560172052492199690288) (lf 2214731791)) (node (lf 26941189316623) (lf 963857187716382750) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 136347764326490) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 999917873928011788) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 12080021511) (lf 3825475609) (lf 3825475609)) (node (lf 12013854871) (lf 126452159529006) (lf 12013854871) (lf 12013854871)) (node (lf 140202699514015) (lf 140754333892628) (lf 140202699514015) (lf 140202699514015)) (node (lf 9187586568371679461560) (lf 6051252713483388846100) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014032031895) (lf 8926167116) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866527) (lf 16643981388) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 124809469280294) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293463) (lf 999913476552523798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3359067) (lf 140752387833888) (lf 1646727)) (node (lf 15637881001) (lf 86866519244830) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 17181925598) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 10604290078) (lf 999907981276004408) (lf 14027071633)) (node (lf 132503030833297) (lf 102266124582956) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 7674539167076483022862) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404224882845061103626) (lf 102263641817146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622761) (lf 98964368621620) (lf 12416622761) (lf 12416622761)) (node (lf 17248755921) (lf 1022421579353014298) (lf 17248755921) (lf 17248755921)) (node (lf 2089087) (lf 1153022669609173012) (lf 2089087) (lf 2089087))) (node (node (lf 158331889238032) (lf 1035941173053407310) (lf 158331889238032) (lf 158331889238032)) (node (lf 97926090784102505085681668) (lf 16643981396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803301) (lf 138003608895536) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 999895884634652698) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1153049058291286042) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1144031961552699399) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 139653278580836) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 936852083230507068) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3309929) (lf 7674638259462424887334) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 113260301500446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 1035953265466703956) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 999883789067042828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836929063844724740) (lf 94566926090284) (lf 999917877283455038) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1080966172666970158) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 1022408384407977998) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 7674638246268285353998) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319061) (lf 14362001415) (lf 1319061) (lf 1319061)) (node (lf 105016045559963) (lf 12482871354) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132901) (lf 138003608764448) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227907) (lf 7010483406417541988374) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3211591) (lf 7969786161343779700768) (lf 1351813)) (node (lf 10846892702916925472774) (lf 1117018060974129252) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 6040485964) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 138003609010238) (lf 2056363) (lf 2056363))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 7674674293757002055728) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 86869740716062) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 1144031961552732246) (lf 132505178595529) (lf 132505178595529)) (node (lf 958515) (lf 7674674273965792755724) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 9060433966) (lf 140752388145222) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 113255738097710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547386998810) (lf 1022408384810631188) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 136905775456441) (lf 1153035863346249742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 17044242358287) (lf 16107233392) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 102262903619642) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 140752723410980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293455) (lf 1153022669743390742) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204805) (lf 3424597) (lf 7674728328156437577760) (lf 204805)) (node (lf 3825606697) (lf 1144050653854679160) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1117019159478976588) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 124809469624400) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3383707) (lf 7969930285327948841008) (lf 3288473613)) (node (lf 34637770711055) (lf 1026907583170691102) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623812) (lf 1035953266943115364) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 1153002877996924942) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 12080218164) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2105567) (lf 1022413882503069718) (lf 2105567) (lf 2105567)) (node (lf 1024123) (lf 7674566191972782178324) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 9060433996) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 117661569302606) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1022418282294476848) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 1153049058022850582) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646725) (lf 3490139) (lf 7010555471708161441828) (lf 1646725)) (node (lf 3959808043) (lf 1080950779504082974) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1117005965339344974) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 5903597691702104670220) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 927828393717252126) (lf 1153025970828460092) (lf 1543675923)) (node (lf 131953275011216) (lf 117659287601196) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311441649815) (lf 846753702403866636) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 6936696425724523053070) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 102263642095674) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 98962086985780) (lf 16711622809) (lf 16711622809)) (node (lf 1153043564894748832) (lf 138003608715290) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 1720444884832075838) (lf 1153025968144105492) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805829777) (lf 8926216276) (lf 10805829777) (lf 10805829777)) (node (lf 109964384813188) (lf 125358687682646) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803273) (lf 140749300523056) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440941) (lf 999902481704517658) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p31831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc141c88827105e23a43c047efa4be1b8436c86330ed21b443f7919124ae17dc35786ad0b5a1d4c2d7827301f20104046919900a6172c4e5896b136e372c1db83b5123a08bc4ac4dcb9c5e372c2dc8e1ca4af497c319925724b609cc30086aea4bf1b6431986d10bfe1ab492ec4510ea1496e8c887ef24be30743b48e3524b60bdc92e525fa3221fbc31f86330ed21acc60e8e3524b603cc164925d97520edc581525b935626bc046525981ee023292bd1910fde1b6436887530c0217fc71a925924ae0ed460e52598ed22ea292bc6e50da22da419f8c1d007a18fc1db89af1606023417b9255816a0b228c8c7ef0dca1b643b486d124a617dc71a91910eaa38440b3833f1aae0c745b451918bee30742fb9190a4a71b64368875102da1d4a8c8d191076a2ea23f7c6d10db21fbc3aa92518ab639da511ca2514460232923d1930f511fbe3f7874f0bfe491c7388bf10356355c26e8e4f080b010420247ad8f5a048445587c8a36b14a403691b510e5226e3d588bf10ad1fbe92386d90c661b44340872f0d5e1ab43a8827301f211440b68e7b24a20a3c15a82af1a263704019825d24a617ac44d88cd0fde08741048ddd13564662929c4350876396c727805300820232928c76906f60f1a3f8c8bf0fe1491e37086330ed21b442fb92470d5e16bc15783c6a49f03bc046524d835a0b1a925c16d0119492632a8b02a48f1b8436c87070bee1d4c19985aea48b456c37d86130ed5150e1ca923f0a85490e1b48361022205840a2524182fa0eae1e183aaa47f209c4178880a47b1d9c391867b0f1121a6463886890a32214428523b82da09cc91cc0f9011948de4178826912f22d444b523588421722919c8dd103a1dee3b0877b0d8a0e42918d17f119d47462c191d0a45f1c543348778a45b03b406551ed881616ea3d2c7a523d91816302922b84e60e12914c44f01191f6e46587daa44f1fa4912d1b500d9488e3f38815917e205240cc883103148862e18608a43f198c3bc521d914e189290dc6770f0d2e0e392878691a31bec5c147a18f42234290cc4af0d15485e18791d8a3bf1d8c22e865323bd48560be82fea4234844434487791be21da8f6c7630a7e14f430d91ec8eff1d843bf52138cde1dfa3d2c75f11ba23843d287a1119e21e429f853d0c261af43b551c98ed20c3c8e442ff8ed20c3c1e983a885f70bfc04182fa8a2f1cb40a183688a23145c36e8510a423231c471520f88ca118c018520d8ec21dac905d1d724131d8438a86690ef516fe2c185bea40f162c33e84210e5217423bac6530df61dd2902c26b04ca16ba901c58b0b1e0932451c877114614ec3638624a4031e944518624a3ff1dcc43fc625119e237c45147a38f4621fa8fec65323f71d848fb876b23f3233c3d2887711ba45d28fbc45f0cde1d8435c86bd0ef245f429d51f591a621e28f9c77922fb45f443c51f18baa16f28f7d1d511c547b63618778a3d716342c78030a3d31c5c3bc51e791ae212645a8848a3cb1a248f1c8d111a622ba8f0c45d0ec2477e47087a110f223743d288cf0ed61af429d51dd8cc6476e3b0877aa3b31cb40a18362a3af46fc46e51d5918e2252171c27b05d60b8a8e9c3c3074d22964528624a3a3102c2df51cf912e22d443551cd81e20c028e5c62510fa22d445351c987a60e9a8e3c4cf09d11de63b08778a38b05b41c251c382fa0eba8e0c877237f237c4674807916a201a8dec76104fe0f341738781100e22d447251bb81a2033c0128081028946e6084812aa36f0dd40368817236b22ac3d651b386261bb408a8362a3630f8421245c180a2170412651af807e09941058234a35b00e40aa84dd024946ae0a88101023e07d48d4c7c5234f23343f2410f81ba07c2086c10f021a1bb28d2c001000605da8d1c309074d4686396814489f30c1c1b14493888a124c26544f189e213e43765073a34241cc21f9068a343110421e906ca33f00f40b2808ca33b162c2e28642a337082c11982310e120cfa832c20b0465417e13382650589417682e8431085e417a82ed065086e4172816c769050a190a810d021206e0944816502184ae0974810519980a209a4046480984be0dba283c8cd1011140628385010dd9465e02984490119465683c868520dd06860ce81a10685464e46687eea3230e0c2fb8b68907b232c41e518f8ebe462c29f839310ee1afc8c6c7a5119e1dca8c5c75f103a20943d287a3119e21fc29e853f0d7a184c3b95189879602f40e35187850a0b2c0cc83aca30b114c04651838df61d8438b84cf0c2318443b988cf0f4a207445b83910c421b32308c6110c2a1b341c888bb118e20828c0c84b0c4a1e8c45445318e3e14c4287517f91be20728bec7a111c1459e2c087010ca2459a8bdc1430a2545e62c485aca2ef1cb437651758ec219bc22f87790d8614ea8b9c44d0ea145c60b98398a2df1bf432a83b90ed945b63b0877d0efe1ae4307876ca2d7238440fc8d3103d45a61828390a2cf08642cd51658ec221dc43c87a50f42233c470876b0c1e1de21d5c2850755458e0b9827f0a7a1b2c1cc51618ec219c413d877b22bf189447088a591a622928aec6f10ca61db28adc76322b3134429d515787c2110c3828400a2ab1d8c0b98394a2a7237c46e515187ce10aa8a7c7270f1d321633086651909181604080870605180e301808b0c09) (ReplayFast.packedGroup 6 0xbe46d8806f078e00fc48c83b904324222037c07900fa0be432685810dfa0c3c68289cf12320ee410c892f136619c413d871500de0f241e888f7238618dc35785d30b32221c44588df118e22443ff85bd05aa0a7a037c64d0ebe00fc037908e8f0319e426086b280df26cc38a892f0ce201f40378019049a160403c801507a6032447b89230ba6166444388df11ba1e02491c9b300de006c01f807f0d5e19e44c78425017a248a6d8c5f10cea1aba682c3d51145292e13191b68dcb271c32687210dfa1d7c08786e51146273c4978d0512ce0ed413f8305079a292a6d2c4d30a7935263b691bf2465213e45a884e9a0b0c3c14291d28dcb271c1e4864d0dfa1d7c49786e512ce0ed413f830514970e4440ed18d103928b63af920b0ed9283e26e927489e713cc37649dd8e0e2772474c8e924111b9601d803f0dc9282e01e803f06120f041a14a05853e222c46387fe93ff18dc35949ef900e208a4f5c40b2251278e2a2857e93bb00f401f830706f60d024ebc2191b5d27561288dd892fb49c403649239e123c442dc8f0a923b01b493880ae922f19e426086ac8dcb0a1437248a780f201f417c48a38cee1e2244ac6750b95213638f852d0ea11d762c4875c8fdf2254463884c8ee70c3c1b0475d8e0a17dc2d646e587860b2a087c10f007600fc48e87ef0c7e245c35482c70be216043b3875d0ed2228c32786e5145a29844be8a4b1256117413e86690c4a229c45a887d22b2282a372c64f0ba616043b3875d0ed21be43728772911b22d444648a393de278c4b689eb123e2774334827d0c9a1be41db84c113aa117c8c688a2922f3694087477392de248c4eb8a0f140a27fc1db827d0cd211748ff46e58df2193401e803b007e01042c0875d0dca1b441fa85971a0a35246d9888b118e23543b983b105360c841a189169b4b00ec02089891a27399c727846d1a2535be2a6857e9aaf1d9c3b483da93e719a42dd487190e212e244dc85911561fa23d5c8bf0f5601b2438c85b03e620b43f547c589721eee44d806c8f6729d40b5c3cd151d043e3e286d10db2497c48e86010c66466435987ef1b6227cc0b585f10ba616443ae86e50d021cbc7338da50f661d3c087808d0a66058c0b38d571bba396c21891ad006a35bc0238e1102ae399c0728871051e1eec10392731b82096c18f924780da491c10d52738dca1b648d78364a35b1be4326858106820cfc10a83b10b321db4738c88b118e2352438c76910e137766ab803501ca109c01783e11c9e10dc3dd4871878e49ec71a47bb9ade011c7088157049a377412a91b6821f38440ab8e6701ca03c40768d131a720244022887101821eec46587e3021d21c63b38769036206f41ed8e448f67399c36886d902d63694072872f0eaa39c421e81590972215c4298855117e232c46688710f761ecc294852709ca46b421383e11c9e00e41fa84dd1aae467c0d480ed1a2634e404880aca35b13943b3863d0c66396c02584e71ade39dc0b0808d01e203b46898d39094a02442ac81b101811f1636886d924be2474300863323321acc4f9816b0be21a0439784771cce369407292730eaa39c40ac87c508524a04076927e8f8b399c738843d08ee1b8c36c84e50a4e21c443788bf119a215c3e284bb235a4a0428a80ed2363058404651ad884a46c40148e4f08da344c07880b7035a0ac40d48e351b82355c19091aca4e749cc299808d01da4a0427b8e76a4e711dc214928101da3872928c1f924a2149a0b5c16b1b961d523e7c8cb0f9d387629b808c9b9705a470e49f38c6618f40268053094a372c3a79273250227ca45cc8d311721b32940ce671cb611fc69c49f38dc6013c02986d90a2a27cc73884e71cb549ce0278d6ea333247492f9273233149ee93d8af7076a2bca93dc3b707722d6a8ccc6d90da246643aa86a90c0249ec93fc37f01191eb63d6806ca4fb07cc8e7d1cf0fa549ee7388e010dc61b64027804d00a2014c6b78d391bba396c28a82d709ce24e293ad275024249e64379277919a1f12939d25f0fde24746d891990d52174c06980f301ee03bc93945078f66141c1795275887214a2939c6f90c9a16043ae8e011ce236946898d3902b200cc04880450ed6235c45a888d0b32165c12c8297087201b405592719c5e1ea2937c871117e49b63f381faa3331d3c300926d1b97014402786d90dca0d926d8c91d0c02497c37286d90c661b446d886b323321d546e5926c9017205440551a7a34e1eca575caeb08162b32936c53724c549ae5d8926998660f345995267809e01441b45199923a180492f926706fe4662933c6331b62499626486b29177231c45d86cca4c713240465261a49a0b1292dc8bf10e1495e3f1925391961eea928c871239f22fc3f34db1923a1fbc92f86d90da249443aa837f0c021b64368875506f636c48ccc9cb011936c62c8876905ee08e45d88769078e2c245b883b3043236c28c8c71909d2473c2dd4e7b90aa38be46687b282d705ac70ec0f50119372e027805106c924763f7925f0dc21b6431986d10d5e1ab43a9925304e603e448e8e1d011a466402985cb1b96293a48ec91d1c3b00fc0208e7b1b821654727491d81f21b4436c875324a624726e5ce7b1bba16e472d491d8c661b8436c91990b9609cc04689b70ece274c38a86690ed225ac3ae8933079a09fc1bd8959076a)) (q (ReplayFast.packedGroup 6 0x4a448b852cd845e0cf28d6c8e123ea45c28a6d1ad22994b2e8e0876ca59319543b648bd84c6095445e48d3a3ea1e8446952c780520322962c707067d4b0e09987cf0f3d4b0604f922ca57f027c06552bd8e361e1a95dc5972573137c431888ea56f194c3b552b58de24ace32992a9256347043b552af81de033a956c84f10f94aae33f8b82a553134c953c45d0a754a9620385baa54719fc2a58786a5433c1c0dd8eeea53f09b411c529d84ea181a94dc45f0a754a4626f928f90be21ea939c45d0a7d4916329920ca4870fd42cb521d84fe0e628f6c2750c15478638d91bf8cfe1e1a8dec0ed019d46ee13d88a0894718d425151ada1f61cd48a5519b87c2109a8c8c2db1141461e28e8736a2e311748ad516980964a4248ec0331239458e3af91ac8a871d942a151598ed2461a727c3cb22c518463af86109b9701349474da58b1246fa299c0730a653416189915893e7160c8c848dfa4ce490a469c75f2489233601f919a8b5b16242d648cb8e3247b2463c64923c1231633891bc917f1d948b848bd8b0649ca45bc72d22d122d636e8e4e91671d9c68246e58eca1b92455c58313e522a61398dca913b1d846d242e38cce0b8a448c04f23750e563b283948b2f16042cb411f806a047a2ddc5830b75087601b821c843f00dc10f421b806e086a1fcc03907f10fde01c83f687f700e41fd40ab806602aa056c033015902be01980ae8267011c0994131808e04c209ac047026904be023812e824700d409140bf808a02fa060c045018109060248240847f012411f424580920912092c03502490ff601c83fc844300dc11042438092090a090c0350241103e025840e8823012c208440d809610323bec7610ef916f62c185bc9113234c44447af91be1eba442c8df1121219646f8864906f22ac41b47f391561fca3dbc8ab0f6d2166455889c901b22ac406484191562162009c8bf002520d645f88348fa722fc3e947c7917e1f1a417c8bf1081200e417880290db22144364863910a218a425c88510951f8644287e0914322d490e489f916a22ca445c8c71189203e463880e90bf231c42f483b918e222a416c82d1075220e41688a090eb20b443a485b905a216a422c82d108920ce441889e9057220c41547fb91061fea3fac8830fe91e76466879c9053233441947f7919a20a23eec8cd0fb91e6e465879a8f63232c3fb46cd917a1b323d7c8b70d991896454862480db1ec403647a98f5e01b23d3c7a900d91e7e3d3806c80271e7c009479d8f3a004a94cc3f50c9e1bfc23a80a9059608542cd51f18cc2160c8f85297879e05cc1c986cb0ec20e5431186c50c3a476c43cc8e111a621e42a052138ec2484a1c8c76507210e663b2839887271d941c943978eca0e5a3b5c75f0ed51dc63af8770a2bb1d7c8ae453f8ec614fa29dc7630a7514f63b1853c8a831d8c2a045998b0216622cdc5810b3523a632d88e89b831d9c6e048a38ece228a916c04d245922562c5889487571da41d552418ed2490290dc76724352e0e3b38b82a343013c8d045c184ce1702902c589240946e601e91b8a52b19bc8f451a38ed2468a832c26520c90936028824c884f014c213442b80a610aa212c0530849108e02984228853014c214515180a645423c5c7670f151e263b387888f1b1d9c3c647878ece1e1a3c7c7670f1d453e3b3914e846700fc11943af8ed20eba109c58f04250fb62c683ec819b013406640d1809a03422e8c58b0ba105160278144819f013406740c9809a0322065c04d019502de01d80b6825700f409545af8b1216ba2d9c5890b65173e2c585ce8b9b162c2e645cb8b16172a2e4c58b0b9108c601f8230847300fc11c4235807e08d211bc03f046d0ffe02083fe880701042014401808210021d3c769074d0ea63b483a8875b1da41d6516f8ebe45ba2d8c5890b6116d62c485b4a4bf1d7c92f51ff8ebe47fa784c03f1e111d7632c875ca407014490151578082455a758c299052a3ac23cdc79b00254a4e23b84b8a52310c43e2528f81920284946c0a30c8540e6036811f24ee1ea27f8cff1207206d478e528b9e9206d480f528998562ccc1758b08a50f109c2c683e90dd94a16376811b24fd4a0e31d828b05121bb4940c4d709b200c293fc63b24fd283e0aa8039141d49fe31c80a723d549d61f58467004a136a939c6690b7949c636986db0ea1497e3b18765177d48d638285f70ea148ce3288219053d482e18783d30a2d47fe3b1876119b5474e38f86790b1617c491a51c380a614428dfc58f0c7608d4163517b8b02160c66f48e985ee23a28b9c7150e2e33128b4c54922f53c461bf8f108b5b1c148b985ac8eb704ec8b44533827214cc3ad51b78ce219a45ab475b8e3e1444289844507d210923acc7590d9e1d6a8ccc465018e029a70ec5351c3946360b181610ea945a62998510a2b3499c0158111049a0da2788c37d01193c2e8158f63063e412a784c075004208d2474c679098a1aca413c827105e23a240ec75f1039396e1e686711a931d7c6a44e4f8daa13d43aa4e118df219343b6c75f0ed90b562c582d49bbb0a141634dc18e36228a400c8b5100136ce8448f7b063e43c2491c45f22b501be03789dd12a9237633c84c109511ffe3ed81768edf1d7c3b746e584fe45a216ac5f10e3a2252037c0410eba26ac39089c7063201e403e810f0dca) (ReplayFast.packedGroup 6 0x51d621087290a1d49b63d5926ca7031c849c054738bbe1cda977d13325de452a9c0c769270151c6471888b0e6d51be1268360a8db09b417c546b8aa6050c288546981f20be2a33c30f074d51962f686750d59518e33b8b82a8c34c241ff83e10a1d223e446887c9097165c238884b111d517e1388238a8bb113c202545b909e120aa2cc7670e4e501aa2bc27d072151562ef8596911322244615453861a049c19f5451859a0b241128287006113e6390837b09f1513e8a98778a89b1bf4a25c3b50ed94ce632e9338a6ab1da49aa54498df61daaa23c3d902895116300806f0119510e18f821aa8831d3c3a0834f0b9550fe08a81130dd91f0642287c0a87b058c27f81448247137407f8122a8770c5414483aca873047c1b788190f9550de3e7812f286b06c40645433806603843cf543181ba00cc02380ff0f5950be34e86930c8549be035806700c649bc291542d866a04aaa15c6590c1150a62b6856b0d65509e38485b4a84b21143ec44a989ba0f7c1fb44a3894612a2a11c04b008e3f42a10c67b0f1d507e1fb87b9905a1ee2a0ec7070ea14e660439398a83711242145419905a1f32a0bc26d05954f8632493e0a82b10d43d5541381160c02a08c30727bd0d9e12d8037008e0534912435f86ce1b7c1af540f82aa03fc2738132a81b125406646cd912e1b329eac0e927a9502e2d28400822f045c376540981fe0482a03c3070dd9083e1078234a80b168c11a54038436464c4098808a803047c00480aaa7ff0d4c1a386eca7fb0d5c37653fb8f6a02aa9fcc10102414fde248850908454fd610f93f384821fb63d887eca7e31fd43e553ef8f9e04ca9d3c11f274e04c29f6c31300614fae04c80e901954fa637486db06c91dee3b293e91142208c472877aa7d31b0436493e7a3b64f968b58390a7c709b411a53e1a3ca1daa9d2d20f27494f7e3908360a453010491453dd887a03943e253db8b4a10129ecc76927af49ec5b88b0907662ec29eac099016d4f4e4458738a7a32c1c1db8baea79f134c2678c9aa79b183c8ed53cb8d8a0e429e4c34d069222529e3c105025d4f1606c80d720794f0e04b80c09dfb039406d8efca1a710f421b90d2a7831cac2e84e539ca6374c2dc8e6ca77f03b46ab8dca8bd71ea441985eaa77b4a0428953bb8e2a48248f788aaa773046c018519b8886466a9dbc20904354ed61588232a767354c1908dbca76303b417c53af8ed20c3c8bb53ad81d6033a9d5c67d049617429d4c11f274f49dc3e853a58cfa190a9d1c67123b53c060df8f00a7431bc43b7539f8df64b229cec30f07aa4e143c4535d8c9e4d729cdc7b70f914e660408300a72f0fa426d539588ba11d29c9c70f0ef94e4694183a6a6d31c849b4538f8ca61dc29c6c11102894e2e30d853aa58b0dec9625389850a0f0c1d3538791ce23643bf877d0c1e1ae43b547898e4e0f543c453858c6e0eba9c1c27f22a94e0618786eca6d31c1c9b4537f8e1e4d3a9bbc8810f4648dc4739376a6fb19f439484210b914dee10c87010b314de61e8877ca6ef0f3c3bf877d0c3a1b141cc537587a24dc29b9c3b50dc94dc6338877ea58b0c1c962536f8df61dba9b6c71111754dae188824c917f0f2c13f88bea6d30dec3aa5367860e0dec19e53658e121bb29b1c0dd015d4d860b98396a68f0f541878727268e1e22587c653161d4d7e268853ca6bb0fd42cd535b845e0d0a9acc3c123454d5e1e09336a6ab0c2494191a2a6a709b4180448988be19cc2445351a41e190a966c70925994d3e3b591d70ef94d3694183aca61719f4985534b8e1245e230fc61f0a754d2605e8f47259e40729a3c637268b0ebc0cd83a6a6871c6c3c55341813200c299fc6550ed54cf6329876ca677194c9655339845e16ba587c655161d4cde18483a8a37719cc8dd53358ba6172a172c0bd0ce60b92999c6f10df632b2998c7af119d4cbe36388a0a44f489c0f84c9189a61344648532d88be02f43398486a657185c3bc480b90160bca994c41d00614c9e184833ea5af0f0c96b42bd857a190a992d2770f4d4c8e117865d0b694c8637d92b7238245c298fc4cf09bd4c7614283a6a6370c2437647bb8f7612da98cc7a311ce1df298bc70f0de2459298ac8e126271e843b553118c9a1be43b5530f81420342986c28523454c0e2689302a6171084250530987ca0ffa983c7230cf61e1a8b2d1650a76184c30d876b23ae1de2381c70311754c0e37d88d322ca14ec4709302905f20bc42b5305a2a614ec981c61b0ef121961fa864f0dfe133c26f886110ba2234432859709d24c062e984070b914bfe28d8736a5fb475c3b652fb841e08c2431c86311b10e4e18283b507254be61f0842287271db491883928bfb1bc438992d50a3a456c203887b0bfa172297bc6f309a6147494852f58cf61c8c979c5d10b9209ac30652f1833203ea977c4dd1f0d4bb63d188e7245d4bae8fa853aa5d31bec95b52e787ee20b403652e59b961292971c8cb0e6e221446045fd9116174c39b45ad8bfa16b2970c761079e0c148ed88b911c14a461fa9290a5bf027c06452dd8f42230a96dc2770c0d4b6637985d70e714b5e14283ac91331cec445887a90db0f041d6485188be134c449889923ea21444368541091206fc27752d589a614748ad92d389d221a443d52d184ae1eaa967c09f01a1490e3279242a523))) (q (q (ReplayFast.packedGroup 6 0x562e104823eab1300e421b9224a99353240565587888e0232a9ec0972a7956163a087470219560e864855f218d52ce0f094b2ab03111424a8422a7df04849f787c2aaff1fa40f9557d812655aaabdc44d07fd545604980e112fa55aa166c31f2a290b0e161862f059955e63958608a98713741ef940f29860feaabbc19902355286a5081faaaeb05b4aa65573889e0ffa2d0c2310b4208d2ab8c16d0e9e115429c549fa93e20faab7c6cf06a60cfa9b2c30726c90f7601683dd028a1394206556d87c2110c1ff556b81c211b40565569812602b2ab3c431081955960a581b324fa04c2ab1c27701191f5e40c87d69c97052409087c30f9e392aab0c1cb2719557e04880d5018155762fb86590d5d556ea1f8144aab307c49118374aaaf49dcaaac7e503e1554e1aa835b0dd937063c88dc0aaa3111c211554f8fca07ea1a6c10903be05121a2c34d068a1bb248ac7270f15244648a89110119553613b8384a82b012ca0a554b802e007c0465549802a00740464337866e0cb4376554183b25502a00ce2f2801551e1f18400912722e444985be867309dc304432f82560cbc19c86ec8b9719f42e5554584b600dc0ab80e522d1550e0a893f8aa8313eca99540b889e502aa9fc2df017d526e132949aaa7b11fc060553b837e4f0a3d6c0350f5954e61ef85b9081d54de0ed92deaa6b0adc17d54b18cb652c2a99c163271954c624784990c854aae33f878e8aa31544955552f87ca100aa96c659122d54ae24d849f0c8554a60ec938caa4f139c098552582020c7c08f552384aa0dbaa90c5a3235d547e0b184fb028954763d4881906dd546e3fd8240aa33052c08281b324fa04ba93cc12124f2148aa8bc503022a0512a8ac25b06dd544e214842b010a00a40665511893a108aa87c2510412087aa86c27704de16baa85c0a1019946a60f991a902415426221849d25f1461607c9184aa0f093401380ccaa0b114c2655503807210e49125501812e02faa7fc4e71ad953ee31d94faa9fb0deca524dab809e01449f44d4180e20c0269ecd3d1b5638141908d409a5f035c69754fb85962e6c16454f99a7605546cd4c9f8bb2327aa7bc46d01c202baa75c31d02a6047aa6ac1491c9703fc0974c658bb2305a62ec58b18ba53541fa8c6518bf175462f4c5d8bbe175c62e83f519492e562c4858b17222e542ec8b929c8f391c72584371cc52756a7589d51b7953d619093b6a9e71a9c3014d4f82b205446a754f181d2026406454ef807e00ec16554ed81ba4f8e04980aa973716242c793e297332e6c5cc4d3da9da351418d8d3ca9db0c7418f8daea9d7097412b8da69c8f10fc21d8e46a48f082492354e7a9ce1e9a684c0dd01ca3422a74c7ab0f4e1ed4a00d2772801539e93b8124a9cb03b418054e3866a5292a70c049008a347aa6fc09901995376a6e8df904a63762a6ec26104ae370aa65c0dd0126532aa6dc101141d536604180810709535e044808b070953562c4858b195a329e65185d5194d534e2ea8c22973717545cd54d19726175c5cb54cf96c62da41fa8b5ea99b037404981b3299702aca64d1a703e5531e2c4858b04ee18240448384a94b16242c794a49b2b16546ca54c5829604c2a61c8370fa9359602580471ac9530636d86e70b16163428a851309221092a5fce791cde1cd470754bd88aa1822a5dc0c5094d52e62c4858f04e208d295dc64f07ea4aeaa5bce4d09ba39baa5acd9509ba366aa59c49727d552c617b86b2a95f16242c68400906720cc3d4410b807a042aa56cdbd1aa60c7c70654ab8b12162c03b80750c0d209e1e688270dc952a61268364a4bb1b6c369845324b9529e3d8879ea94b09bc11a53399caa39a42738d688217042c04d91eaa44316242c58089010e181a8abc40b1cb134e633f8557229d28f6331870f23b52826384933892c31124910433b808e0cec777482f905e12d24afc7a91032202240dc5e71106206c1ba45a18cba45e219dc0491e3a012c79d8d39069e3c9c2d087070e1225747a1895f0892110c7a4833b1e69257e384870700923c740258f3b29463cd49108f4906771cd451e8a091e26137419d8ede92bb058c27f84470a7116860248f1d069e3c9c69c804b1e7646e476f85a11e86058c27f84470a72455c38287431e6a46bc4af8f488b4346e476f80491e3a0d3c7938d3900963cec4ae84dd1e6a110c2d0495d80923c744ae831f1e2646bc2d187051e921cd450445a1a3723b7c69c804b1e76455c1f094a30b4225847a4522184d6488251ec7350b2a28f2a51c3e10801258669c80491e3a0d3c79387351412258426e831f1e6a3c4c2d5840092bf3c4c18f859512bd34e60248f1d06b234e41a78f269a730dac0248f1d00963cec69c8d3706ba0d5c8d9850d272e1bb2286c5050a1a1bb20fcc1f929431f94a4fd277023d4ff68d093fca37305748dc549d92ae246c10c89aca937082c1185499861e1cac1b15497862a0a241d354958b6a09c48bc54558de65152a49c0eb25bd524635286990c85523e0b8948d89a61502a45c3d5229d5226a2788c09b630b546d8948704ce51a2a43c6750be21ab299dd33b2551521697e87788d6f134ca3f46b58d6e189c35a48cb8b06232aa41c15f028952068e08540a8ff1dac8e0929aa8fb1daca3dd2dd0e6d4b8e33285830bb24b8aa3cc885119d51de46b889f0d0d) (ReplayFast.packedGroup 6 0x59bab48c45b11415a3e33988a08ba3014402985d0ad1b190416356418cc25902b45c08b04995a260b8966cad0f39ec25a5685861e0ebab41c20b04995a0633085d90e2216f2060c0c124af495c0f954c981260374a64567fa75204bab3ec101023d07e6080815103f159ee01a803909c559e642b883507f159de2ec87110e7159d618783d5270a522ab10c3d52c4159ce3da94ecac8705ccb2148859196221434453358b064cd2b38c4af2b5159be2719395023a02a40d7468387ea1bfc2c0845d0c96223442488a124861a0c23853678e0e4d9a0b7c379025204ec0b7550d8b0619ac45052cd878a1c249918a09045e4d6c966950d089e0b0c05a919eacdb15240a181e8a30f1bd48c345cf8e56173ab35c623072958c637a9630accb1994b32566987ea5152b33c3ef023a138a8c3c713230d59962578686abd357a4b1e5663873258f299ac71911754a9644b92a4847708ec99a566184760dac1b0560986165822b26c4d10cce09fc3b2864b2c7a593436086c90731188613c88a087331d9443d8881117648dc3108398acbf05cc2a1485188162144465565d8eca05ccb26c45d2c99596e2a592aaac130a0cb045659ac3e061aab9c03f00760b0a2d7d4272ae616bab2bd32314124d94b2ac3e52ae5594e0168186a6b71c249ad56518c5a1ac2b27c0f1016d59368e5963cac970b94b2191f51009592632b88a0ac8f09cc17c43e387c6119ab22cfc103723ca2af7d04b2bde3ef2986c3bf2619590e268845f0a8148663329218ac831764344563b8dfe0fd4b1d963d89a258f2b1fc88d10924a62b1ec45d0a8158ee447859aac7311342005637845200c2b1ac06d10b612d2b19c3e107fd58c6389851d0e7558be0b3812a883f014c20f8030a3b30c3c8ec920b2c5b09a4126562b8baa339a442c88511594b9631b863b0c824b92b14c1630289589e2688540ac4b013c02681ec87d70fac26d56238a72058c0b6835ea40b48141265621a8ce18dc8a7561f8052136a971c6f525c558760be9616ac3716d4a4a8230ac33225c2df5617861e0f4c1d752eba3d2134c97588e0ac2b196c35956138ba61a22b08c0c50945583e0848144ac1b193437c8598ac17092c1095609844a084ab03c17d2c0b0c2496b543ba8764b5c11956038f1218dcadb505f850a196c82f5601850a519aaffc1730efe1df430e861b0d86150aacdc449084548ce33880bd2b36476a46dc30f0759200e1dc827b05d645bc919880311b557f63ac85790d694bf697e91daa4c7131c93155fba89a48c49b95457860a0ecca2b4c9f8bbe327a1fec30f07f9224e2c18892a88b17fca2253a58b164e929a6c76926994e463b49390abe31d84af8432f82ca0cba6a0c0751a8146a60a891a8a873054ca1c53dd82b24f7296ac71325a94a0e3b49282a50f014c9434e4f8eca393a057c437015d57760ad95dca63f1bec98f5565820a5592a61c4332985565e3879596a863052ca1852918dfe4a426d2c6291b4946ae01a91aa919b099446655c382a6570aadec44b2b7949660279258aa4b054ca92553d81b654f2a9cc43b2a714d962c49364aa4f053ca9354f584a253d2a66c14b2999541e0769506abf3054409044a9886612a2091c14f0245510e12d9442a5b31c4496c55f7889a14e2aecc4972bb1572613895c8a3db114c8f6540584e250121a6c15d06994ede12893b6a8ab191ca2a54fb8c5253eaa16c165285950461bd9410919719ac46554658cb251929fbc44527ed4eae39593aaa76b09b49da53c581b64f1277ec0e71df922f638a88bc961f192458748ab8e2a22aaafac267049922ce39388b2aa1703b4a85433b808a0ceaaf9c4432945537e07494de9a730f6469c54af889a52baa10c72328414c8e3849322a5f3110c97c410f8c56043a832c03f20c957c62c1915f241157be0dc8f24ab6f0f54a33430d861a56daaf6c4d30e2622ea93cc15524f156ce91b88db0edd07fe38d95b283fb07fc0fe808cabd755b42e455e9a47e0e5aaf3c60f0c2a4f9a925c273249557961368230abc7114c35482750c19578621e80e70f3d1ee6228853887fb4b5c17c40af81c211b41fe87b9015d577e0ea92deabbb1cd41ba55db8116021415893b5004e02daaecc1e1255d4d2e118934b0465575e045808505f10876104821cabab1c142d755d38cf20c02946c0ed019a542c94655d18aa61442035c06b00c602bcae7c7b907f14afe077849703bb077495f55cd8c5a129aae5c52d0a214f6e22793daab93169411a55c78cb61ac21fbc039106a1eac00383f6ab8b03b496f55c3863e04928d3d1a703f554060da9500ab83008c1ff55bf846600bca0555bd808203cc04680230801203640687e8ab7703bc06655b981e602da8c2c275230947b635491ecab6f0c2c01855b58ca61174238525982be4962ad9c79124354c6e3b4931aab630c2c186920eab5f4b5c81695ad830205fc8f555ab81da372aad4c45b08e1569e8f1868a916b144438f88b50a1d56962c6858b0dce1b6c28795a3888a1092ad0c3d326ad567e2c18661240156767a084e71e6d566e0e395998fc2239a971c7190a3a4b8aacbc6f12909450e7a0914308fe44eaacac6750b91564e20585d713e5392e07f8e4aa8130524a0455918a120512439d22510e6149aac7c3ff2ada0f8c25041178232045aac6c09101aa02b2155c2ab0c85)) (q (ReplayFast.packedGroup 6 0x5b9c46a92e9189d312ebc5854b0a8e07dc33d8ca70e121bbc26885fd18e651fc3298c4a8bfb1bbc36785fd2dce184cba75301ac7a4b8e8e092e8a54b1a7c3214461924602f443e884f091107debc881f70ce21c3c384978f119e454c8ed83d1079a2a9cad08ba883ef07dcbc5423d8cda1c442c184d10ebe19242ec97872f121dac9f09767009208f429088d711aa0b3c44b889f2d1e228442f888b0b761a1c230967b26025c9a0fbd791194e1c2437786d5182e1c4433681f70cee19fc60c8be30bb24b8c5ff8547254a5ac428d9788a54b192420394790b7507de38886ef0daa1b3c60581f70f2a5e5460c851b0a3a19242ec8bff0ed6151c28792a511ad07de3c392a30a8e2f8c0fb8bfeaf2b1e54bc48c18af274b7497457918e122caabc7cca725d21c245e8578daf1a1c24605578d8e1e4c0c653578b8e12307abc4c7110c921764a3e57878c925a04a3cd4790ed54ab6956932caf0b03ac064577388be5dcabc1c3d70a9e1e2a656c54f2ee1329e3848c1c994b328465685d71949327e64f8ca690671c144195781a2a65b22bbfc5f70d6920ce33b871b247517a641985e8aefb45c4447935caabb19fc25052b18ca61b0c35c92b1254d48ee32c85f72aba48d42d686ad24761d4a92ac65b24a95dee07a8302aef3044404f8186aeef1514b07556388a6558abbacf4703723f72bb9c66f25d55dc61ec8914aedf1e5c91a576d8e1e1de2bb5c77f11a62382bb4c41509455b3639287930a5a46fcb6657678dea19249899186a48f09449235765812202faae9c0ed2b56574c06751cf83e6473ca6a5763889a010402680ed24955d863a384f50dd95d7e8748f7109ba4362baec5d30b615cf628d84dd2e795d6e46a876caeb319949f05757833e15fabaac1712c7a2feaba9c4d325355d46b068e7126215d3e46a876aae9b03fc3d6574b88ba2282ba4c3b516e55cae96e8e10a2d70f3c8b5570d8b125c32aeec2632bb95b0e32c96c2ad931c5cb95535d8dfe4d722dfc7150b7d582e39296c8a4871bfc92143118622582a9bdc65126f522262eb888925b15d1e1fa931eae8b151c5c156b78e465ada402c80505cd5d0e3ca8c2aae831e546014b938bb2175c5c956dda56e194c13f96dcae7f17b42d8518188b64602a31c79528c55cf623884ad0afd518e2a39462a74f03fc9d3572f84fe0e4290cc64b24315b362bf87250a221114b6655ff8e525cba444c8892bfd5cee33c84a4ae73198c34356c38cea5b0a9e6c8c311821e848a993cca6a319e49a856918ca65a42b9bc5810c9e5cd63b2867104fe2282a39c6f328e546b68d691daada75b4cb955731a7aa593c23284a6abff1bcc3278598a52f5cc45b8516ba52e45acaff57338c361502b98c3c516115cbe2108518ae5b054423694c8ae5719bc8ed572985460acc32157278d121a1caf087368b9b19d42e644198be61ca433a84190b9104fe0bc813f03d15c9605e8f2eae4702f42445721850a0be2b1bc7092c6d579eaf392fcae3f475c9885717803e5c5ab8ec65b0d5d207640e8390adf719d4b7d571b85065722b53c0852d4d5c66324876aae2f01cc09553318b024cc4988571581de372a1f6c41b07d9559e14d9394a60320f4ab352d588b61a1c980848283ef117c96a41f583ea01840fb5619ac3221aa989d31311855c4e1dc92fcadf71964b7d564984fe4802976c45b2c912276976889cae2345f48f4570f8cc647a230fc7630ef2238c30f88e0ae1b162cb85c6031cf15c268328364ad3f1cacb4f57078cea1cacb735705860a1c3c9f35703a40a0d929f3c3cd0ce209fc9f357018ce247cab7fc8bb10f614ea947c4e1251e14eab7ec30526d95bee2f686aea40319cc22d9200ad1f117cb4756f98c6e0b22acbc6712b2d5bde32c9178adeb196c16353cda79a1daab79c66f0ef15bc61319438addf196c16445bf8cd216fa72dc3b704fa195472d56eda92e0932b75d2b112455ba6182827f072d257e12f895eadcf1c4c28e84cf10d2222c2749301230d5b968dc81aeab670ed4ad952d588164b52b71c40308ad5b868bf9360aa0f099ca8356df879657ea9c1c3cb27054fb618893ec90ff09fc22d867310fd5b762c1866b10fd58deb599636adb700fc01e8342ac1f0574b0755f18cd257c2af5d1ad0ef94a6633a95ea8c43212444685810c9e188494c51f3a3e645c2b33c65d2ccd57ae2f695eb22f14dde0b993770a795b6632995fa8c3f22ec8fa861eadaf4c6444e56d58e562252b69d17d25355b460f681e9013e0332ad9d5b30dc95b3e886910309ba3deaad0c17d2b415b36289851109ae1092b65c26705f1504e0429412ad9315543c556038782580ab63c7272d8b0f6445156c38bda1ac2b60c3d9229d5afe1ec8555229d5af60b9963cacff03fc0a4967ead7704b427556b9860e04a41bc833ead6f19ec2e456b5889a10128c0d1812b51598e2689662ad67010401f85b4ac6f58dc2d756b18e4a143ab57c3d724814a462689290ad5b050426c811aa6db160c9b65667845e509cb33935a8e63217c37d875f0b02490c1fa88bb0e62137a941c72d25055aae0b0922aad53282435392ccad4f020c30456a582fa4d5ab51d1c126215a862208872ad3f19f42e4569d82b2532ab4dc6852241586e382961a90db0c244365699887e1eaab4bc43910e55a5638e85c8ad27054c270566f87ea) (q (ReplayFast.packedGroup 6 0x177c61545bdad4649f411e81f70dde1474389873711922234bd445998e621e5439885212d4649f411e851d099e07dc36792f7254630e42cc85bc8a4317f42db81f72d4649f411e851d0a42304a2fecc0d182607dc32686ef2d4608f4389927d0a3a175ca3e4521a63e14822ded7c518c11666335959280271f1c0098059023d148639885fd18a10bbe2ef85d7184108f611e88bf0e6216f4b51927d03ee1bbc65b870717fa0bbc3989463181d0bbe39883d9154a0f2439883d50ce602f4b5181f70bbe193493e83190dde4c44be393e111ae2354177888d10be222c1f994550b3200e456b89b50a421cf4361947295af225c40381f72d4649f4b3487312d020b9c2fe8b3c936b01249234707964e2c84a319669165d08f60fb88bf0e625a8c93e86cf047a2f7c38392a2847b5a8c93e81f715ae59a45e481f72d4649f439894632cd21bbc9798bcf0bbe134498888d711aa223444f885f11161cf411e8b2d12621984ada423d8bbe4c4446a888b09a2217c39e88d7113e2234333823d136a56d256bd6a30e62518c2a381f724fa2f944dd89bf2f7e30842eb8cab17a922fe39885bd07b20f540fb8581117e272c5d889c7180e2abc5998c250a8e518cbdf8c2b17d2191c2f08c12917f07dc39885bd07b20f5493e8bb1180e2abc59994631856191c609866d04fe1604b2e8bd88bc31d9445f45bdad461cc40fb85810d9e596c2f085bd180e2fa4ba185470cca191c2ef94211666309460987110ec62b5c44b889f2d1e47c4167868895af49f443e89228b7b1cc4b51927d0d9e165c0fb931115ae151c8a794210cbe16f4610966917a516f6b5185bd03ed2cf65d5827f16592b5e39896a324fa17840fb8707a622235444588d7111a5d042ef97c28bc31b3c39896a30b2e596c0fb87090e0e1e2c91e854f0a8e180c2f08ad718e22d1c65c80bd0bae3d2489292cf07964e745dd45e183ee178439896a324fa1b3c3c58547247a165cb2d86ef196e2cf463b823d18e9178639886cf0f16151c60345978f2a228a1f9c3f30bc2165a365c17326c21b2c29e527d97de2c940fb8bf90c9a1d7c398858126b249f413f8bed28c62fd43339329179549f693e8ba2a6b32fe4b5192b517954ca622e88a1265148769188e10917f05cc22f979b104621f445f86cb0a8146260b9845f23121f7c8fa881f0a821b2c90e527d8e620f54398927d0d9e4d6431b855f0f1d49f6b018731a4fa1cc45fd57ad876e2c2ab49c5812f5959263b29648ac6b189c25055b58c9a1a2434380e72c1a09642cb83f3006e32acb1a473d8a425a4c39e5039841a0a32398d27d18661cc493e81f717b632aebde92428e635f3c37781f72d4649f4be587312f8a318e9908bfa94a321dc8b847318bc6175c2f0831918c629545288cab07ea134432692e92602235c46a888d1092217c39895b5272a5e4426f810701c2055481c57cfa4fa305209cc5490daa1b3c29781390a255f3607696caaf9749f461957c5a4fa2f6c2fecbcb03ee2f64326867b2d461bbc5e797c52d7e34e42fe57c5af8a2a722fed6eb0bfa30dabe2cbcf17962f64be281f72622233c43b8b9f02e64d7abe4d071275a3d02be2d7c517b15f1e2ef866705d64f82be2d27d17b607dc5e58bcf07aa4c44467887726be05c49ab48ab8bae22aabe1d243230e2f32be0c51d263d5efe36a92f309825e7a98fc3f525d2218c98f5669acd25ef673892e8af771c3cb8f91da8b7b175c2de57b9880e5ede33c84a0af6b0a8406f829eaf67096cb0657a7840207aa982c8772609513e8be96f2a4fb5e9cb5181f70daa513c5ec8bf918264a4497b851b116e301a09ac14b24fa04d2bd8c3cd1651513eb51870f2f624c0c5e792e91652233c338944eaf635a8c3878bcb17de477c3bc8671164921c60ac80e510e1226e44d84b8af5f223492157ad8ca246eabd3d7b12f4e5ebc47091f52f5a45c45ec57b1af5a304abd7d7ad2d461c3c3bc86711665106e20d84a0af5b5e9cb51870f260607dcbd6971f0ef15eb63388b28a447055c0fd922306dd5eae1db8b00af53490c5ec57a797f22a84b51870f03ee1bbc326934f294f0f445924243a94e090abd2d1d70efd5e8e13c83a68c43117433789230c4221f2bd0c27b11495e7eaff842126164eac0a0920eaf3b1e8c9c347c5887e03843e253cb8efe1df430e93caa3030fd48c0579b84fe5a3abccd32117ad5e5e965892287330e642a056c58f2a5b12bcac6090d695e4626883f509c55e3e36a86cf0a9214629d4c0ff02924ea22f4c45d09a2193c1fa87610b025df48b8929110fa21ec44688491142217c921847508e219a4271825d087e03840aa85e8ac335864277578da6ea2ab2bc5c71726054bce33e87090e0e1b54367854528ea108429592f2ae9f198c3bf48518e322142b51c7072d4630bab58d2ad22e15a8eb5196b0ae4f03e426556b18e0e2fdab51c707182207dcb51870722e22f5ab37c173260159869218e710ed951e63af85812d1e4ca646b9310996f1344326947e994f1344b374c738cfa092c25384a1018e4ca20fbc7070e1207dc60d4c4f91a623849ba41f783ee1c245f845bd91aa222c46b88970e221bbc36b86cf0b7a598439c4c4b82e24c020fbd78d194e5e2c0fb8c4b0e12302ca10867b29162ea41ec8aa702e64c045e84c4baf16151c36781f70cf6329c3848c4b196e) (ReplayFast.packedGroup 6 0x11b47104d198b1216342014a618c9a5982529d4b71aa928c696e92d8943b0dfc3a59444929b33d46c582971b09208616b8d86873f561c1cf88210dd21b4c4a681ab0681275e6ac8d19037235c24c0c26b0499258e373863b0dd218a42c7858d058e069c059819727712536ac3839f104218ec314924d16e630cc2c48c1f0b362c2c9bd883b907623548b748218dd21624369833d183e36e4619439fab0e36ac31d86e90b1218a43699261073e0cf460f8c33139e2dcc69e810923d620846d78219161602cc165482196e6273c31886390dd218a4ba483b9176656bc585439f873e0f0c37486db0a620e7cac382b522c60d841e492610b16275c1ed823d14c2258c529894d1302050c3af86fd26e60c1450e8821231e28c21cfd2612b0e36ac36d86e90da60e7c1e3823d0682064c09381a724fe5f348ea8360914f099c901439f914e4984ac38dab0b3614c436d85890b161b4c1e0839f2c560be49d8808501e249fc08494ad0d4e18243aa966b8ab639d2b15c275035652b21cfcdab0db61ba41cf95ad06c201e4b6554ada95a2dcab01c25b04be36a2ac3c2150b36162460f975118650bce12f80e305e5166e29886db0da6174c2cd962b0f2e1d4a6dcc63b0c520b145b986af8d5e2c2a63bc58b0b1a13fc21349d79b561b6c37482f5056a480c63b83608b37162cb4a859b2c051abe1dc89d68b37174c31485310c62561c3cb86ae8653235440788d7111a1be432683b9043236e42cd832909ba2feaac3d5872c57162460f858b2c07309c2eb8c30ab0f274c4e785310ba61e5cac35593ab5a0eb2ac3c6310c521ab492e80f91e2149862c5858f2bea4fa28eac1df07b536566ca8d8498ef1b6c31d86e90c520b1c8b182f506ca0f6c63b813d03be49fa8b1c63b0c520b1c17a92029c1f58ac6724dfd83c2547a323c0e3244514c62988c2d0c8e0decb014647985a30cc2c48c1f16e61c04323966b1bfa2ecc1da8bdb2cc22fea6fec531185a37f44e989cf2b0d0c9618283b5064937f65b994a52cd6162460f858b161608646de86030e9636fa670cb73043236f2646cdbf1bfa0a5c6884c859b7e383c18f8d548a63564c2988c850ba61ba42c486d3183e30cc5b9931122c6235c446960d042a06ac19e4c858ba60c64a5c8c84991309ac9014c858c7616243148c1f18664c4446b888d26f6498458548b18b12162c442c0850106181a298c58b0b12564c30185d3185a1b6c31886390da60ba413a929d29ca114c2248455094a1d5437385890b16157c29888b119c233946448c851986192444248b19162339c64686f92eb122c632386610d1222c445791d50f424c4464788cb19915c4e0c783acacd716242c5966b183d5a8e59a82eb16155a562c48c1eacd7175461356118d0a37f2ac9cc2d2c061b6c36995930ea5580e3cc85890b16307c61385d52e1931de36d86e90b16163c126836118ee0f6aae6c5890b1e0abcadac26d0465564e2b68756ab0f18c431c86e90c5256baa29d453016647aaa4fc72d07aa1e2aa39c62f0c6e1aba9aac1032db64d523c5c5470f15515606e91d982a207c21d1c3a3266247620c2c28b030a585a9e9d69318394e4622e845f1791493e07a9646a42f1144927520b8e7a177c9e988d4a39319248fd45bfa45e47bc2df441f96520bac58043a387464cc41e9921702860c3c90582690e5a499c0be85bd075e5154941828b0daa1d1c28a841f03565ab21d1d3310e5a0c3c1e99267242e050c17f91c927220e8c36a87470a2951562de824ca7cb00bc12584248747060c0c2933124160f4c90b826907460a2420f96ec81ef0314b0880f703d94d8631395cca66305f41e9830f02860ea40d28079002a47c49985359889e563a8ecd20b07a6485c134872d061e499c0a195a102fa535ca6c83af23b207f41459331819a07928bbd3ed22ed4ca62699316a633194c37885d928ee4ada97bc5ff0c020232979c6f12f114b368a3913f08fe3d1a945c66f2ed949f633d87230ba141e69459078891b19e4316848d0d59496e223845109413b1e2f896949d7f1954bd04eb39d663b1c1a48ebea3b3050c2a983d32c2e16f414591d9250257fa923c04f00a61462117c22f25390a7614e80aaa4670f449194997932e266c046449381220302245c4450926132c2458642a3e3154c0f451d180a6561a8c8c1612a51463e2699334a2cb59ac8c74529a4b614a26a4c3b704fa0f3435cc6710d7132e632a971287e30fc44724c7786c2075c1b24c758dfa4aca628c1b51e5d2eeebd788e4968f1114213481d860a1bf440e4b3d8e2e476a290c7190a4127be12593c08e07134438142e584fe0b944f791548c231b1c35d86c10d92184256bc3c92e5d22fe2c585890c111afe446937a8d73352435c86bf27c91ae68ed86b91a911cf6324876c8e6309c411947078cea162c32c97152d8516f618a8289075d16667e181b91e5514fe8a9887709a65ccc8f445218cd647421f9c4d30e2e45921f8c88d26b90b86170919085c74c6429f423d820600fc01e83408477197496641f78cce19243b588d7100e0bac171823b27c1040e18c86ef03ee5a8c11e927d0e26133c28e85210ec6166432693112662235c46a88cf111a217c434888b10ee0fcc26f84e10e761cdc1f8810302a6175c2de45fd8f2a486a2dec923099e13a4a4f840e8b335a8c0fb85990b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x65c41f803b02ea01840698d1907de1b9c37485890b1e046c6658cdd1a76346c07f80db01b236646c58451276a37ac6508d850d5e361c0d68d910642047c9f8950e832f20fc6768cf1032e068c0ba80611a32366c69d8d1b1ae2137407f80db19c204846cc87c317322d1c3e795271b2d065e2c78589276a34641f786d302ea1ba40c581971b3634ec6c28d1b1b220d0c26e832101b62e046cc8deb0d5d33c62c7883f0b124ed40ba80610dce1ba4665811b031636e2676c6e7107e05d43748cdd1b16036468d9577199533760d1883e999700ec2c7858d231d31de26e8e4a97331b6c3738b990a2920fe0ba883f0ae615c46d1483f907e03840ba8d990ac2397a5ccc445298120fe0ba8cf50ac234320bac0651a32037406b8d2102ea34246768deb114e343c67c8ccb1a0e0f7c2dc883f19e22e646798105036631dc2089425298931de6658d0709ce34342b18d0a97334afc686483f82ea037406b8ced1a12576468641759a42039406985890b1e00ec9da8175173206b46db80991c4206646bc883f22ae2b9c6a68e39064206dc8d5483f82ea2e64026803b013220fc8f541758b1e34842c595f501ae05d46dd8c771a5634646908deb1a6a163c2c493b51a3a16540698d1f0b7233741398d370d560c0266ecd311a6a1b6c2c4858b0da61d5c691873519b936ee06b81750ac634ca6afc20900c6546a650c0512496498263bc6db0dce2d1c5e1849118ee15ac2894c7781ae34840ba8d191bd634d42c78589276a34742ca8445178631dc6988d351a32328426e81a91a2932862c4858b098215c46509271193d332e24a8bc282eb0664026803b013247ac6908175245a04f441f4bc38b161634ad141759abe013401d809923d603f46908deb0b1e16249da8477092e12540ba4ae783be032241fc6e70dd237d20bac6e91a42229c02b80d31a3200e431d85890b16375c6dd8d7d1ad239547398209286a0f7c2ca85b92a722b9c665883f03be1e741d78175178537ae2298e489abf0264026803b23d61b9c374812d1be910361ef840c9a43038c07286e70dd234847368deb009a026401d91eb1abe04b40cc8df58352046a6afcd5f296637d2a6ec0e303f54e6e06e9543273655a2a5bc101036a46a2a5ac431244952b621a9224a8a70494a22d2772a9d50de2c4858f29ba4ed44ea4dcd81da54da6b2cdcd069e35929dcc1010f594ec613b9228a74f16242c585df0bb228da8abc04f22ad4d8e0da953c9b8709446e15203809610cc9364e6d81c6037467d4d6782b2052c6b34dcd809601246e64e0b82ae382a72cc24f24062752697c1b524ae54025ccc0e51a5d2e5e73694ff1cb12e562c58b951732340c2ef8b96a6830c648dc4db99b0a03f404c80e91a761b9c3748d5b0236065ca1b8d910f8636e2989c277233d2e662c58b9917294b7631885890c52162c30182e90d654a760a493a69adb05e46b6526582925d323dfc7fb0f7d39262c4858b0d524a7268ccd191c9128b632686f91459493673c96111cc9393672f847f1ca9057e0af95609c93393472451e38db61b9c8eac04f00a614528c7c04d2681455e08491ea9bfb04246fe4b478b1616345a34e4d8abe3932731c31f12ad394604980df0155230e4618736859b054c166484b8c9e212a720c091015536f616383c69b730c8408f4d9581ca07ca5cdc6e90da6573419f8b9a9b070ad417d4d8185364eda6b6c17b23d5348606b80e31a41345e4d5937b1231340e2eb85d51851338667081b3036a345a344c68923c61cf2670cd5b037e346a05fc0d724ae02fa530c6e9047a1b4ca294a31ad4630b2502ce511cc616e46e849639a06342c26e8cee919352d469d47d19cf239342ca8dbe8d5f36546d0459b8dfe2982298cd5529b6360a1cfc63b0dd2564a194c45505d309d445f412f8b12163cada410b8b12162c1cf836b183e30cc613864d0df204bc1d8810b186228c43b6410b825e0ec46198589183e19344e789d302160e7c2cd85310c6218a41bd837f25ee1d2c5b9926505d20bdc5858b3504324dec13d8a04825f273c61989d30b12307c085839f0a6204bca7e837b06fe4bdc5b9832905ee1aba194c39f025e0dec5b9810b0e9e53f46198589183e0dac31d8629058a2c2c194916e825f30cc2c48c1f0df219342c58c27073e0dac618931325b1042e619812f073e166c2c48c1f1616042ca528ce08217162c6138589183e04bc085839f06d61ba42c786d306f60ddc618823306864b641d8972a825f18c431c86e90c52274c4e795af02160e7c1b5859b0dd216242c586d3183e309c097837b18624b6446488c3111a1e84b068e11042a0ec41a1412f9766166cba48e2d025e066c6c0412f8b362eccba48e2d025e06946d0412f8b36042c6a9810102e238b41cf94a50b12307c37c864d139e274c14781511b7a2ac47208d6d12c6392c0978db92cc21f446878e2f26c539064e7858b184e274c2cd86390c76163c2c68143027a302401880b3014e031c215915717d536f60db81b31c820d2c6b6410b8356166c31d86e91c5a042c6de8191075a458e6198e17ae922eca6dec59b073e52946de8e2d0c7618a470b410b8b3638b41cf863b0c520cd46198dbd0216385e68782cb05362c2a085c9d3007a18ec374858f0b1a042c1d68bb3076e2c2c09380b3006136e60788dab856a591a6accd011c2e) (ReplayFast.packedGroup 6 0x5b7a03dc0171376271c03d8955125e19241e495fb07aa259a03dc7272cb501be38d87932545005e4aa823d139e01f403d806f070a005c00c803f0082271c21189ab0cb234842da824d0d9e1b5c1b2836128c6511a211c4230ba601f403f85910c12155c4b388b30d4e1a6c41d803b007e37722abc7230aad108e21186b712cd108e393867700f6005c3b989b30b92108c1ea948b061e56441b14773803201f42db824d0ee51ade393896d1356155e326892f0dfa57ec2aac92f0cee0f241e5878f11ee15542ab86b7131d25b601f804114711dce39383d50ee5108e3918677003601fc2e496bf1a72108a037c9c7047a273c020875d135626243c8806f0cb601ec03c807d00fe34c44cb483b923220ec68b491fa1923af414d9082907f08f44e74803907e3cca2d9c89f007e0104b5985b30c8a584a303c30527cd08f611e89c688d70ed435c423d900611ac187896d0c0e0f240c189dd047a4c3469a4803923e11ac497896d07a2181c18786fb0792198c01f80412712255447b891902fa0bac401961727c226ac317975c92db262403d807900fa01fc4b688e10f424ba44cb496dae9e247a235c92f123e19244b6846b079a3532235c46b12de4ba4467917f1a4625b648f864903060ec435c896692b71c3c97e46b9879a1ae2235c91f0c9225b41e686b92bf60ec40c1895a85430ee43298581043220ec8b3916f11ae2004450846b05413536afd89549a6f19d476346b984fe1ae248fc91f0c0d34ae37d97969a431964690491f9376247c69589dd1a6e233c8bf892f1a47259c69189549a571bec4e0892f12ce1c3c72d83cd12324e8c470881f26e625541e28182923f34ac187891f030608f41df8d3587620dac37d89c1125e246438786710caa4e7c97e88d507a2222c47b96312662267248fc9c112aa34d4974916f1232247c14294ef07624dba69ac70f125e233c8a9937911ee4cc469a4d2b9a6e233c8a98d2b125d34de020875d262226aa695cd2b1a6b2674bc589a49a63341c48c4d2ba6624dd447b4d23879a4dca690c03f00825cfa48fc65b123d347e1e195729417040c5054d1d8df6194c96591709a0f0fd46834d0989a25b4a683d16f1ce2459a2f4c6ff0bd1296e37c933a948b011c9324a398cb216c250bc45d25d5279e183823c93c3011c96146b7933a1adc4d2497b8c921dc24a3c1bf1f4d249e236958c924b156c2b687869243408c190904491db3f8c7808f9e918b055c7b947f18816471a303c07f00f601f403c89968b8f193432a89248b7f1bfc95d459d840207a2222d793230d0846324920c83a70f3c18283b52bcd060e08183072db50156ac6847f2d0d004e009942303a6196402a84451fae01247d882110026074c32c90651f56060c74a846d1242278414b85951f721a7c7ed444580923ec4108801303a619648328fab03063a54a1184450d4a1a74a518fb91fb63f3414b8595124d074e0228eed2846074c7eb82b381de34720e9c1831d2a508c1598fdb1a3e279c0e985be85670acc10881831d2a004c0228eed00923ec4135859d0b3e3f347d5846d12420a5c7dc80ed05f916fe0c18e952846279c23696331f990ace10881831d2a01247d8942320ca0acc7d58fdb1a3e28e44f3859503a6528c7e6421183063a5400980491f62508c32d865d05663f6c108844503a63f5c68f89e68423004c32e865b008a3bb4a1194a31f9a08447eb80ef1a0d0846a1180491f62004c32d865d05663f6c0c18e951a3e11b44f341838026011477680491f62508ca6f84951fae084415f865b0cba3eac1598fdb1a3e060c51c42b384d611242e18606842301149ea8eec83a711142218fd708da3f320c1c59500ab57cc7e64013808a3bb400980ef1fae03b4041808500923ec4a118d6b1ad2060ca9593e5049a171402a4183808a3bb400980ed01de3f5c04180491f62508c31b8211049a01562e18a451fb5004e0228eed00923ec4a1180431ad635a46908495093e126ca958fd71b96084469185bf0b8610847ed8a5b1a3e34ac009894711da285c639808d0e2e23144bd83d32932060c0b481e8802701247d894231ad601147768d691a4254ac1088a5b0b7e10742e18d23093e372c24a805b0d62004c7e483492a6e074cbe68fbd1f2a3e9c14782a71a123a543f89672802701247d894230b8e011477680a1008635ac6b483c900aa3d44be6828f05660a9c1528fab1d2a004c7e04055807a467c9f683628027015400380050006000402b832100264fea695d423008a3bb46b580491f6234846b4849f1b9634e44e84d1f9a3e1a147dc4a5ba84601247d885bf0b863f6c6b580451dda348424f84951fae099c522cfb90d621a144de45bfa84601247d88d6b008a3bb46908d692a56084424f8dcb092a3f5c025824d04ce09ac69c8fb90d623f6c3428a450b7e296a691c08b082e0932690c0cd0052009c05080a3233a5a2c2124d1f8d0201247d880451dda099ca724d1d888a341e24a84ca85670a8c1598d069a1301247d89423000a35ac6b4828f1a3a341c15282a31a11347614782b7056634267e08fab0636086a683d52b2a0e17149464cf3a8864fc4a924cf1966a33b61e78b1c99bb036cac44ca18e4e4a8a323c25f0c8d20fe897847f2251065e0ba883f032e068c6ad4b999a320fbc5294b478e1e1bec9e68738832f20fc0d4883f0332)) (q (ReplayFast.packedGroup 6 0x25f47284d6da9ea0c843f987c90075005600a8d6c9b9f00548ab4dbb802a485a6dcc0152b590e7e00a839e9b6b005497b41fd802a07f26d2c01523a1365e00a91769b0b0054bcf4833802a20ca639c01518e535e600a923a9ad700549a84d4d802a4fb26a5c015250534d600a92629a63005492c4d2f802a56c2186c015061934b600a91849a4700549d24d21802a4d3268fc0152779345e00a928099db00546d24cdd802a4a12668c01524fd32de00a8f109933005470e48a9802a22a262ec015241d2b9e00a91ea94c300548cb4031802a00c2046c0150119295e00a865b28a128e67628297211102960528466945319ec1264a15802a114491c4a0ba54207140de8fa890e310f443849e78c9a51e24eec71f2ec1200602588008e071d8c381407d81ba01f2150c75f0541273e1849354938f0f14530481d876a20724e0c75f1d7d0b961e582e493770f2c8c449b5806e26d24d9c6ff196d26ae2a396cc934b1becb7548d18c7e2342167c4af059d26760228cdc932f0f44676498f8dfe5e42428c66b10a12626378978692f3193cb1d403b829200ea4b7c10129d514060778500881b10bc206496d81da2b9a4b3c2512b15006638d80188f17035ca8047258e4a1e2a1f6c4d707d9255606a976486270c4cb56492f82065ae2495c103264d24a6081931a9233040ca2c433d82060cf21a1c10306850cfe081833e8e17040c3854013808e004a0e6c1cd2925242608194048da31b4436986d50d9e0cba47bc6592d51234631792e48343040c0d048af87a25c92447c6fd2b6521ae3b1968e8e13196494c46838ec61a0a2d7c7090b5d20fe3cb95fc87ef317468c411f8c9659c2056c1b5299100ee07f811e801b11b41fb87b5015a0004006803a9077203c40fc5c3250d203e081952090030394a5a432588da0c923f7c7ef155d1dce3b990768fdf2a3c1db8a6a8ee7448c0de8f4687231e8440f8305289a18541c844ef89a613bc244884f10d51d06313862d094912c636786d50a2902ee22d84b10176121a389cfd108fe3f5a365c1bd03763bb2362c053009a41ac782847f20cd1ade8b8888f24851a2e1048cf28ca3078c0a2434182060d02306c103237117260b0951727fd171e14c8e508b670054ab14131836604c22d1c0d7296d155e06b8d2e8aab0f7c21783fa866f09bc3768337280a168c30683390cea27ba280c4950195132e0b3844d0a721d041ff83e5065d120e2dd87ef090512161af936b06c51096387871519a10cae37886fb19310c9e37886fd11a10c9606e9568864710dc21f912a85bb00d40198e8685a70dec081830f258a0d041df906485a3199444f884f095e4b52167c45b0cca120a14fc3b304fa0c1410c87010ca2235c46a88cf111a2004407917f22ce0a7cbda8325064e0e5c21d825f02a64ee211ec0ef2819060e0aa80e5294101fe0a7813080fb469ca76407b802a023492582750ea501e632c85f72ba9010600a804f236100fe37d92cb2c4d00f62f986ac807700e4236843725cd006e31386370595005600a89e7047a273c3b3803d138200540c1801b12ce271c01d86f90c9a1644081807f06561c9c02086c50e221c4c01f89b3133a0f242aa858b25ea19ec280914e80830dac01e801503060ec44e089c700761be4020920b1375010611e89cf0e4e00540c183b10036259c497827f138e00ec37c864d0eda233c43b917f2d8a269436588f6807f00540c183b10036259c497827f138e00ec90e83908077006c4b38015008200ec99189aa8077005401f80410076509c4d5403b923200ec01e89c7076e24bc4e38015020626ac4e086590de226ec3b6866705d616cc46b403d93ba005201dc9c7002a00fc0208645284e171a00dca0b002900663c99782802b00544c440179e92449416f90bc802b01ec4c7892f059e005c00a84af1375005603c801700fa006417e807f00f6132c00a80cd12aa00ec01e82eb090a0a5c00d8e80807b195c13d8079002e01f400c82fd0ce6116c03f807b0996255401e803f1bda3dac8408de906460c8445292ed115e235c345876d14ad0b3e00c801712520b3c495401b807a00ec01f8e8b1d5e3ae418f82d905ae3aca00cc83f12aa005c1698a570dfa0b4416e83c90032006c2a38a15256628a200dc07900fe005c03d84cb107e0054066803b00360104a108425100611b47414019879220fc03d80170032006c03e807f017a11fc16f89090a9e5084126842521690b76169801714ae194c4aa95fb12f201e400b807d0602347a168c01705a6295c32989550dfa1d7c339807900fe01ec265883f002a033403e82dd1a5a4adc46b88cf2d22592418089791e3e0f541688f2c85bb0b4c00b8a570ca6255437e875f00f201fc03d84cb017a24242ab82d905ba172490088cf0ed5172600b807900fa0c046f44557802e295c329883f12aa57ecb578978890b005c52b865312aa1bf43af867300f201fc03d84cb107e0054066803f1b6a3c3405e8909256e235c46796912c920b744bc83d721150b4e4e382cf8c9625543af86fd0ed612bc325867308b601e403f801700f6132c41f8015019a255400c807d11ae233c427889f0d161a1c2e982d3090a34b420392012d6e0b3c1268f1885a712bc325803d007e0b6416982d72402373c71b8d4b1b6a0d2418f8e0688471bf4b8c407b847a01ec4e743858c92) (q (ReplayFast.packedGroup 6 0x6cc7ed494d8946111c7d746af8d5e25345814cfb9a320b0c67d8de31bf247446d4432388620c8a476cee111d94c9e0158186a637192cafd40c1812e0302817c25f04a640ba97bc11b15cd4bd62ef94d2a0670394023814b2b1255fa814d033208e3f9c34590289f5f19fc7c5c4a70946118c2134f7581ca07cc3f387e90f5620041914efd807203947ba4ef1808e3eba771c0e31df923b64768ee31de207147c5527fa4fe3bf2972c1b30376401a7a6c1511e9949fe073927e9dcf4b9477352ed8b1e1bb2973c029084d4b9621b843f21ad3dd621b926c9ed33da43428f74a5ab012448e4faf809601247d752d3a326087a812c05104ce0232490c921063a0c7c812526fa4de49b294ed0431e4606e47dd5141a08606cc7dd505b89ce4a72505ca0b1e62416c0dc8fcaa1c7038406a8f3e9f3700d4a7348c5a42e23125c5c15302a205247cd4b5d97162d72720ced51c823cfa827c307068540f6a7b80ab01223cd2745c04d1d153f36aa480b69dcf438c21d90d09dc33b8c77381bd03763b8275cd04f20c63f347f5906f02a640c2750cea1229210d489c4ea1887e10c48a04e819d0203740728eb89d033a84070903c9cff3a0496980e101b639fa969cea701aa3c0a740c0dd01ca035c7404fa99fd63c1c0df8fa8a32f1c848cb52cb83723c82961cf3f03723f627a6c15702963d3295dc04d01d2023277ed3c51dfa3c7a851c44b21454ae65d58ba111962e92347c203040a0232346c68f0c1e1a32950cbe9184a214460946898c921bc4344529b9e46410c7b885a31ff14a665808aff160a214457d528d94ea2ca45938b2d10a22c8a851c0f321453e7e7cf8af8a50b0bac5984fbf9f7e3ff40df8f26a507405483781b31fb13e960a88fa4a5030c1c1a0527f81b23c0a932c60b24fa0232221c05308860232931c1b91f253ba60228ee8826703fc099525982a2555c09251799fbe06e47a450c183723f6a855c1b91ea13e960aa81491f493d3e0a581591e9d42a64db85d91385428eaa495b8a137012ca56504d82a2514a81bc70522f11b6637186d908aa11242875031886e5452198c10306621bb27f1c5ab08093f86158964e9f9b012c02490309f3b3e747e6826104a642a27e6cf9d2136095c8604f9d84aa098c12f90a29f1f42ac12990c29717095c131902e96bb40dc12a904c962f50642aa482b84c65a623e5cb5d17160f3458b43bbacfa0e243e5882b07751f5e3eb836e9a970c3c6a54eff88ba597a77aceff1fc206fc7ce4ee79f1e3f8c0dc8ef49dc73b9c0e181b703823b8a773c8ed036a06cc7734947941e251c0d98eec941f3fa44a38f04801f283c26e8009001e3f327d6c25304be3eb292bd6550dd93ac6791847f21b928e612d825f2105003621b800c923f247c7588a388d7b195413d875f08be19cc92b88a110fa235c94d86bd267d495e36386bb28fd35e626992d32ea5278e3828d78906714b44f147918f2220ca925c1030b161caca03523ba4761344469936f11c2233c3bf8877271548ee268931707920f44981978b26de1c5446b88cf111a21dc3d2892302e2265c5988b23164e2cb49ab83ab26fa2c5457785d30bde4dec5954d498caa35226ddc04d1b7521ce22082630e6a21ca91cc20d04614876131803502a6505290bc15502b2056c7ad42b78c7218c425242a5854a0adca955027804a04f40644ea59d4a0a5c813520f806a53a2905c5a52b7d12d621b9679096916ce077804d02da16ca8f7c0f90d5254128f5c20b0b82113c2d290652a8e5ca27f6d43f2905251e0da8946851b00ac012828c9eab3fec7aa831f1fd93a76801900508da3a72745c0ed01193a1e8f58e8b01ca3a1a8f5c0e101ba3d7a8f3c04f00a20d7a885c05104d60232261c4f506c912f626184bd01193de68808f7909ba442a8e8c29b0b2a2c0a80fcff9202a1a1480f51b19f2a06e477c51a7a22644842ca908ca33750448329156a3330f34447519782060dec3a9518f895e5ac28c4c3d51229461e7ee9185869643ea8bbc25f24d945bea2d887ca2cf00bc01584daa2af0c1c1bd8340a10f3de418f9086a25f0fd495c935ca2573f642368e96a17b3aac831846d20dd4266138827706811d063a086b2a1271744524508b87924e2458445ed8bda5bda83ec72d0e56466a822c44f07ca1002811c0dd2a313f5e07f94ea8c3700cc06f922487230ed41c846178c36185cb7f4fcdaad611b4a0f4f9f97aa0bac5904f738b121c143764f3384c65eca796c30706793c6601a815101c61e7a788c0d524ae2552786c26d06793c0638e85ef1d8f1c143a94ebf8e3a34dc2f884070ea2146c2744eb3abe654bcb5a850e9d5f056ca8e4e7388ba520495b4e7184ca5a0a262c4c5297539b612485f52da9361614380b302f64662255d37d240e09ac12584210e5619f42e88d850a1e57fc0a0816318ba36ec2554e5b8ec65d2a4cac5f70d5921864e288611345261e38f852d2edd21864c388611329395684c90930b7241f26f6c71b0ea9218e37d8ded10c65c62728c84f059d392e8f3876c9c931bec6f645ad8b5a4c2271cc4c905ee1ad2474c65b0f2e23a46da89169c6f232c8f792949c3b19a420589f29c0f0434b174df58bee54b26f6c4d12cf537a626987172da5218637d84d12cf6218442480330072194c9ca4ddd973e0ed45af478b85b21e2a4bec0df04a6) (ReplayFast.packedGroup 6 0x57dc48a834b1d120d6478b93310a72465461e8f9d085a2a321ebc56d0ab64c1c00c8681266215b42ad9307129a0af42b790150032146c7c48371a59a2b3456592f315910d160fc83190ffd0c8e8958fce846b0f5cbc1878d0dbe4e1200cc019046a4b12176cbe917c62f7498f8bde846b1c6c2ad856d26864af4318801902060bb43b3816304690bb600c837b003215b42ad81030e361d4c22a83c502064af431886270e364c1c48c936f27164c24a4a4235a87e511a0edd63928163b1a08bc1db259d00662ad856d268600641768dcd0d0247842b592bd0c4e18dc80a83451cfe075c3189307057a0f2438d872f0ece0bec147819b059609b41918a2918ae44c411a8705206e045c3a781871716023c54395ef158e07ecb2287e50fce38bc40a80ab06e20c7447e4c578ab615b48c44ac79cfe3ba482e90511d523d8c18e920f04aa40d2540c45d007d23f68558e7c86474f6c191434581ea0c0417d818d282d0bb61a285d305da156c2b693430032075c95e86370c4e4c1c8f0819b05925dc496788fd25324a34175904125963ee247ec74f1dc243247b890c3063a2a021a2c2ed0ab615b49a1801903ae05c495e86310c6e189c98391e1057a1c6c3b3819b05920c8c7449771259e3ba42b58e81232a03ec7c48ee111fa3b9c64c824f1ded0c8e22696b50e0a0d143a942ed831e00662ad856d260e478415e934305da1c143a387432d6a15bc00c8535035e1a04b9382fb051e0f0c7539771237a2b1c1918eeb06b23d7c7ab8f3c864733841ac832318ad2a4e0da8f4486473c5c1918e7f1d1241e49668ff11526095c3d387ab00da38bc3de88451e0654e4a7b8ed098af3a247b28eab20423ae2563c3c9150d2a4e0a881571eed00662b6855b23c20bb43a1856f0e0a5ad43a39307003206bc2b58e81232a30fc80f8a931f06054408087ff1daa22449e247ff8126532c0f9828f0fc61ffc1e34a93a03e46547ad8a931daa06d44488f469527532ca64828f095e11b47708ac9158e175486b40198ada0bb43a1856f0e8e06c400c81af0ad60f1c8ca8c3f203e0a3ca6581511eb63e0a176c55b0ada4af4318930723c20af49a186810ade06bc2b582ed2ee20bec62b83c3237a0f246708a87a59a2acc53c8a8715264c6c56642ed8ade15ac2b6855b035e4af431882ed0e9e465461f901f2ee2315c76a8d1b051e4e7268dd4cb299a05447a942ed8ade15ac740856d0ab606bc95e86310c6e189c9a1871b0ece1d4c80a8c571d9a4ee45c58e810ada156c98388610a6e14d495e862723c20af434082ed1ffa442c0678fa91dc2346a176c5d30c6e189c983828f058e09c45148ef105da3a5c81742ed85da4a32766d25727b60e6c6de4345a6120d12670c94720390bb67788b8b19c207cc3f28e2f05da532ca7b900a85db3aec1768efd1d993ff607d888501a2009cb0d4e979716338474b8ffd201a097c77e407b8a6e14d403d502fa5ea410280ac55b0ada5dc22ccc59920a5400e1868342894b57ccaa384a49fd73eec0dd90ce91fb23f44878905260224027c4d19522f24a743428f889fb3035c06e8e849dff09fc77f4f89a58641ba7aecf75244e3d748014f03a01a44b49b18f349def3b8491381511ee12a360a8926c8fff0e1c3ff4a81acfe3eea533ca8d14ce0edc5404d1ba79a4292670d0631d56410c7f5902f2061337636986e90dce33724ebcce113ad20864108d1a9dc73b8c93f4eeb9e063bac0da92629dd73bdc0d98eea80f701ec03a83009db73cfc80a81bf1fb13b568ca901f03664a0c8a086851fbd30fe75e8edb0d0a3b5261ecf711f121a147c14c35987e30d461e885118854f8612f9226a78b465480f81b51e7d3eb680f81b51e453ea67d493c51df606e47cb4e979d1206cc7d68e9720623f3a9e6c0491d123af486c90c31ff2095481853c5836a06cc77753bd81da01ea9dcd3b920dd3c0e7d18f03037e3f9a9dccfd92a3240528a0d1411ff14e769ce83c6a32b465482153a5a0ae3e8c0e08fe6a73f00d493650c1a1823d129aacaad26aa176455441d783ae54ca9c5d36f22ae0c1c11494a8a6df455c1839708a337466c1e35355a6aa2ab297bc6e90dce4bda9b5c30d067d4d565508aa32ece2aba9a8cd3d299d3ba60238ee89ebb3dd47ae9226810f022c043478580ee01cc29c467f8f0a19fcb68534d810a020429c533188aa182c043c0870a714c9ea0993990a7128a61058a28a5eb3ee40d98ff698af058c62b52ed84ea3a2a942c6290c760b2a893c2a70572190a7a6c6290c760b2262bc767028a1c9ca1f48c38c4e5be245cc6f71172230a2efc5df0bb2315a5c5cf4d17150af6223842885530aa415e5013a50a2c1a7b4d54b2a92061a15fc3b915f10aae15f82aa972718b4b464b918d022e4c2ef8b9094d329a41da8a729ebb10ec21a91269eb705440ab8f689eaf06d4809492192423d5c7ad831b1eb942067b590bf063e4202814c64928ee4bb27afd0291ebd4bb637e873ca26f055caac4f17809601240228f16a263009c9934ea7855e0bea744c035007200cc74445a18b42083c9764e819d023a9a801d137085e44c2774c04b1dd131960d9900297172e2c7a5814d1eb5306e97a8c651835474607680c9019e00a405184272ab9406e62e84a09d03038c7404ea79d02039c06f8ea69f5f00a4b294ee194ea0bac5354df9a036)))) (q (q (ReplayFast.packedGroup 6 0x1d167ee874520b135a66be81b31ad135fe8f38d7e9837329c7d28f6092df00d4992896e9833095412f90a481ab3f6406a8f0682330464b2c42ef983630641778c2898eb1ba4097834295072abc5518aa5153a31d45414f939f264e9280acc07174a0ed45b24f839f062fe2535ca6b155e0ee45414faf92563ebc9b547578da61b6c3ab500d81be097c2834e978bf617e4046420d841a56d2352ce9720ed1a6635286992b55171e83881b7223d141e14c85070b8d29a631686350d61299e5348a669fbb1d147ee46dd8be22602123c6dd0dd6091a805c7211fb53f26183833e8a0314047cac0292b013be602480451e35314677c81b718a13be680381bd1df11d167e492e51f291cfe3a2873f0dd9401646195c69ffb18bc31b86b09f8f3f8415880272bc93e4e7c981b703663f1a7c9d00503763e4a7e4c1b703663f22060c1b501813b960da81b31dc92a6e07280e321bd2a3e5418aaf076a2a3a534ca6907660ee454d4f2fa1563b72741c0dd01ae3a0a32ecf2f1f9206e482c42278cba089a7efc3212cfd3f767f481c11f4d3eae082952695db3c3c7d581b9205508a62cf82292e05121639084848d7f1afc5764fdb8206501a5c0c6fb0df21bf45c04b1f8caa2c7a7e8cca918c24d7466f4fcf816a03ea7d9c6f126fd3ec638794890e711bce37987389f5b198cb8885409f2f2bf458183f515f13e26b9b8b24952f0c1c1bd93670e425c2254aca95152e0fd45484f8395fa0edc5d1438f871e22ea44dc89b03f50e061c183809eef36d43a84283850600c2060c0d701813d963388a169ebf2d9c1dc8b009ebb1c8491a4f5b9efa43cc18f908c9eaf3c140e28fa69ea718b431a86b29dc335f46ce81b51a651afe77083cf0d7d3d3e33a8f3c95eb0c7c14b8af49e7b1144bca4f318c6218a496e86ac9e2f05b49154f039faa3f7c2dc8fb29dfb038c06e8eba88a3115422886b49def0f2c4474b858dee1bd45c24ef197ea30641fa8bd480ab11b402a4eeb809a014c2514ee9849600c256fc4d1251d2a2656f8a891a0e29c2773c2f505ee0232770ca99079a29fa76ac5910bd53b36334871523593b1e33c965109412c4e62a8b13171e341c66743818702023275cd1f723f21dba5e3cbad079a2cba58fc64d16051afe1e88b1e853f235c14f86be96b31934afd4aed978e2bb41e58b589d5701349de4ea78286079a74bc1b722453a2632491e512f539f632495a712f5381e36b836095532aa470381c103863bba703cefb038a3e5a554cf311f9606fc8044a7587be10bc2084827951e2a0c5588aa9104e29d2507c9472362283a6fcd065078a46ba098c10502612e2e5c58d9e9beb5dd483b4d7f9a9a0d8a006c0e10019132ea5784ca80ab10c402a449382a2124a697d64520a108d62a78234918b0544462494782e2251a262c679098904c60a581309a3706dc0fa4cf183aa5de2099c149026533863a79574994f05447a74c5f84e2482a10ec2510439316e3cb8df49453099451443ed88c60fb262bc64f194d18863b08620890719ac241405581c201520e9c6fd03a5124e06e84929727198498c4b8b9c7e06dc6bf4acb89462b2c25380531a5d091e1238364959b33c44cb83cb17651466984956d0a312a367c38a8d21f52b2e25184f3159318e431884a6958f154c2514a939fa23f6c2dc8fb0951b0c7c84b4a87950e2e4cb1a45df8c82084c62e407b8bbe01ea345cfe920963d8c815868b20692a1e5c982c70c6e128247ed11b2d3643323ffd07520821a1483544ed81ca038c7fa43d787ae039407190e087af4104073906a86e3039406b8f3c85db1c5c3bc921109d908be5e885d517a50436086907683af03bc96f410da03a06cc7ee407b98be316a00cc07b0d024c9c03d855b0ada00640b3856f260e1a0499887b9032a5dc4b078ed526a901ee2b6868100324054b07810d00f615b42ad9015021a0064b078681257a18c43b381ab0c6e189c17d82cb03ae5614a1641d7a57a09b4514941305f618c438d8767260e16d4703822f0ea5043600c81a9202a156c2b692bd0c6e189c00c81ab059215ac00c855b0ada4af431887670e36067c0d581952c1e189c98381d70e9e1d0c0868e0712320c1c9b384db06ca00bc902906483af4af431887670e3618dc76a8ee1232e381c36b9583075a1fba00cc56d0ab62a1c34082ed264e1a042b6855b260e00641b881630ffe2454a2382ed266200b4abd81d729be15ac15e8ee3187a46541eb803502a20d2c1ac8f9d1e2e3d72176c01906e2058c2b6855b122a511c089811529be15ac98382bd0ece146c38d8f7305d90f5e8ca901f278a3eb43428a9285db4b341768bc886e323f480a856d0ab64c1c34083d7003223f40cc87ff202a15b42ad91bd19c20dc203dc53701e20c04139807a91fb1ffc00c88fd151a15ac2b6855b260e1a040cc93311da92a362b6855b06e22a1e39391be86e323f42b58019202a15b42ad93070a360af49f5837091fb15ac2ad856d23c20064a6f87ff11fa25360cc8fa891fb15b42ad91e10032537c98382bd202a47849668a9e80f71c6c29a807b204a16d636b8364844f089c2da47ff834600623c6d0c120e90f5e2b5894d2826474200cc3d700321a0499343d78ad60f5a216cdf920e90f5e2b68ca1202a0f5c00c934d019d0f5e2b78e81003215b42ad93070d02253415e83d702c6) (ReplayFast.packedGroup 6 0x46c00586db0b1218a42c586d30aba06642b8819b0ea249746f5827725b61e042648bc32b4a010499c837f0eaf34642c489db13fa0fd4509437f8db61b4c3a8858f0b123d343988db9104238ca08dc00b0db61b4c117800b0ae2002c08d81650db61624314858b0da61d4492e8deb04ee4b6c3c084c91a6a2f0c020855d009a275c8f1933903ce240a08dc00b0db61b4c08d822f8ae21d5208dc37b0dce002c36d86e90b1218a42c586d3045e15742b8875124ba37ac13b92db0f0213245e195a50082046c99c837f009a28721bfccd12042275c481422f801615c400580f3294a1b9c39786db0c761ba431486d30ea249746f582770082046c66589d70aba06b40f383ad06fe0b14533400b80160654413400b8da61b6c11787550eae1e5ca55800b0c761ba42c486290b1e337419e873104e2271c90882c899bb209c1178757001652e466e9285191133760d4882780161ba411787571a32162419f94b926a108be1178195001608bca718827250a0dec644c63b0dd20eb48dc93d7029e22c24b1cd1900721e9c9368e2f1b3235c4abe8cf4916336446ba8d63036634641f78d911ab23404a648d74904f06a411745319b7e09446ed423f9b220564712422f845e209ca7e9271001614c4357823f19ee1cbc3748343250a157c9eb86af073e010c02889d5236a39a2413c22f0e96487a092d2771a320fbca008963024914c6357872f1a3238947108d01001e3512117c1990a6249c43cb8d1900161abc397863b0dd20eb41bf94fd0686208413980f1060602cc1178d9b1a76536c6b8422f99ee346401c85890b1605d46a092f703f6533c778834f0fce4ecca1b87ab045e26641fa89ac90431ba41a1863b0c520b149eb453183321cbc3a58d190a6239ba1bfcd191c4a3514a6d8d74801706ac005414f9ace053a180cd8d1c16366a005c19b035a0dfc92487970abe1d5c4589221001609d4180400b8dd21d5c41083410c7618a40058dbc904316242c794b9078a1cc2005c6af047e1d5c67b872f1a3200e431d83c12c3a52e46448e4d27d234fc024800b1042409c0a284e52d2e33b46cd48218d5e3b8441046af9a3210dc21c8e5c86ff49243a587930f2e157c0cd81ad0d5e0ec4374837b06fe0bec96b827328260c047458071204233744138d4699ef353ca7c423f8e5e34640ba8e871b3636640078cf48017012468c80390f4e1ea471787fb047e259c0058db72ad633da413c58b159a209a69fc72f1a3233e46e98dd1001e34fa676cd1900721e9cb4b8e2f1cba35ec1928d0a8d5f06b4740819b1a320fbc72380390c761ba42c4858b0b1e0df41bd94fd19da1abc1e38d4f075e3964b16834b1aba35a491348219a3200e4771882129c2353c9135249835606b490fcd191cde10e43978d191cde39946aa800f1a21337636d86e10696539466e48c99a320fbc4644e3b993631b46548c9310a22b4a6a3c72f1a3238ec6a394db1aed485e138833c9c9b369c7264b498efe19c43be8717245e2d226c6c15b02b23632726d6031bbd356e91d8be09a673934699414f9b36053c6ad4d5d8092011c6ae51b59a3200e48da84dd1aa1484645883009b4f09641298da6a4170ac4a36489d966a2c9c594889d165932364d789c30bae26da3e8c7d1191a2c0a45fc07700ea22fa254c26b06c9078e0f1960e8247048ca0c84a88f7711fc3dd4fb38ca63eca1afce7106bd47e634a92a49f1f19547d94c1998323e3a837d06f06c53e361af949904993bce7c681b91de547de35a942b0d65479e3968364a3cb0b0cb8d82c8a0270514015811328dd329e0aa81591eb1321612b909a972b5c346428b94904320846c549ff8c5e27fa60dc5c313010b066538c1a855b0ab416086429f4b404c6144d1f8a22014c68f4f4b8d9e1b5428944fd97ba2f2c5fd8bef23fa2fe2279c4fd09e5306e7d28c1b029e3d2a84ec0ff13c14126024909c9ec341a439a906c918b231490b904902a6055c7b050378bde40da8f0c2710461149e21e8526a3a35344614512ba256248a3f8c7190fe10bae1758e7ca3972fac2058c268f7710c43dd441f883e303a4cac6591329231e46392b1243d46fe97684a69f5b134c7d651b189a613445f64ff397c212bc5e74e9b9d363fcc2368ff4a037160c3368e5a884f00bc2134ee9897a406a2e5c72b2d3e172c20e8ee8a3035364a6b826f008112262058488a2f3194c57c50df8ce2437a8a8c66321bd44b61758b26a2571e8c473928aa2374da427c851b2d7543be2c091808ef709fc1e6877aa1bf1c5c8d6438182060e0286bd3991a59105e2f984168e6f1bc439b438187021d52290c7170e32309a244c52105be12222ddc5bb0b351cf6bc088ce8d13475c9d045bb8ba6465a259c70f274511e638287508503160c3af86490de21764388873d0d12235c46a8897113e222cb4085bb0d0e59dc39b8253081212cc23c815b0f5222843fd827f050208fa860c27f2be122e618288b8a1571bec37e8b62814b0f9c052509785a221f2843cb9317551b7e36f8754a0f3117c8e59752a0df58b41b44e118dfa0fca168c64b05a1120e20584828d9b3844924876c899f133c3664417882e5a7a831c49b22a14176378947b27413d3e7a786b2a06311fcaa2502fa10e43ba810c1eb0696079a18ac289062a084a7eec62d0c6a1ab231ec6330c7a129a246c48d2e75)) (q (ReplayFast.packedGroup 6 0x314482c42e9895e40a2162c4a1150e19f473842b78016554a151c305230508fe36b86de845f0f3c5d14015886e0052106c6710ef5065e24684a282eb1aa486b40d5815203520a7c6f1170904be151820c824f1bfc62b412580a231ca08dc61f0c32185a085c7192c3102be224883a811f1e0c33f407b8dfe44ba00ac46d01c255ac73d84ba801f31045168c428017003c029804f00161b6c3738015248e1e144fe40158016003c45f8053009e01dc2c4855f0ab6157479891e3002a1d5c5cb93a707ee28fa00ad1e3001622fc029804f0b12162c50c8a3b148e340c5cb400f801e15c42ae8e74801f023c318800f0ada002c68c85890c52162c00a83290d5a39e47328d1107ee11b403d408f8352003c2b686310c5206b400a85890b1e4ed4374834300160ca4356800b1e2e2e5200ac00f0ada18a431894290016162c2c482ef2e15003e3188629001e15d42b081a5033e068c101820504020e7c00a82b70d5a09d431886db0f0e042c31c86e70dd2162c2c78a610a1e12841ed906f112238f45cc8d33132e2b0a00ac63b0c520b243a4400f802a003c0ca81ab058a1abc68c808f015e0c04092828f114e275c08d8d9919ea361c070846d25a9046e162800f0356065400a808f015e0c04357811a824b1ba4097833d1911046e0ba8d19114e275c4b1804906fe262a057c00b29c605949159285024e3344053c0ed2c8d023e00585890b1653cc2bf808f014e4982047c00b05d20214a7192852c8d005600781ab058a18ec31482c902360e7c0ca86af001618c42c4858b0b1e322400a86b1011e0854a7182330602093c4b182ef135a5d444e4408f8c5218c4358863b0592002c2c4858b19f62bd43a982ef0532343a00ac63b0c520b2408d86af00161b6c31886e70dd216242c5858f0c061cc434086b3067a157c19c84490a1e359400a81b12c5a08fc0478d9d1a3200e491381591be635ec2838d0a811f369c6e18da8802b18ec31482c92c1e053c45887ef1ad23672007c2c506260e7c1178d1907de1ba4007833f173653ec9eb8d3d1c4a35646a284dd16e9003e1628313073e06bc00a822f19ee1abc68c808f0666157c0cb87950a460a3ca7d81250632229cae28d991b3633d469d88c91b4239fca70800f241e178c05745238016346436d86e70dd21b842c586d318ea04bcb5594d727ae276c28992871c4a351470d94c31ac504960ba828f29f60c64ae283db024a1f940f98acd1c79065e67b86af0016346401c86db0c621b9c2c5858f0b1a1e643c7834b1b9a57d40cb85131aba2b242158d9d267230045028e530a46149c63a86048a4f0a3ca7d83190249148e3f2886f0f4e07cc29385dd0f190cce31886290d5a0ade0058d1907de294c199970c811f09cc357800b0b12162c2e994f305d2531c298857f08920c6414795c51cfe0adc04785470a45049609285a119de024468a45239a320fbc2c58e651a22294c5e1846d1869023e67b86db0b16163c2c683db0ab234142728031011e16843f2886f03f6366c46485228b4338bc09280ab19dd08be31d862905921ba42c4858f142618ec31482c90c6214c4358822f10422bd2298c00b0dd216242c787310686531a189c58b0b120c4c00582c50a6253cc2af95cd19ee1abc68c88a713aa1a146cc85a119e91a1641380491bad14c6ae68cf70a610dfe67c846d1ba10c4e0cd82c50626157c1bf4333801616242c5833286ff34646ce8e5f1a1a11b41bf4333993e299a189c00b0c621624314858b0d66287430183330fa10b160d681a903320b1437485890b1e4ed41a1839f18b24f549eb8ca4858b06b40d481990e9a157c1cf86e90b12163c16293d5194a20849eb8731045e0cfa162c39f00163464318863b0dd21624314858b016602d41628ae725ee0c4c19f94b9299e1ac477882ef0d0a38b418e8d528627346436d86310b12162c1a5878f027a0c4c813810b138e38f46528a9507120f3444e4ca59a3236447128d451aea349c2d1c4dd0b45209e68c803902ea49b23a6c39f0dd216242c7874d276a0d0c4138c598dd216242c793b50686002c68c80b325ee5aac9a8474d8016346431885890c52162c35986030e992f0e68c83ef1b46355452992588a63229c68c83ef14a614c23a4c63100161624314858b0d662874301874895eb002c68c83ef0b12162c6ac89db1c5a01ee03d8c58938f2b344e34a67801616242c58ca48a6334647328d110a620032053c6390c76373c05380ed03c25ddc0674a1d801618c42c486290b161acc301924d297e30a24fed3390ead002e0058573001615bc4fe4a13867e08dc9eb86e9067e53ec68c83ef1bc635146d78d011ab22bd470249fd801615d4005819f0346487a4edcd191b5e165471649d793ae098c12b8dc493af383412a8dd8938f364c69481b51aed25f60788fcc904f4f5c71947539a3216247cb474da49a3bc23a4c22f0fa1002e3a6800b0db61b4c3a4856d0ea51a167048ddf0d0a38323a4c00b0e9259aa3e8c63b0c520b1c68c83ef0b121f423a6c00b0e9a59aa2d0c8c9001908fe68c80391c4a35d411f8d011b5e378c6e48439052e01244be43339a320fbc36d86e70dc21624369826f066616821bfcd191aa239a46be8d0d09ba4e6a117cd1907de18a42c7826f2695046e0ba8d9901ce362a005c11b00161b4c36d822e82370dfc0ca811a86ff) (q (ReplayFast.packedGroup 6 0x304c1088c2b04222f640fb8211070a107421f8bf88b5b089419e443f8c9611745d88b3324d2454460385490286144420390c1184a108431d8be91ca221f220ec21118650e161088c13042230ac0fb8211074630cc175cbd90cc611749758c0685a31c84b0d85ad1ee508461088c0f042247fc0fb864905a230545169719119e454c3018549028614445e78ba705d61b0438a8b2904fe48045f0842118190baebd891dc85a308440fb8c150746180a108c211116909e6bc58c02842309e40fb89fd05a22f2c37d978b23922f342a481430a222e7c10884211791084659083cd04222f4a168c8c713f90ace1e697350d82477213cc1f702fa58741d182ff050a0ec45878279192230b43b888cf10ee4a9c622978b189909e60fb961d050a0bec587817d05fe06b40d583b104f20e8c0d882b30cc647244bd88d7119e454cb8783290c3239f4256843f1d020b442bf87990e5e0bac72d8bcc85d737c46c48ca724a10b462a688c7186d0ace0fb961d050a0bec587817d05fe06b40d583b10512190431b8279030a0f4cad091ff036228c416881e903d604f409b8031070a12b42b895bb056612f412782eb0df61db446b88d5113e217c7248ebd21d2410c34690dd01ba1104653804b244d0bae5a282eb16210e165ed938f08ba235c467889f2b3e48645f584a1083a309a168c1b10abe15742a682d11d02174c61e8c3f232a407c08091a902a23474a6442e982aa5a82168c64905a234746958c3a85a331246378b870cca0ba20fbc38518260e144ea8c0f0e4e1d9c32482d10abe1e4c50c832b18222f3c5f797192cd2235c46a8c0b154a268c5d38b29147e227c42f936507963bdc18384cd0a3e303433d81f716020f14b3342d1954a32849a3872717c22f3c2578bef14ee30449748b9311ae303433d82d094ef4da43248ba7147f2ca4431d6df16cd148e6088b9318190e164ea838518562abc5fc85230abe1e4c5ec8a19185e2ec459986f502e60f2cb26452397b232845fc848b97d2463c599438593aa122c2af8571150a28641c28aab17ea2f54b378bac870b1e4c2918a770df65c6446b889f119e2354431932117ae28fc5908b9f13de0e1428f8bd28a472f2c5508bf7164a2e8c378866704fe05cc2914a858f26157c50c8a851852300c95a8bd4950b1e4c51d86fb2e32233c43b917f14ce29de9908a9c94cf299c5908e4f173d299eb5e92a917492866b10819b2ce926ae1e0892a8917275424588b597ea4c845ea448ba68e328450c85470afe122c5298bcb095a4c1c442cbf717262fca245c547170618dc313857f260e1c943b389ab069637b43ac88b50e0a22142454a199942286451d8a538df64c84b8c8a47919e28fe43b892317912866650936914324c846ee86491a562f2250ccaa114322f2a51dcbcb17da4ad45fb467f979a2f24590867f17a5286622e91b1164a2f7429d84af255927564ea8a19182528761e88b28943327546078a1913aa2872516c6fb17dd28765528bef0df65c64467915326ea2ca250cc9d51829275e1e7937702e6117436182e293ab27545ec89d713aa2fe455791710f46239c509d375166527564eb8a1326422752509c9d51542281646391df26ea2d024f7c67d261651d421089ef09b231724fecc6317b5188e0b986fb060a0ed43b6803f119e188cb7042eb8cce0baa4eaca9d13ba27546228b390ce25daa4eac9d5179527761e88b2093b72a9c55187051099275e5ed8bfb264230ca4eac6632ed5271e65a8c49170e325458886fd07724cea4d6c4c11add265e327865716051e463c8936916d126265d084af1759258e2a5857e92534de413d915e92334b7c6fa480b8e32120a37cc6fb0df2328a1bac25f10160dd2464c1d71be9002e005942e917f002c8fc44f3801613ca156c00b05591cfe005873e8d33002c34c433180160cc2458c00b2015229e0059126913b002c7ed486f8016556a155c00b05550aa600582a89077002c7f642a580160a92413c00b23d5172600585c89043002cb94433780160cda245c00b09151f460058d968f1f002cae9478d801627723c3c00b1ad51e1600595aa8f07002c494477b801654c23abc00b2a550cbe005832e8ea7002cac2474d80165242286c00b0a191d26005943e8e63002c9fe46ed80162462374c00b27011b9e00593ae8dc3002c9df46df8016372a36dc00b236513c600584f08da7002c81646438016190a357c00b0dd91a1e54e91fd153d1a16491917d242518c6a2789228a3f222c32486fb0cc259044c492f32cee176412980490a3e18c4343467f8816118231dcbf912462fa231cc1411a3d18c60738eae8c5331f4a328c7a8c3f302c5168c0c8c33198c744461787be1042302c6f10df632ca301c64917fa2fbcb8786fb2629108e21188cf22a61776b878bfc88475c6421186fb16fd16861da86068b1f18bc31b86ac8b1b210425c458ba542301a2c4caa3154e2a9452d8a9c8a63475c94545278cb21ac2189c77d26ea4e4c189430186021df2151cac114ee2a145488ab5156e0f34151452388ba19243af97191ce64cbc46b45078cc65e944bd448d9fca3f9c2368e9887ef3a3c7d1846d1f410fbe7c8846d1d190e7e6048c1525522f6a1bfcf2f1ec50cce2c185d911710ca68968afe86271c5c5a543018e1e1c5c56d42ef8e1e1ce20e1c2ef18a23fa40e18f0485df) (ReplayFast.packedGroup 6 0xb41f486e90e8e58740a2836307920a7c1d68171002a3d7c3af8a6b23624e44af78aed0a7a0c6c346887c802b3ca476191072202024400a429f8762066c3b68a0f119e21dc8a9897b269e1c5c9098ac483cb1e5c10785f1047e521c32d86450d6a1c7433a89e305aa465c5c082c70eb215fc9e4834f24f65f3491e876d053e26b42a4861903c90a7e14f841d0a46151421f441d919e45fc43b927b0b120a7c1cf8a6713a90b1e10785f10f2e08fc35a94870cb61c7433a89e3232e39b469b855b0a5a14d429b8e8b12fa4d8420e9551005a04ac30c81ae847f1e5c2b584c9098e32dc3ac420f8f2e08fc29a8537070a083c77385b50ab60b1c1e9817d03d50b1e3cb823f0a6a083c29b8ee70d2a156c2b5852d070a16d43c882c68d2b1c84087875d00f217dc382930904da465c97d86ae8b6b1c840768eab2f9a1b740ef8cb70b690b1e773841d058d18660b88b1f24f62e043b688cf10ee0a7c29191b127221502163c2c7163e1862163c10f232e22c41639366883b043c0d583c7060e0dec8cb88b106820b1e34a869f24ea04bc321420f847e0e142b5879713fe58743cb823f0ab615ac29b83850d6a18047a98db5098a1d3cbbf89ff0e42107432d80b51f9e5bbc16383c51bf2083c1b281df27bd107658f841d0c4a121430cd27b17021db4442829e890b50447389366883b1c841e4841d090a22142d04485952e4b140ef81a901f510760d583c7035a0c1c1a080fb1bf2077c1b243858e4208fc2ad81ff0a6e14d4296856b0f2e043c2428ee712c60c3c20e83c90dc218641c246e18cf21e4437080ed0c5a032497397b6883b0c3c390841d0336237c13396ec883b0c3c390810f0b7a0ebc837862f0c6e21bc3a186ac870b0e1420e910f1ebe1d7c8d893910a7621f43d1868d11ce0ee4585920916091076390810310de2a5a1c2cb1f07620f045c0876d119e454c5a48385138e32721c2c385083925ee5678ae512462b524b1cee703fe043c1ed869d24f60f1c88747918cf23e2a36ec72101da3aacbe68cb71c0d1a76390810310de13e2312c1ab23351216390810f0d6a1d0c3a7886f090a0c3c374836522ce1b72242c721021e1ad43a1886f0e9e18040ff83db090918663ae93091ee50b4e187872102060dec169886f06c90a862058d78847f1e5c9b48721246a2e0411f94631166258c0ff8dc10aba0f2415085a197e22d8c5d18b59164910fe93d8b1f14590a866e083c911661c8491a936905422e9c605864d12f50a86459867726d213449c8853b10fa22043d18897246e236415085d30d5a191432d927b0ed90a866e083c911665b1c9b492b9251a4dcc3c886b716bd08fe3cb8721246a4da421f857f095a130426484c7196e08fc3ac86a90b4218841508bfb163e1d7c30c42a18afe1aa431082a10afe1aa42608621170218942914621850a0f0c31046258ebe13449c8853b0f4623643b783b10c4a0a14310d2d703325bba2d0c797087e1d64390923526d2168470b8bfb0ba6307c2cd8bda8b431e5c2bf87590d3a1304390923526d218843cb93690b4118862e9862118162f3c5d38a3f0b351886442857f095a13445c093910a7621f43d1884911b21dbc1d88ddd0ca6188423883b5299d221693d8b1f0a4634ac5e4888516c1293653b8c1493ab2f3c5d386532f6225ea3d2d31717ad10fe3909369246a10fc5f78bfb0b420c3c4ea83c325ae4c740b883c9270e1e8c3d249d597022c7c1f9876b23f62fb4467854522a648bc63542a197e22d8c5f98bcb15fa2c9433482a08b432d8c5f98ba3164a1c542d0429f97e22d8c4cc8ba3053e2bf221fd3690e4248d45c0855d23fe10fc526830f13aa0e1432d83c325ae45640b8821512f32f6c4bc8c1e93ab0c3c5c0855d13aa0f0c96b931d02e20f24bce935e93ab0c3c58f862513aa1db2312c3b10c4a2be41dc8b5e8c4b2c7c22e91710f46239c54285830cd2482431283c92f452a165b58c171a0e2c12526ca4d1c2e29de68e8bda949b29343b789d5919e21dc4ea915a949b4c846ee4621974218845d449d5a72248ec419854d0b1110fe9b48721246a2e04526861f061e107432d83c322b24c7410a83c9182a0fc66068c0b179e0fc4904441d887e3d7c4ea841d0eda233c8a993751625187e30f8c5515ca2e3c5e08b530ca62b34afd4a4da6d21c8491a8a4d2c3a0a142914a4d982a187e5d38a3f2f62187a51fc3b516cd28b637d8d1d148e1db250cc65b0da5258e3ca84c112c51a363468af293ab2a2455c45e9a35a18743348cdf149a17a220dcc5d083600c24d1d2b7179d25ee59495fb16cd22d688f911309ba3df2456d6e503d1221657d8d0717c51a365b08b152d262da230ccbdb16162cd45f58c1f04f619cc8774523979e2c045b38d0718150e161c28bda887f19543298b0c870b3474329917110fa21245858385183d107659b8b4d15e2341c58c438587ea559cbbe42a184f60a820fbc1f70422153c6568d3907b228643c9942124be0e146098bcf181e3fcc29143858a9e0f64a108cad0f2634e41c28bd9185630bc22e864b166630945f48bb104fe1764acf88ad2cc90e162a783d9284232b43c98d3927220e1420e8b2f26662f9461096dd17a9107669c93910a9e0f64a108cad0f26107437d9719119e21dc8ad441d979622142578bdc870b2ebc5d68bab173e26245c942118422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c16a838518a631846238abf1872134438a89dd2da5062e007818a831b132465b418b8f2e07f442686d50e3e14b428a84070a26152434e91d500de314c6238abf1872118459d400f8a5a1c7c3cb81fd109a1b548ea8759130e1a3407a86d5020605a445b827303de1bbc36b94631a6a02347ee84190c06003cb90822f07920ff40b8818d0316591c299865b0da60b2c32f821517965dac1f8422f831e0eba007c00f22f6314c6308c47157e2ddc5da84d10e2a19a4970400f9bba003c3528bce801f2ad4117800e8d4b291c3b7468d8a5a1e5c0fe87590d6a131c26485690a8632da301c545082a5eda299cc6918c22afc61c8b3b0e2a48ca0fec533179e14cc0fe86030bfe18044c3868f0d3a1a3455d8abf156626cc55a468d8c02180c2ff868f0a661a3400a8c468d1b1a3429985f109a21a9435f8c610e2a5b4c1e88b3a8d7f180430185ff0d1e0052352c6010c0617fc347869d0a66005461c469d8f2e1304419468d8a66518c5ed45338c02180c2ff868f03fa17c41c28533130e174c5fc86b718391a1e3298b810ed91a0e65a9209195107f62a481fc8a6717fc30186010d1e14cc2a486030be2174c4c39463070a336c6668cd319362b8c9218715110e454c9bc8b508a67180c2ff86010a5a1e5c2998f4b0d1e15fc09d8d348a6717fc30186010e3e14b43cb810f0eaa1a0c26b868f0c0618042f8852d0f2e15fc2608d352b461d6a0fec6030bfe18042f8852d0f2e07f44d6857f0a6634d2341c71f0a5a1abc1a385128cff28945138a0117764822301c9870ba6180a312ca41141a28bc35b89ec8c3327c45088a350d6e290a301c9af1352266c35b898c8bb703c490545cb812e05da2dac1bd05b202fa261c89d060e130a2d6c52d003116268c6886e881310242ed93ba881b10c4236882f0819150e02791c28a7b194c37d8305076a1c0cbad4507861e4b5a1a0c1ab0681133eb4f80530b950b9e3c9854f26850b9622f8673017a4e0c13f83cb02e60b944dd8823104a150c0718807109e1f8426a82e72e464cb40e482530862052c4f0443f879e3b32211c5830e32133c465441d8bb22142199c71106650c2e18585ac86c71a5c321428782e23eb2141c28705050ca6378947c862701ec189836303ee156c00c8c2906522b6455e92b515c10d8e189934719421c9c03d86770bfa165c492855d06c62ab43788aa515464acc54e4363879219dc393836317ee2f5c9908c1086c71bc41b1841d076e10fc58084232962033a21fc6f1236205cc29e8e7310f62f345e596e70cfd108e5f78b2917fa2f8405e851d1e8510765d38ba5256a2e7a1cfd7ab174d0d8e1b191b1272214ec44087a3246e23643b686150ca645545cf43638ebe2e9c5f78bcf16522f84308865310fe1dd2194d34d20ee0794a999629203a409c0da8f46862701ec194430186260c02194c32906c62a9455691b1262d0d8e1b191b1262e2cc46278bf686c72f3c6088a1d1f650ca66188c0917b64ad460a42d38caa45e2168d7ad17722f049908bb6858f461cb3f8f8685671a1c55242a388aa3f7492d4289ac1e06ba114c6a52039083e33c84a683cb2464086407b802a07dc28d856d0ab615ac296806f036232b403d8769061e05f4ad0961d242a4b5c3178289076206ac0d682fb161e0b445c096b50eda233c8a981e5041e28c47b890e51ff2410c86c972d1d79083e17d970f065243aa0f2cb0f0eda233c43b88d510be07946078c9107e64a9c62641e5995e331c633974719c501ee28d852d041e32b415181e517f62ecc5ed8c1509a201ec11441e58cc6180c0f286490df65e2cb8c8bcd174a2c9c46b88cf08ba454c159420f995a083a151c4fd0df65c644678877054630245ed92b318290a8e30191b1272214ea03dcbb30762385c1db9367232e2c2c10a93db264601ec60f4229966a199c22e827f0df619243af876d007e235c46781711cb61a0cacf8611183e309c1e4867d1e0251040f4420f965e2eb46018bd517ea303c61683cd21bd01be00a81f70a6e14b42ad856d00de08a4541820f045246248559719119e21dc8a9839f2e1e4dd4593420fa312083c8c48b2f18062f546078c2d053f1c5cb804229861e1da4390810306f6465c1e0822910de0d949b3819504d639c4780943a80df00540fb85370a5a15ac2ad856d053e0b1c0ca81a92c5e46e401282a300de4d0c00c80d10792283c1b142a3ac5e00b4abd802523721c841ed8d7f0e8a1d4c5478d1305450b1e2b6855b0a5a14dc14f82c7268600641e48363175a2db41da82d286c72a2c53f8a992db22af2169cb2f175a2f5460791b11dfd0b1e1b18649058e385c1698bfa858f0b1c1d8819b035a108c83b85071f0e407476c88c702a22b34a64436387b61afc89142d38df61db44678877073d0b1e211910f118e377214fc2c70356583c9b384f9053e1d9c1ed42c7a32e0dec183872122ae4b1484c83c5053e1d9c1ed84f90c4a3c04809429f86f60c1c08187210d3a21bc1ed836514524af2114c76906f60c3c3908103232e0b4c8ab886f1e0208a2107cc9715a232bc5028c4483cb2f2c50b8bec802b1e5c10785f1047e521c31781e5061e00543ac93c9268900563cb81e511660c3c10785f1047e521c32d86450c5e1ad438e867513c60b548cb91af170239b469b956d0d02156c29685350a6e3a2c4be93612aa2) (ReplayFast.packedGroup 6 0x2a60b880ad01960ba47dd804f051e02a47b8860d035604240ae960f237243248d083071a421fba054c28f020e02b411f80cb015207e2083c0dd01ae3af49ea8f228153040414780cb03e61f8c3ed80a91d7a06b49ea90c91e460ecc2e540a983e61f8c3ed810106320474147817103de02a40498367035d02b606582e91f7602b40ea8ff9020e3dc40a8810103b206b475e80dd06890d9e0bb8387078d0a0e1ff90d883b3041c7b882e91f7602b40ef90cf03aa3fe406581ef009e43240d783891a364f548d587e5051e0c6418e83210fee0ef4861908300f64602083c2e91f7602b40ef90cf03aa3fe406581ef009e37fc6fd811d035606a408491b921924cdc75e83891a3603740498ba717622e8c5cf87e30fca134497486fb00f61f6c71788d5175e05dc9f1885f020e247c27088bb285a1ccc86140ad83de0ba47dd804f1e46035c0ec8ff906ce05748dc8319015a43942ae856b03d607dc69a834b049e488c86140ad835206ac14184ad1d7a032c0f782e91f76013c87481f702b25a7435a80ad07e2247a1b3cf2303b23fe406b80cb03de3dc494d815103e61f8c92993c306ce439475890eb2ada156cbaf41d985d23eec0ec90ea85d30ba487283678aba43aa174c2e903523af41748211208603940a580cb03e61f8c3f287cf1c5e0d9cab590d92ada437487582112086032c0ca855b1ff23eac8744367812606547fc42e98422410c072814b0196473c7b84219ab1a2554aaf809108d211bc8dd80aa84231584875418389224be2065c2111f7607bc8a0929d21d63fac10c81b1070a4afc87282e9013e032c023823f030643b41b3926c830708447dd81ef22824a7487581951ee203fc0cd90c9257e4394209855b21d25d7c0c183190642420c20cd40b005e5722209c1ef04224a748a08fbb21d606c404f80cb047e5114a0443f188da4f6c86c436784ae0d248524219a18606c40f7821122824a741c28fbb21d64afc87282e9013e032c0268047047e086475e819503363dc47d790c91fae1f243db8367244a420c60c82630416526c87695c9051e53dc86c4385806a00cc7b881911d790ba621e8431086e43a486e90d9093a13dc97c4211a1d606c414190e905d2142486e83851ff206547b8803507e210cc025823f042249b21f8c0e501ba035c8728ebd29663c8a108c1b105d2140c1088e0107e2430c60c8263147243b4407813b0e610fc61748503036238040b085c9069e0d1c08190a504ae43b439f954c870b0a0c174850921ba140c70081b7219e0d2c20983851ee2183415b4385836243a411f83f10709104e1ac8c1887e3039401a920285d30ba41c2c55d21c90c5e04080c885d306c4108814501020ba486781b7037a3fe496f8f2285d30a0c874843d036208440a281612c1e08fc1ac90a518320124072939f1ee10846141804f036208fc0f78025021204447b88ff9006a06d40db8f23219e032c1748477092e127487290dd06960d6c1ac8c1925460844340916885d304447fc81b51e4600940d880d08507156c87540cb81a60394065849721c909761a590ce847f38040ac81570296054487490c31f763dc4117c1092c1e0d4c1a386d109ea1aba10cd0eb03624fac0f78497093a439486e804b086206640d481ad1ff245047b890c9036e433c1a58359218630644b741fda1c63904871903c831b1c4c776415b82b621ca0c5c31702fe4b5a0b5d30116c500560b58b73002a2dc48558b630402256403d821116de2d9c5af851b031505ae5b8820112b201ec2a7801516da2dc48558b6312a62dbc1ec942116d65c6446b88d5113e147a00ac01516e61e54656401596e208044ac801502d5062e268870f0ca64ba4739832911aa217c44584e10e760404b78416b96de1c3c5b88b6326062d9a05dc0772b8101be0ff86770e361e5c91a85631329003e3cb852d0e3e518c4c381fd109a1d6436a86d70206003c037818d017605ac7a58eb323720d2c0c781a5075230cc70b8f7917f505ae8ea94630ad21ad4454841902d630cc70b8bfb1a3a187a0b5d1d5115209cc07a9721045e0d2c1fe83490a2a05c40bf8181082600c4109821517f625e460a40bb80de15843cb81fd109a1b5c2968f4b0e3e1b548ea806f02061d640c6818b0d6a0d2c0d2818f07523f7445486032372261c759800f0176194ca31816b04322a3c53d8a7d1a5629e210ccacd116a2c920b5c52d0f2e07f43ac818d03161ad438f884d0daa475403780f52c8e196c0d181a50a1e22a42098f4b0206050414182cb042a3f7430193ad0dae0d2c0c783a9130e02ec00784e502d6276c4578be282d7275410c83d102d50866bbe85a0831b080403740bb80de0804296879703fa213436a871f0e5e261c3ac800f00de475408186d70d0206340c586b51152106460988610175062e296879703fa1d6438f884d0daa47540c5418d930e307205dcb7117f22abc612977d087e1c5410c8bb1211617a2037c00f0a5a1c7c3cb81fd109a1b548ea898709ca1cbc34e823f0a9206340378be913922fe46098c1d155e18ec4e2866f0d6e4a44bbe887d10f60974427885f01760ba44c7423f8a5a1c7c3cb81fd109a1b548ea823f0afd0636296871f0f2e07f442686d523aa518c2a4806f1865003ea31800f17b5062e263818c801f003c34e852d0e3e1e5c0fe884d0daa47543ac818b0286)) (q (ReplayFast.packedGroup 6 0x523c0f3428786ce117c029804d009e29940c68a0d09a20ef450d838907661e5c4878a5904020a1c0f343bd809a014c027818d08be13942a195cb0af62974362928b06e2559443c43b388be014c026804f252a134c47091f50a82251c0df857b2b390e2650d8a0d00e6014c026807714ba14e428e9142870b014402685b91e3611fc85c436d80a6013489e8f4508fe45121b3c04d00a6128c4c942e985d2436a1a2c05300a20d0633a93c0865b1c3ca388a3c862f412c7de81b31ff50c369be920704d61ca433e85d1275612ac26c852f1dd10c0e9be920704d6150c09d84bd13dd0ba6790847f21c10aee17d8a3101210abe081830d0d5d0a761a0833c8527199422d84af090d0a0e40786ae82d72d6c5b88015151e37740b9816a846b05f411a41fd88164462099c15701c645da098c72d23aa1f42091cfa5012104867e081b320a103563a484f52c5102ee3298a8080d71694822833080130024795819b00123cac0d28efb00d63a140278eef20463c1a035c009035a3caa004c0091e0e068c0048f07033e3a140298f3b00a23c740278eef00423b7c05d8f1300d60354ae48f490b72173c4db40d5804601dc2008edf009e3bbc18c803b0f9221640288f1d01763c4c06a8f27065a05240048f070762014c79d8075067616449ad85a51e92095c2dc84350c36179404886812ef501ae0278eef00a23c7474280bb1e26002478380531e7601c401080751e6a10bc1ef806b0632040c01d81210f920a3c14c8837046602442c883f9060611b42f6875d2dee47b479f406b809e3bbc0288f1d01763c4c0358f088243014c79d8f35085e013c77781491d0a035401d87c30f921f3441e87b7106e21d40fe85791e86139c26e81230a4a185c444855481770a6c6b6406b9e6a013c777814901fe002478380531e76164403584dd0ade3d0a035cb17024100260298f3b00a23c74010807503de04c40998f1304623c24147859105063a147ec97171dbe02ec79a83df053a095c0358f4908da3cfc0048292853b014c79d8f35085e0a3c0278eef02960cec48e943108da13741498f3e850704c40998f1300ea008411880511e3a0ac4048825301c60a740278eef029607bc0298f3b067600d405d8f35085e25349134133809e3bbc0a580531e76014478e807300ea00dc12881331e6a0abc0d48edf1ada0a0c14787c92146200479f42af80a23c74098804f1dde3a1414d8d6d055d04ce0288f1d04a200dc0278eef0296014c79d833b085e04cc7428fd905361e9c6b68e2f1dbe53b40ca8efa826704cc14ec1a91dbd04ce0288f1d009e3bbc039807100ea01dc15d413180a23c740278eef00e601c403a807702623b7c0998fd901c6024414e8f13057735b41478fcc853b00747f041338632013c77781311dbe00ec3e488370f6e49dc01a814b03de0ec406a8f2700a63cec0288f1d00e601c4011807500ee0cec6428f4902663c4c19682bb0f4e502c79a83df05d216449ad855507f20a7479f8fcd08da3a12174c0511e3a094c04880d51e4e014c79d802100ea08cc9da828f1d0a07f400495e30e9e3d0a15dc0531e76008c217940b1e6904ce18c804f1dde04c476f803b0f921fcc01a814b00a63cec0288f1d00e601d419d82510412360410f8801244a3a142c88f3f085e56f479a41318632013c777814b01aa3c9c0298f3b00a23c740118077066a3c4c09881a91d0a0a6c1a289b4826306a47ec40d5809e3bbc18b813301aa0ba476f40d582660c5c028804f1e3a0954777814d01aa06740c88f071df61f5c09840d59d0a00cc0298f3b004601dc0cf80d505760d1621783ff1e690aee0998051009e3c7412a8eef029a0ceca8e4133804201d418c83451e2608c409982bb1e560c74157d7171dbd04ce03a831900420d147898231062e01440278f1d04aa3bbc0a680531e760cec742803306ce3b7c099831d0faa3cac157809101be186c84d842f1e92572479a436786325c5a1a2c31f06363b7c0d58f2a862f013c77780531e763d1c273855b1e850ba69d481328013114c12784330012094c1288f2701223c4c07c80411dde139c17484dd27b63cd2174c45301f2010477780ff24f100262198f0702a20354019833b04aa1e9c8c9800909ba3cd49ed8f13063e543c2c8945c80130cec06a8f0702a200cc3d388291c5e48943e495c30f5a3e6c7898009063209c4055828f18be08e479a85910aa90a7626e82938ad63d0a141c321007509767ee97b6847f012496842118c1a06ba0ecc1672c1e04248dc91a109ea22720bbc7dd2aa9041e0a593c68197112460d85c3084d02b6229910a81531f9c1b6852881230244108904281230ba47dd804f1bfe37ec0f780cb015a08fc0548ff9022206640ca819b1d7a3dc486480dd03e61f9471781071e46124c78880912b1a02ac14e845b123e0a4c900884702ee43a40fb81d90aba5cf492c83b915a5076687283f10d6905de2ad856b287a4b32083c0ad047e032c0548ff903323af406e81f30fc620f40f782e91f76027c18b938d09ca03440eb92df08ee151441990e5010a15fc4ae90dd086210341ee8282815302b411f80cb0152532c75e8107016a02cc0bb80c91e4505de06580ad047e02a4a658ebd03523dc408081ad21920ba47dd80d7012e07e40f9831d0fc6430c3ed817707120972083c0cb14de29c4539932114d9) (ReplayFast.packedGroup 6 0x15ac28889a10e2e5b5a00ec9d300e200ec0118009009e159c2be801d011e5b0200ec01f003a01340278187141e23ea01dc9d3195a328414840178aba00260048017137e274c4e5898d118e26a200bc18d001205344c9801700760f6447d403b8362008c16d4017802e1c941738344802f1c94011801724fa014c021803b120607f4483403b8046007c00e804d009e00ea021c14d003e0074026804f11fe00ee0c38aa880471c9c1ea8384802f26fc01d83c9004649f4021807500ee182c028804d2152005a021c3c90e360e1201dc3c9008601cc01d88f080e70f24021894b268601cc2a3893880e7010c4a5871b1292053449a927d128a139400c807310a224fa039c5d30baa1d44382894080870f240118949029a24d493e894500a60134027807500ee1cbc2ec860b0e4a08d449c88f108163ce40e28fd2804726fc011893280770b9c4a5402392d60f2c47d89cb12d609fc33386491a720f24b0589a113520a1c2c189930ebe41e2004c18d0262090c4e58009131a0084039807100a60134027807500ee264c33c8741004600ec02189111416063c5544043871223ea01dc07100ea490417c4023809a014c4c9836d00462614496867107a223d45638a1712e5008e0268053132601cc038807500ee0d9c01d80231222297c56392b5144100ee1e6893280130634098800900431c9c451400993961d7c1218131031a014c028804d004227ecb9d89f108b2194c4a8802314be1bc495b80091c8642c417088d68047013402989fb032e174c33c89950c31008612181310d0206340298023009a013c03b80091f96447488c843100423dfc1ef83bd07fe4452010c021063204c40c6911d00a64464218804d0012036c0278fcb04861a0401d858d0f910086098818d223a014c88c8431009a002406d80512162013c7e589cb04861a04021802100ea0ecca3297171efe00d40a4823f096e1eec42a825304a238bc048908f2b1a08c41588eca847f014c88c8431009a002406d8681076608fc42b84b8847f194c0278fcb029200d402890b100861f1c3d5823f0076502412a91250dfa2d1c2fb920d14910f7e06d84b710a621549298e2f2a76563480481911d950ece01180771e12423c1d9840122290ece02890b104a200dc0299119009a00240278fcb00860f7c1d997171efd0ef623681a91d950ece21880db0292291403687bb0df62114922840e87130f44499424382620634121804d0012014c1c482df12650e2688e847f22310d9e1e783cb12a10d1603980770a9e080429c857e843309ec80d4131826208640c682918522264a16dc04d001201cc0388053009e01d403b8f691db611fc7ea81bf20210a46026800911f602f44994131831a5b1c09889d284870134004805300a242dc23f90ba843304c477589cb0432152c1b38a5e84330634098804d00a6065c2e985f70c3205362a58eea8263063402683c900e2014c03a838902623bac33c973b0e8211640a68a5d145e4e4c47091f50a9a15144878a1b291a05c40b983fd12fd05361e48679029a0f249c9898d23be26a20a6ca2b13d2477c917877d0e1a424a098c389031a013400483c900ea01dc4c9921311ca238444b8131077a0ecc0a68a41068a18242068a4e829b1e84446818d079201d403b8219029a0d14304414d8cde1d84026800900a6014475085cd136228dc2c0864d1e66053489c90bb0902229416d8944829b0134004805300a2010c02780db08fe11ec7ea90b7114a053416d824284331bc444b8761031a0134004805300a2010c027807500ee16dc20488bd0c123c0c0a6840d11d60fc4209913901b611ec41587a90f6a1ef43fa821905221b3210cc18d009a0024029913901b6014485b86b50b060084147821d1282395405e93b504323b42148c05300a2008403a8b1f04662c0ca8682911ca9104e23f85b921750fc61f893ba881b175c45583f188fe45221dec3c92426238c445866f1386014c028870f077a1bc47d885d30b9a32321dec05300a2290437992d90ba61734527413193960634a3289b7071204c44e143b38712270a098c3c92426238c445818d0de20ecc098866f1f62174c1de4131831a0dac1e48715009a00241de85d31c6e4eec098873687bb543c3f68966877b01c403a82f90d690ece1e4921311c6222c0c683b30ba62824499804d001202f41e4921311c225641e4839111f60f4c4b543b3831a1bc438a804d00121ce471b93bb0e6e0dac098c47f0a36399c098438980a634dc1e4818d009a0e240cb85d30bee18941d989e513be2764334976a876719fc8ef9321245e281a1c4c38913f2003c1c480531a6e45cc4f683c90cde28bc8d68a0c8713014c69b83c9071223843d091f500e601c4011807500ee4c441ff875d144627d44918a02871348bc90989f6870b0c3c933436d946a25dc1e6893e8263014c028801d0046013c4d084b123ce1bac09843678a8a28d451092b513e106362af818c850f49f44db418d831a49f44db804d00a6128c0c6899300e601c403a879500ee1e4c932828706da0e1479b8367037215d4362436780a2014c1c290b504ae0d9c100890b0bb224321b3c053226a008c026807720ce40cc1ff8802850f014c028804f152506360c689a10ada150a0c6c9a9050e0d9c029804d009e06344e9845f009a013cbc592950766238448091f50402))) (q (q (ReplayFast.packedGroup 6 0x206440483192372350c01a8f192bc2363c70f84531a6102b60568143027601dc70f81530a0a386407e80db01c204520a9c0ad00d20d3c701835d06ae33ac2c3858107b2054c35740ad80d20d3c701835d06ae33ac2c38581015a057e357889d02a7203c8dc8dad1a860c7c10f919310260b32056c35d06ae33ac36a80ad01fa051e70c8449103d02b61ae8ceb015a387c07280db1b1e34940e7883a815b034c13584531a6202b46c7813701ba035c08accff29e2349207ec0551c4610cc0258069069e380c02f8ceb0b0e16040578e15104e3cb46d691b9006e350c3d3831f25a502be02a8e230866012c02f85850b06160401c950300da205c422882d08220fec28e84dd06e64d046a1406984d60d3c701835d06ae33ac031806904b6097c08a8dad1bc2082c41385c11c2a054c05781471c322334119815d01fa02142fc82fc82a7140c713414787d6208207ec5850b0201dc976801f1c3e3494078847f19fe11b425a405599d6058c02a80fd028e371c1a78e031f9201a4131825b04be1b5427a8e2b1b5a378422a91af0416209c29c859f206e48120a3c0fd19d609541288257028e380c6d68e2b0e5a13d427f83470f1a115419b414784aa095c70195711c5503f60a981471b1e161c2c180fd1b8e09043d887e3009201540af81b103e9057e6c78d43006a017cb14802d2af638542b58e1f01ca10dc3cf414782a6161c2c180fd1b8e09043fc804900aa350c01a858502be35cc080879d0126068c67f40fd81fa15bc6c740fd86b2384c1a78e0302c6072c0a38e15089a054c0b181d101fa14e20a3c16303960d3c70183591c2601546a1803502a6074489b81470e5e012c4ae8e1883a306c40db938d1ae5051e0e5805f028e489c21d8e2a839703940718e1f1bc20556133823e82a713ec713414b8ad6387a0a3c455221614e406980fd8e5e44da034cceb04aa098c12d8dc71c5636b41ab835d0505019e9fc8d7280ab0154034819f1b1d01560338e0302c633ac127825f04aa098c12d8de11b8e38ac6d6823f06ae0d748dc806b08aa0cc470f8e15003e3a2c27a80f11a4a02bc67f80551c3101a68dc80671c06017c675831906de076440a81b10fce07d2033c10902c6017c675822f06960d3c0d881432372371ca0884cb06ee0cd4024934d1c2a36946d695710f7200e412882011c3e3dd46c7405f8b0e160c033805f1b1e05440ab814b1a86380c6b0834f2372371c9f985870b0203f202fc05f1c46055403440fd86320cd407e405f80be35840a4806881fb087c6d6405f80c2019c2c3858300be06c40e581d1039e35cc7098d25012e03f46e382410f7e54fa07ec34f1c06054c034c19f1a85017e02f805900ce161c2c2858308d2349403480fd022204246b98d43012e054c3ce8e030ff20d3c1208dc680d301a4033814719d6161c2c28583290650f48d084e509ea386444e841110861fec120846e88d301a4033814719d616142c180eb204e520ca1e91a109ca13d470c889d0822210c3fd846908df371c1a78e032372054c6a144698b0e160c1204461805a5442179c2f3101a537222cc5d50905109e29681f687330f2c22f81730bc21b1c35d86c10d920e6210bcbfb012b118421384d117b6117404a82850786116410b963d02e2141a10bc3f510fa085c424963f023e196c674445988c202540c583c3050a2f6c22e84d108b2174c2138591061e4b5c0b881812c7a21f410b963f191e196c2678e0f19d1025604a8bb2842f0fd4380859110fa21ec3d1888d10be23649ae84e306421a1a04ac459084e1c04234859308f6233c04a944b18d1025623d88cf10ba211c22c84690b2a109c10b8593006e0c14230828f0e02164422e846f17f613449ca898f085e137c23880e10642110453187a71c5e4f8c05580952bd111ee5fd8a5117b511be1da868688d32f6cbbe8bfa88c32f6c5fd84271616341c619445997f61adc5ed4427884e2de2217c4d107ea263c0aa84de884f2e1c8b887a311b24c445ce43678f2a0e02173c36701120b9a20dd3211745104e1a48f2c881b2e445b744098a8a143a1f8cacd0f662ac21efc3070206583cab7886e84570ddc1158f2c87b31cb444e403d8cea131c01e43d587a64902181c4210a8a0f54181851087ab151418643bd85f602421d9c6f70e1e32e2186c42106190e2677e904101be3aa21c2c6370c5e03bc36f43818aea15b40fb42af8ac201ea004c009055d0db6004841a83ef00240fb407b801201ea189c00906250d9e004838082eb00240ba434580123a5a173c0091eed0b860048ee685b700242ef42918012400a143c0090d1d0a0600493b084870024474423f8012285211dc00914ad07f60049312838b00246da419780121e1a0c6c0091a99061e0049636829b00246a54131801223da047c009047502360048d3480ef002469640758012273a039c009245101c60048d2280a7002468b4051801232da027c0091931013600488a88087002462e40318012467a011c0090061007e004808c803b1994140401788ce1d32004c009009a013c00f80171342007401185690a923ea447d40238012014c027856b0a2100762bb85670a85005e00b801f003a00242b9804d009e079c50789cb12025e2c482401f802e05c400e80230712007a01dc5711be9008e0c788fb2c4a05c41e4801f803a0024029804f1352) (ReplayFast.packedGroup 6 0x56403f9191200202a40f987e910820d4c2ae81f722121a042cb92930ab102a60db80e880d73dec01a9053221a056405496cf24da43c412d806a815b1a040fb40a9a0a600d40ac926d21e2414c0ac81fb0152413203fd05301ce139427d8509221a44140ac804b0866038c7bd803500fe43c42a480ad0266432493790f11ef600d4025910d20a65b3c0fb855d0a8a1a040d7910925823cac23f93dd2a8a01ae0359088815b152403f80e309f6142488290f11ef600d488684330096414c09990c921e2414c0fb855d0a8a1a048848fc927d63f1c7959031211101fe056807f028602b427d910d20a605642a2834b069e4fac87f90ad1e560b7c2ab40e9869643fa056c54920a613ec284910d01c63b140ac850b0a0606bc1a580e921fe0d3c79580ad215903a604f840901a1039e07280dd01ae442476294b31e55038e2818e35015f0f648dc4037888e058c01c8037220642241f0907d03b614e202fc43d00be4fdc8844093abea39c401584132c5d01ce0d1807327aa03a404c80cd0126196c3c040938ad607da03fc199200101ce9ea8e35054e0ae43bd94de80d743c471a825504be098c85690c9104e4442034c34f2159017e2198439220a0f8488140558126388c03480551ac203bc6a180ff00d6385402f807f0fb255b407384331c31017e02f80730ae6363a034c4e500be01ac70a80551ac2139c71381831c31017e713805f0ab6388a02fc05f00d2363a02fce1f087a03940578d43006a039c02f87eb01c607ca073c06b1c2a01546b0884501cd02be02a8d6101e206cc05740f19c3e039421e806b1c2a01546b0805f03e61f8c41e80e781ce55b470c40e78b0a160c273841080d7039c711806b0276350c077c0551ac206546b9819f1b1e06a407e951881cf039c0a5407380aa01cc6b040e780d616142c0843707f211b467f80e7033235ca073c06b0b0a160421b83f908da33fc0d18d8f01ca0154a8c8d60812715b47184073836606e46b98d25257e389a035c06b086e387c21c856b1c4501ae0358d8f10621f3c416803900aa358407180f31a8601cc07380ee80e703cc6a18039105a01cc71180551ac2011c02f806d049e024c6f0825f04c209647018e2b1b5a1d3c19a91c4812701546b0804700be20b401c806d049e01cc71180f31a86059c0358d8f01c620c43e7883d0b0a160c11f8e1f012634940768da51c32103c713847703ba03be0838d72812701cc71180f31a86059c41a87b5106220f401c80ef1c32024c078892719fd03be2c2858301dd03ce01c882d00d6363c07188310f9e0154a6a8d6081df11fc20740e380aa3584023805f036606e40dd8d731a4a384c6e68de101c601b412f82531c060d246e3407380d6363c41687cd00aa35840398d4301fe1374afc40e781ba064467f4073906201ac6c78073015f06546b940738f9e01546b0805f03664f1a035c831007201cc0578e2309ba01ac6a140af8aca389a049c82d107201546b0804700be160c2238da5049e01b40738de1204a09b46e38d5f1b5901ce41687cd00aa358403994091a8501ce418803900d701546b080470b0e16140ce818919fe35cc04981050f3501a62ba8e3080cf09cc079405580be01a46e3806b02c20d2c70980671c2a0154127825704a638ac6f0807301ea03b40788d8f1a4a33fc056c1bd05be3c4202ac0ad1a8600d40338e1500d605840348dc700920154711805f0b0e16142c182410ffa1ec43fd8845015e09bc0778de101e6387c21e94330f5233fc06980e501b6110c6c78d251c32073c9f58477081d03ce22580f9008103be03580af04de161c2c180691b8e09043d887e3015a350c01a80671c2a0d2c709804900aa388c02f95e11c3e112c69880411b1e03cc0778cff1a4a06f4a2a40af8b0e160c0348dc704821fe48c980671c2a01ac0b080551c4616046d6821d051e02bc21e84411c3e38ac03b82771bc2428c14b8cfe815f161c2c180691b8e09043fc91930b0236b410e806b068e02b41a187fd11061fec6a1803500ce38540b0804900be1ea406982811c56179c2f2872f05e25aac6f040ad80d601a46e385870b06160408491b9285a0c646d6825127e9019e03580691b8e019c6a18109022a0944a168dac80cf0154711843900d60d2c70980691b8e017c2c3858309ba02b441c882d0ff61f34120824504a60b7c6f08d2501da577c033406b80d2371c02a8e230b0e160c701825504821fe4414806b1a8602bc70a813b887202b2057ce0300d2371c12a85870b0609043fc919300d6350c09d8dad1f92015471187fd110602bc20c8e2a8277161c2c0831f043d01ae02a8e231c06161c2c180691b8e095412087fd110602bc7158ceb022a38548dc844f1e5a01ac13885a50e4255e208ac5870b0601a46e382410f62012402a8e2300be00e421c879f033e06a46c780fd81ba33fa057c5830b021cd413184410bcd01a61a78e0300aa388c02f85830b0201a4715873504c6110440d40ad8b0a160426e83fa80d30d3c701835d06ae33ac2c3858100d2057c1ae835719d61b5407e8147015a3784034826b069e380c02a8e2300be012c21981151c3e039c0578e1507ca502c7968dad237200dc6a1831f12bd04562298d311b1e038c05796551c2903f60568de100d209ac1a78e0300aa388c02f85850b0613942828e19009610cc2088843107a)) (q (ReplayFast.packedGroup 6 0x57ebbf86b50ba617c40b381531c3a30e46439291190103c62b7807b0ad6156c29a85370a361e5c00780f118b6090c0aa93cf0306174c2f881670f22057c65441838d6a3f7412e820f01da5f3406482d525cd059e2e985f10f22054c0afd2ed0cd227cc7a997b882ab32f45e68c9325223302078c56f00f6003c60381550ade01ec2b585350a6e146c3cb93cf00f203c45f78c531902333433786ff07ea137c42e9153143a2cf2078c0f102a904061508c8681e315bc3cb800f020101e62fb80792efe09b4170919701e105562b7807b0ad6146c3cb800f15ba2afc5698ae30e2e45c4948887b15d221a462d946515d6471a0a9ccd319be4a44630414b80de15fa0a4c02500561cb431c4147882e39b414341078aa6041a089c71709a64c1446787710c1e184c975410788420c34ae840ff8ad615cc0fb40a98e3611e2037c55f0ab615742b081f7020e03fc65694630a9601bc6098bd90cee1e245d88c1d0b02193c5998be904fe0e6433980a915b901be33b878900de1964a3286ad0d66174c71d8113185e497c37a8147197a32045df8cd3171a0c142114147984a2fa426886f5124621f443d889726da232c5c483051779044e32c87270ece1bb4b2b965524ea509c45f9039051a587a07fc10701fe30ca083c0ff0ac2156c0fb855f022627f4083413b8ac2156c0fb855f0a8a26b418941078abe15842ad81f702260abc07f810719b1044e65694630625041e5f780ff0ac2156c0fb855d0abe041c2a4854f135a32fc62a8c830a3a5f049748ccf11aa519443487f119a9041e07f85610ab607dc2af831328c6305207fc5610aba156c2af80ff17de041c15786fb0226151408a813391c21e844d1411598224a2c5f0411383ee0c4c4d68113179a32ec638853125d1044e5e792e9119e454c94a922f18fe5f043144107982603fe07f8107022615241598aae822703fc08393910eee15842ad81f70aba157c2ac91b10a761e8c4738113055e13f498b8bd7180a2f9c68e96c9076248545d783cd1661044e3d188e710fa225c42793910eee1d846038be92d920f24599926909122ec4612924128ca4f4c58441078ac2156c0fb855f0a8a26b4082c313155d03fe2b0855f01fe151408040ff83621ddc2b0855b03ee15649c8800f01fe13f437d915b09a21e8c98b88d9256e2f5a080c1b10626301c5ec8bf9053e2cca07fcbd9185e2fe4599870f2e0103f63cb86770d5a196c3c480f9878e4f5c00640f3819e19e436f40f184624a7c01783ff0eb903be08182e681d31cb426140e7801e109a071c6ff085d032e3bb83f0818318fc1c240bf82062b2a057c765117102a63b19078812f0c747bf407fa92e3e32039c6cf1c0d01a638783cd0d124e8a033c4f30941017e12a82090636500a006c00d015201a2006c07f221a00347e180671ef6017c88280730fa6503a039c07f221a017c882843300ce3dec04b800d1f86052401a87e70152414cab281f3200216640dd90ff1b9a0244039909c81531584887405f80fe019c04b805f001a3f0c0338f7b01fe05249f74097a21e025c2b09052812f025c0068fc300ce3dec07f91a903de01fc886800d1f86139c882910f036216640d9849d259e400204bc07f221a00347e184e7220a019c02f407f8ab6443a039c25304be42b41a490f080d7081c1264067833e00347e19053032a4004033951880d3414c033c0e52212037406b8ec500e63caa006c00d221d017eab696ce806f02bcb07400d8ac201fc8298067220a00348c8834b200243fc01b80c11e56017c0a88f7b23720dec4ae405f8aae0b7c0344037a0a601fc0069191200202a41a590ff00ce4414073910d02b207cc3f19253006e3cac04b953f00d100de24e81e127d60a22006c067220a01fc82980e721e2055c01b910d00be02fc24e81e12a1214049f5960f22065b3c8848ec500d6016c00640bf80ce441401b910d00be414c878815700fe039c19d8f2b00d60574b0781e32a5206c487f900103e6155c3f382df102a42b4aee80cb222100de82990f102ae019c882807f01ce058caa08037200202fc0f987e30fce494c060833b1e56025c9e18477057a5544016865121fe54fc2b190ad2212170c41591108183111c0f09511005a547a05fd5412002111c03f9053036206d4a8f84611e55019e8298e350096019c0b19541200202fc7bd8035018243c407181b1036a06dca8f95171e5643fc015802502260d6c357896d012204cc32384351b66242488840e3818243c40339541200202fc7bd905302a200d40b1804b01ce07e40f98db30fc61f9c929921d0ac64444884845504e210c4a9e801f27c23cac07690c88183019caa09001017e3dec8298151006a01fc07380a903e61fa4ab89111190a01a205fd5412002058c03f8e350212583c0f18dfd036243fc79580bf069e46e426590ad06320cd488182df2ae24224888859507b902fe04b905321e2055c06080bf0b6a11fc16f90c922120554856406780fe414c073910d02b2019c0ae960f03c654a40d881e121fe40040f98f2b0fc61f9c2ab9253102a0b6416f9363219242b4884834f00ee43c4aee911080cf44342199053009601fc0738f7b00d64644800810101520d2c8d496cf20a6039c886815900fe464480080a903e61f8c929843321fe038c0f08f2b26c61e2c88480672191038e82980e7221a) (q (ReplayFast.packedGroup 6 0x3012070c0e126422f32070c6fb26524acc5ed40db81a602645f780db012215b45fe90e701bb147460840db8f2e01e40aa86010bfe0a1c1898c1281a7034c04840d99d7611b486a40d38132034c26084770d0215d42b6904121c20f5c873843d02b2226a069c099001e13940c180910ae215b43968df721c2439c21e80d301b22fac5ed8c330c0a194c990947f099a13541ec851324f246e47b740d981b213f426893210f49036627e8c2f22562fa2069cc1518260454195813281330e04048408b8ed20c3c1d6862f0c6e190436f84a680cb1584032406b86ce1e62011c3ed004501962ad81f680c70c0c611401ba6a6006a030c36717b5017e7b090468083117c205916f291900c67fd8f25036a412a008c0e100ca0f5c06d80991fc2019406d80e129e240ac070806501b602641eb801120ea034c06680310c4e19e433e81f71b06414402080dd04e65d8c02785b1035203bc1908f628083019406d80e10132034c06680310cfa19e481583d720960104147819903523fa47b1868b19e6099c035404180ca0bec1eb4031836200c402080e10352022c7b1904b00ca036c070809901a6033481583d70022367c0cc8fe92e620a3c15c82a70d1633cc3ab820702e9010603280db01c2026406980cd20560f5c6cf8dab20a206a4b988f63114e3f7c2318fa7031a0d3c81382da806306c481580e100ca0f5c069805f04e601040188fa71ec606b47ef905080bf019481580db01c2026406980cd2096018403283d701c2004483a8063033206a47f497312b1e3d8ca92828f20c21f242ca805e80cb03fc070806520820364782809901a6130406640e19d520384835816101fd05d6b4f824c82c30e2475480e120d6019635590768023004410d90410712036410e4061a056412c18d8f0b034e4142008c06500223c1406c81752081017e3f9822080230a3c03280611b3e086c1c494df0932123c15582ad20560044828904104d609dc81a805f209500466cf821b07120194a6f8499091e0ab482882ab2056026411e906729e206c4147845301a64aec10f81611f4e00442d981fd20e2416c7b1401184360e2403294df0932367c24782ab055a0a3c22992bb08ee40ac04c823d20ce414410f801120820184404904a843705d4032d06b01c23aa41eb827504464732008c06500c62044409883d2326086c9db8207002240d420785b71301088e1eb86a720ed087e190831b1ec605948254161a0a2018406981df2bbe05840ae90591fd224841dd8f62843b4f5478240dd843a037483580e11d51037607280dd1da508761eb8273239a036ca6f86790439036e1b8906b01b63c1210ec3d701a6087c07283711cc2087210fc3d701a6367c83580db1e0a0876a6f80992c8e0ad415888a708c606a4148421389ea0f62104c74b2a99078e7928edd063e3c3a0e8c20b04ca39c4b7d8232825f2cd49048b2d2e9e4e4c3be9213165e2cc438b8b2323a62c9a08bc6910d36190a074c65722c101d604480750295024e00f81fd242d01d603a8451061202244ff83ad23461ad47a981030ed2065419f957109e213ccbdb81cb022e4bc203ac1e303a201d4184808901260eb431b858f132a04bc19e95710295024e0ca81e280eb1c7c03a810306121da49b484f31a6e024c1bd80e883a3078c18481d9020607440ca83ad2e4205349a641e386120d0c0f185db035d078e184834303b2022408181e3261a468c17c8637025e02144ca94651ce20534b11814a83c70c2419f834b1b9a0dac18c806f1bea0b1a0e8c14b011356842b981e302d215c404483090ed224bc1ef88c903a1078e04481e3098215620f1c72700de17f2044c30903c60eb4044876907b2083c04682230411083e3b483d906120eb48d18413042608260c0805283c7040c0a64089810202240e581e283ff0a2c01141f98706078e094892a83c309dc90b41dd8396479a0edc26904ca0cf20ecc2731e1907461d680c11f51072e1bb8379003d06e60e286b483130b84b0a418386ce02420b4caa5155e2a7455092e3153a45c455041678b0619a438a838f1141057e1b38ca082ab1e5c016875881fb196c3c740f7805a1e5c67086b481df10348e8402d805a057c0b48205038a1e5c38d81ff01de15a407e402d82be05a410281c50f2e0df4046802d0cea03da016c79702be05a410281c506fa02347ae80510306003c0c4802f2c5a0df43cb8f5d001e057c0b48205038a060c028808d0312080401694830f2e057c0b48205038a1c843a886d70402063c0d2815502cd062621596e282cf0f6c0b3418382be05a410281c50f2e130433c80f682cf1c843a886d706d1057e3cb814b0992131c0284155875a0a14927947282a7196c165412d850e180441f4101a0aa31947e240f78d6a1ab432d924e81e30b84b8e40798ade01ec2ad81ff0ad6146c3cb800f00f2336c65a8c6919921344953929110f633944348c5b28ca323c3f88ce680f3003c3cb851b0a6e14d42ad856b0ade01ec07880f700f2055207bc1ff0a364f3c38b810117de2f2c953887b0f4621a447384eb09d204b42038d3719521a0c15083c918da03dc0e2825c82034f3c28d815f02a62f6428d93cf0e2e04040b3825d080e471c43391f522e2304a0a9c2e10d29040638b851b2d6a040438e867510ca3072080c42902a6040494883f513d63202080c1011999) (ReplayFast.packedGroup 6 0x3040c98c1b092a127c1c3801307564d5ca4d834f12ae07240bb81ab1ea9072647e908d137a149ca4e41938ed203b415296ca818304441c380130096403c88b80c1032605dc833419381d6073c468968482ef015c02c81b702ed03060258111201e0e1c009805700b20c3c1d780c10362073c833817782ee46920b0c111032612540b0804b009242d41ac8012832704440c982ff0ed2004c024804b11f200dca7881af04220d3415b83590a0a42d20c9c111002603ac0e7808a8223004c05c817103aa04441e48047134e23e40e487df23ea4d7c4cc4111848a004c6788193093e066c04fc09f02220754a4b836d271a0204aef4193802604446788049009642d41a7824f0086525c10590910326012c87b8f811356398a127c04b0026075402490b52b8a436c12284a10cfa53c473882c51d9e424414b891a848b004c0ea81d68217011c024804b048a250c49b866902150916023804900960f343388bab021625c2121c96912620f344e842418006016c7be90f31eb650e211fcb1f0ed5045633c80c7022908ee5f49773182508d65e68bed16ca2bfc6838bfe845f0534a334229838a15bc0aa42278e9e00b2111c5ef0151047e3248e4b023d0886257845b11ae233c424884f113e454cad4847305260b3c90c9213245e0b644aa87c114e9008e1138022843f2c145b583b91849087677a8ee51de5086eab6872d0a22113428c42198efe5dac8ef8bca841f0f040064053850a1da41ec820f044a014a104c4bf2ed1081e17b925482d705ac5b341ff9fc206820fec29719e507de01380a3055208c20fac71908b107ce296801b03ed07a61c888e1076a4f2c918916c82471a04091402186ce00841b380651229069e9d681f6830f09ec4e0880483070d9c9a3412380d6048a03ac3c100e905d61b3823482c30c3c1d44159a5120ef2099c45502da007a090c74503d205a207ec1211ffd034e7548e9503663a7a01bc74503862e2c0698159035e08a48dc93370362583c01b84d70a0a1bac8dc85710702057408491a107e203f40ba86270c5a1a8c34d86590942100c0678161066a04cc8d38b0282eb06c408483812372583c01b84d701fa0fc428286eb0f2e15b40ae91a101e6021404180ed28c205841a78335026616bc58183410c12469a0b0c0ed01060d84796820b049a1c1c11940fd845603f411d4159838606c4a7840d3a84205640e181b10e4e24548a79621255619dc06993d7090a01aa0acd0fd1ffe06dc82840d3a7d646f4461401b80360d9ca4f401b86ce5d14a3181a5001a068c00d88c30306034c7c1928926423e7a00dc2fb01ea006a0a8c2d1186504ce09981511d6e0a54756415185360a6483f4133a10a431414b8ec082470bec0914009801213640c3412d8cae086208dc363059104562a9836c820b472c60440ff8b7a07fc1d740f18cea007c2fa80f081f70c1408d40ef8b0619a472d40e58ec2454c99587ae81c35ec45d340dda12a0c7c7c240db867212a43044015802a05a206cc217183d034e17d841f0121026613e830528ae0e5c1e49688807300e42af8090807300e42b88090807303bc06d80d3040206c404c8681007206540cc81d51d02438406c956d05d2410443890e681b3410486980d910b61fac0f9815902a23db206cc0d9097500e606980db040202640a5879703621a0407080dd2ada439c0ac80391fea13b46ca843d0fd203fc4208e9b097500e606980db0402050c09e80dd272e038404c956d21ce056409b80e51bde434401c843901f622740958f6b09ba168caa18f1f24ee077c3f28d1b219503ee6f7814303620d6c1ae83530e5607ac84f90bf20c6012412a81f524da1f9c74088150352537c9ea95230cf20aac84040e581a6036c1008143027a03749cb80e101321a04ab690e702b204dc0a587970362039421e81f30fca1fa47178841097211dc07f80fb03be045409681050e56544a082c477028604f49cb889d115a04ccacd941b07ce170c08b836107420412099c143027a4e5c44e88ad1ffa29a4b0e8105078e196cb7a919d1ce104b61a78353113a535c1048895085104566f3832519f904160d88361060e22b41e3828f29963aea07dc0e50d0206c40f987e9108212e423b8137028603ec0f5834b06b20414a0d8e6d14c1041607288611f3a489c082904881ff039434081b103e61fa442084b908ee55b409b8143035a06a4a6f81eb06960d6c1aa83591f9203fc7ce90d5020b03940f987e90072489c4ce80491e2903fe224959b28360fa4b618e6d0e16007c3578fcf27b2379206ed0e701a6080406d80e107ae050c04c814b0f2e06c4340818302b207cc3f4884121c2436c21e84b9097611f407f8bef01ba2ff207fc79701fe30cc61892b5181103fe22d92eb23fa301a070c0d30402410206dc0d3040206c404c80ef01b6079c8208fb901fe038474081a901ca2a6c8688c771ed503feab680e11d02537c33c93591d8d0386a8c8ff681b706c40ca819b033205f41608e81218e036c18c93d7051e0b0c802841901c207cc3f187e50f9e38bc07f8fb71d2253dc7da40ffa9aa3dba070d03f1f323d6463b903a81b73ee4b3f8f6e81a702640c180d301b603843cb807902aa00b42ff85f10ba604b4189814b0982162c08240e181c203be2b6809081c303848738bf9185e147460340e194761bec0708c3107e6))))) (q (q (q (ReplayFast.packedGroup 6 0x9ceae3807c84df36c403e426ba85201f2134d46500f9099e9e4807c84cb245c03e42618f0201f2087c10f00f9097e90d807c84bb17ec03e425b8bf201f2035c68100d509662fa807c84af17cc03e42558be201f2129c79700f90946354807c849f1a9c03e424d8d4601f2125c6a100f9092634f807c848b1a6c03e42438d2e01f2120c69300f908f633c807c842319d403e420b8cb601f20fec65900f907ee300807c83f317fc03e41f785ee01f20f8c6ab00f907be260807c83cb132403e41df85ea01f20eec4c700f90756358807c839f1ab403e41c98d6a01f20c9c4a5258e10020c3c16101822cca0bbc4c102fa163cb0b4175966a2ca459191fd164105861d18175166a2ccc02b8b2926062c9207fc17301fd057618381dc82af0d9c60f41458cf20a8a099c3671811014e1df8052808319ac02041258f2e052a088c3c103f1042e13b813282130d9cba2400180023be207fd18b072a18548b240e988ba19c43bf88e123ea14ec36386c301d103ae5268c3281cf148c60940bf8c7a02fa06ac15705e503260d881e4818f1d94199407d80fa2fd2060c20100f502ae10080e6812b0f3c0f4407d8182303c6158367012a01f40d8815f01562cbc5f289bb03de0c4a061c1730c460ed418286150c260e5c91f9626812b0254060cc2d00fa30ac60788d311c24dd459740ab83062eb204ac3670aa2006c2a3802100fa02541b38b2f03062eb413f855117ca26e401083c909ca01f46158c0f02e60b944dd964b076a191a04ac1b1012a4b3c8c28df4812b4614086407d98561bec0b48077185a01f4607827918560e8c1818bc7184248343298bd480fb30b46158be5181e47f45ea407782d201761b38cac80b715342ce4059a0a23ca40de90fc80af1c3c38b8c0480974cec68e8c94808f011c6974049992a32fc04a8cc2808f57bc18e837e808701dc8df4029a7a230ba003cc1317d22ec41cc8b32800b040c39084f926d2084c2c44003ab7607aa000c013000a010c023807d275a4c3c1ac8357075e000c000803711f1000e3198e3f1716031c47940018086004c023800506b2034401380cf01060934a108357261e01f41d788910096000428283f1222d00060218013008e00141ac80d1004e033c041824d28424abc03e8357261e0ebc1ae88910006000428d91bd27d6492c2878c1b0b8a07dc014400381d6010a000c04700860014009805906ae0d3c1ae80492372000427f88908003011c009804b1cae3e0487b800101aa1aba000c04b000a011c9f58ecf0026058c02180070006000402b805d00b650e418f909104ca526c8d78dbb051e16442d59135015644a423695ce8093004c0218357008e012c89d80c12c1e183402440c18086004c1a790f9000a011c9f58ed706b20164001800100ae016c05c8f8528720c7c84a949b051e02ac717807d275a5f243f290170b8e476202cc103008e010c002801300960d641ab834f06ba0164024889080b3040c72b913b0db6084cb14404989fe39ac28640478026077c0d88043000a015c02d8047009601641a781430092445c87995130b8644dca109121126226444cf89d10e6a19cc17640498026016400281df03aa0124025900f126205dc1e6802113a101660098005039e012c833804983be011c02580b9126226440a19513133e50844e8871709de269a021c0050026010c0e793ac8087012481a80430092004c002807d1fde0164448407d83aa4b3a02cc0130286012481a800529be3ad405c8059036e05a202cc0491baa016449889c9132201f44d3867308be061a021c01300ae01640d881f10fca38bc0a18049000a537c75a804b216a000497c90b32ad642e47ca823c800b012c0248043216a127c0888fef000a004c06090af019240d40e780c3018e0f2c0b9893c8193012402180c1215e012c85a849f02223fbc00281b702ee031c69c8242818f23bc1e6914f1225030e58e81cf11e60f448a7898281830124021801303be04440618fee8087004c1ac80130182031406380431a720322021ce71026e04f402140c981d6032479681ab250103ae1a780128193004c1a780c1018e031400280c901d643cc84681ab21fa0c6c0b540eb802605740848143008603ac08580ff079a25c4269897481ff24f4269893681d7497c024804b14c628cc4b28a1f1306253c52a86fd060a134c33687191125032600282430481010e124824b099e007c02184530249030e00280c28183001406080c392d2269c0b981688183004c1ae92ab000a04441f8900680530fc402b8059219a43cc88f8ec9211a448447e82970e6a0dd2002c161002600a41ac81a5002600a40ef94f102c20e743b481110092012c85a8fef1d6a127c24a849b0eae0304041808101da030c850834b00923fbc02590b50736004c00290a7019200ac0848f6701d607f483d40eb8ed20aa44d5823081931da48d0814506da141428683150f06169c28382388183012485c90350026077ca788eb5009642d4000805700b20324012943d018242840fd807d0fca0a5c717907b2ad642cc2d495f2818354d4351857e80530e1c0888013009200a406090af1fde05dc81a402981d6073c0648029004a0c3c07f40c1822216f40b080c10326306c0e484950ffe41ac820849b093e26f450c86b10cb2246c9ea898b2be64194754846d1d49072608881610b7a) (ReplayFast.packedGroup 6 0x512446b889f01ce3054b9c85d309ca233c8a9806100fe1924ba7922f181a4df45f08a1d0441039e0738c151fe601fc3249449119e454c09183030bb9048e0738c1500fe1924a2488cf22a648bc60640e780c24c8403f40ab84020f24b36407f982601fc61980ab05d5032ebb98be8815702ac1658158815f45c403040ab819605a405580ae8197304c5fc807f186601848b887a311ce032c1818c25087e48241678bb08197122c03040af815e01fe3bb818300fd02be5fc8c33182630bc387866323e6018204fc0e717dd01fe619805d00c2192c0b4815f000d01865ec806102d201fc02e8bda80c301845af809f173e2f2c0618bce80c3018403f8bdb015e027c5cf815f00390186057807f17b601842d69368815f01fc1128bda813f01fc0c18bda80ff2f3c590867117b201fc0b489dd043101fe04f8bd917960e8c03f8bcc813f2c84338809f01962f6410c8bce813f2f64100807b013e2f340a18549043606c45cf8bd916422f5c33883cd1a92223cbdd8af9002a4c8c5e8409f97962f6403fd78b179d01c690a93d680d74f5c90a93d727b202bc0c0817f259e571496f81d7010601fc091806b013e0f240c884cf0506091411c831100e1027e03f809e832305a40a7c14f23fe065c10f85830cda06440e38c2f1866304c584870f08ba195c49441c783220c9c7af82d3256e235c906812d161506465af82bf17b1048e03f80af25be020c04281d72b8a4b3c9eb814f038e052c28d809f0792073410f819102460aec0ac85d9064e0cb20e6c3032699064611e82bc813f519c9eb407f815e4b7ca6c93d70106075c96783a50c6e01bc04f807e815f53c40b493d7029e071c05c93d911b606bc317863700de1e1436f91b9006e034c0c88039010253641e4826b053204ac18b8b0b0292035480680ae838f073410097850142236a0d3c23723c207f40ea4197962a2ccc1dc8aee829f060c9eb4119ac1e0872005c00b02a9043610182050056097c02781c50af2077c0e440c797662cd4afd8b72817b30cc6048bdb088a30c2057c057038e56643be40ad84964d8203bc2452d4e1b7a032c3f508e1006e170801b003a01dc02e816900ca2fa433d872317f2590c43d96e7180d019600d836700ba05a403b801d05c202b40328c93083a32a2032c01b003a01740b482e100ca147466285d90b15019600c836700ca452a056c16902e600640c18c6d191631e426885830bb21c6428e80af20322df408c86ec80ef304c00ec01b05c2007403b805d02d200641b381a717fa2fbc28e8f43017a2ca203bcbe1003b007402e816917ba05cc3249449119e21dc9af401d80ee19241cc89a51649006e1708767003a01dc0d8817306ce0084084801b0a8e02b41e4867b021a146c0cb814f018e19241c982e3134a2d8a171d2f316f5031e0b982e305ca31b464580c716f90b960d8934885c72d0c5ab8b1b018f1344063401d80ee304c5f082e103621d9c1b380210212006c2a3867b015a04340cb82e316322d3c49e893b076a0072171c64910c504360d88df5259e0432170cc11185e5e645fb4259864e1dba12bc25904ae007a112c06f04490b7e1da816a844b0d9c11242d997da2f345ff859b180d0b5637886f885a3082c079425f840607140aa41bf9dba06fc7a842258e4e097a0cbc1630206084c1ad886e832301ac08640f581ea4d340a5411ba39247f4bb9877708ee2f3400784fd22562f5a064c31d21e502960c8865c8147094c01540538146123cadd402b844a58140cc8769044a58140c0805300560f0c4979607271a08ac0c5828505a2032410582070112065c15a8075003e093c08d80a507c615b422b40c982d201ac03280ad269a0322168c225031e5812112c285078656dc1128c2f061e4b5c0b88bd717ee4c046084225844a2f6411282d10e1e0f0c142830f28ce4b5c1e4817118261174171422585a2053c16a92b7119e454c11242d597960b443879303179d0b46619832717b6305495b88cf10ee0c3cbaa92d6859f0f0c1e49600844b0c3c9c483c90eee04bc142961d26ea05a20c4c63505520624b2741918d963d5a0bbc16927d6064447640f19e4a0c7476e403d841600f4078402b878a0c1c017802b06160894b04834306a2136c197407d82ee01f2114c22900f9045608a807c844f089c03e4017802e01f20d3c681034d0826104807c80eb01d403e4207840e01f20f9c68103e50566340815881e303c403e411b823601f2032c68100c903de07b807c8113022403e4117822e01f2016c02d00f907460e8807c824b049403e41b9837201f20aac15500f9054e0a9807c828f051c03e407980f201f20c4c18900f903ce079807c859b163c03e403d807a01f2165c68107010aee34082ba801f003c03e42c9ae0e01f2163c62100f90b16bdb807c828b051403e42c3935a01f2160c6811311002e005807c857b47dc03e42b99e9e01f215bc9ff00f90ad6b77807c8567565403e42b1868a01f2157c69900f90ab6802807c85573ff403e42a99ea601f2153c2e100f90a9679e807c8547114403e42a1ac2a01f214fc4c500f90a6e71c807c852f316c03e42959d7e01f2149ce6d00f90a46b6a807c851b51cc03e41c5838a01f2145d6f700f90a2646e807c85075b0c03e4197832e01f2140c70900f904c6098807c84f35bec03e4277a0be01f2046c08d00f9)) (q (ReplayFast.packedGroup 6 0x2460940ad8792040c14283c1045d002600c80af02d2038c12980092d4a0a1407280ad0ada22dc266812717d102b600c81ef0402152409f856d116e05bca358143082a04540f64009803202bc0b4820101c6094c1e480e50a9215b42b88061116e05bc0a483070e5a050c22e84cd0dc6135c288812717d20c0c20a81151d4e02b40b8819b02f606540048343042a15040fa887d0f46223447392091fa1045600c8143018a045400f81cb048d049e0fa86852da61c3c65840e581c607d403080e516863d9464940e58032038c0fa825300ae57aa057c0e301ca049c47091f5015d049e50981f481cb2fe4071c01904a6038c0b480e5024e018499081310082529c5fb8f8f15f904c64eb841a824f038c0b480e5024e081c0b981c726020182093c01904a6087c07281030082073c32a818704f6071ca2488d711aa217c03240e58032094c608801904ee038c0b48a1d0e1e0c1c07281311652302cb8f93a281cb038c0b48b0104ee287438786f116524e8c47087a1267d038e00c80e304a60cacad082771822018495b88cf22a62ca407084b281c7006412980e304be040cad08061256e0064030865311aa217c46b8253043e081c0c3827f00c9038e00c80e52b42041c030845d02360804071825304720c1c09882d507e64adc46b88d5024e2e8c7c48bf0824f217c424845d0ca613449808171024e2ea45f18bff02ce0c0c60b41078032094c11240e5ab42088c378810705260edc6a492c901ca233a149d3291749041e11186f10caa041c5d1876b2256235c5d0830317562c740968060820f088c38786f10caa0edc6a4827d2592235c46791532de6050c5918107165a0a060778060844700641298baf1a922cc2071c22301c6061a111c01905260f141298223044b2c1c387930315f9088e07183c1163a0ec4149916b02d2080411186f12592233c8a980e301ca04bc1e4829881cb454c387812f164e14fc269838d01c9088e00c80e304a62cc2071c01907820f1412980e3043e2ebc6a48b0682af08dc181819081c70ec414986f1078a0aec0e792c911aa217c46b827b0caa040c032c019038e0894111884900c2406c22e82370e560a040ab80e313ce32ac1fa80650bc61f1423a42bb87820f141d882bb00d22bda15dc3b10caa565a14cc19b2cd90a4e1e28b01078209e613b8ba71a922ca2134cc110307134c0c1424b8cde19a463e421980c208648ef8671025d08fe00c829304f251a41344179a79e1344649413d9b0a133c0bc813d00b506165c0823e8213092c5d281f9202a181c59340e181c209da001c18507a6000a05ec1090179031e08480c682eb04240ba404b8212012a142c10924d50126084804884ef042460a415182120542082c109020909be08483f081b3042406c412f821204ba10bc109042d09ae084916281d70424075425f8212181212ac10909f909460848520849704243e5424582122b3211cc10923fd08de0848c26844b04244e8422382122732110c10907b5087e0848c30843b04242ac420782122eca0fcc109181107d60848c3283e704245b941cf82122c2a0e6c1091789071e0848bfa838304245dc41bb821231ba0dbc109168906ce18c80f8832304245f5418b834a066c507418782122cd20c1d38f23824a9a0c0c653065101fe609807f147e00ac5d3417f82d20294a9981c282db01e40a24101820212340bf81c107ed04067c9816d020206dc1f74101820211b4749416d837606cc74e41458ada0514189816d17f1051604385790af615941438019028905fe82a8ea308da415a0b6c05d003208946198061185e301c609801908ba45c4975887b0cd20b24612415f8ada048a092c62b0c66073a091c16d00ba14e422680192ae21ee40e48f1702060a2c030855b00a206a40d695db209d047e030844d00de06640284119873e304a086c20b01f1042600c822481cf06c41e393d7023206ba054c1a52e25028e0b4805d0032055409285d304aa07bc03d858a80ff3d7c609405d803201e2028d1331db211b48a3402d8032094c00c817d00820f4cb0e830f0b7a18bc137807902aa00b44c093de8017002c0924041803200fe18780a3078600ac1428207021a0074028803f0eb2049412882c6807f00ac14283c3040e0074028800f061e1c841ea818b009e58a413b8364804301bc880401d83f214d40aa401b830e2c7200cc0e702be039c084805d02d2018403f8021003a006c38d801917de2f745f68bf32ea619ec84b401981ce01fc084801900ba05a4010801d0e36006c1b380610df600fc5f08ff3181a116c1118c0b07ea212c08f85d3283a28fa01fca5300fd0086073818300c22c745d18ba7231e2e8200dc0e7021201740b4806100fe006c5fe966f17d9006e091801b0cc2160c0738109003201740b4802107920d9c030807f0c921c640548173007e01045ee40a981ce01845f0845b101607d42e980a9181500fe37d845d02e600fcb2e41238cc2160c0738183021201740b480210792018403f8649095e0b047f98bdd17be05cc22e86fb2cba1c6401fc03f0716598a00dc0e70306018403f82e100360b045c9410981ce0d9c0c1806100fe07cc2a8810905c2006c33d82c1210d039e073812317f505665b18ba308d62c92091c07f01ce01844638bee81cf01fc030932100fe1924a2488cf22a630542ee807f0c92) (q (ReplayFast.packedGroup 6 0x27c0258100807b00640198319002603dca6c81b1019d00ce0d880768027006402381b100060c6401e805300de004c0cd81950332075c0e482ab055a02bc02e92cf047a07540fe8033061e0e9c04f804b8792012a019c0190006075c15683192262069c81740138032000c023803d00a600e403081b1063201bc090842d062e0f2403393d501a600cc06f806b076206ac03b81c9015e1bf495b88cf22a6004c11e81d503fa01ee04f804b84320362009c019000600f40d88077039202bc37e82530ada01bc18c80cf01a2020c01382310096139406e801302b5012e0308301009609da03bc01903de4aba035c1b101fa017600c807700d500f600c81b100060c6403795c5006e15cc2b78575034a068c0cf803d02aa0b340a9806b205d00de00c80ed036200dc0908d5700ce46f415780f3078e0394126816d029500de00c80ed036203f401b8d5700ce46f4157808b27ad011e02e804680ef003c051405d8aea0172033c0410441017602e81b1007a01bc0c5818f033e3efc8178f55063a06fa01ec019040a080c0338041007a08841af40678406081413695d7003d0176001804700a700642b985750391011e037818b141e0654023404f80f20552015d6c902dd008e269853a8007008c00181f5032209dc0308653134a071a001c023000600fc387802b18262fa4b7988e123ea18ea015c023000600fc387872f0632013c5f0807f00562e9c3038b28805719bc18c872f00fe1c3c37b802b16021954a42404f8046000c01f870f02364c0c5ee404986322e8416f8607164500fe01f8049185e2f9c08d8c10809300640078c0717be01848fe8bfc807f00640fc800f043d00b600c8085010207940a580790a71000e00c802309ca000c10e816900c200fc2e98319005a080c10281c504ae506c2c58251227e1bf432992b3020a01fc1259484805b008c2728003007e0c4c09381f480070064030803f09ca008c2e9820100060104016814b009209d40fb804f04aa010c05e8671142e049c8cc8ba680930c6401f8201005a052c6708003051e0124048402d803200b401f802323de0244001820b051e0c64029805d19c255340b2855d0336066412a91e525dd01768f78091051e0804024405380320804113804980de006483b80d521f5010e0ba8b32805b0064001820b007e008c01680190aba080401f831903d6079c1a591b9026e02341388a8c805b00642ae824103ca033405080531cee190a001c201007e1394011831901f205f4016855d000500b607c802d008609d407a82f88087006407c82b72c3900fe00c82530ba6018405786fd25660122011c0610046174c01f86fd008601741f9821f088a071a02ec023007e010c2e9804997de1114608403f803207bc057803f003a07ec143805d029500fe01181f51826134c38b8c2f0dee00fc07d8bb0807f00640118c13009223044438c2f0dee07d438b80af03de174c01f8b0926f6307412d825d050e4bfc0a5404989a621dc9534043803207ec0244023803207bc11e8023049e09d4033800f0a8a01849ac80770296115429780431d1611940c484a312ba39fc85e8df5026a0c8a03bc0190492151413a8201050e1b643c7820880cf301c0118275009201dc0fc404980320074143807a8047006401181ef012a019c024828301520e8c0308019015e0c641298327256e233c8a988d7026205a4061978d1661030e18c870f26f2065c592923b165102a600c80af04a604cc03bc05717da4c0c5fe4049815e01241d180a880930064129870b0632517c057830f0ed208f402480a90a8a0c0c37384d905b6258403b828881530c6411a40498032094c38580af0ed2045c0a68061022a0122033c019061e07bc11e85d304c20adc154806103fa019c06d800f0a8a0c0c38580c30941019e00c961d061e07bc03380a90295019e00c81fd061e07bc11e8067040608142b28147038a128438580c30289019e3b4801903de08f409d831300f61c2c033409580460c6404a80f881b7324c66086b71979030e00c84490e5a003c0fe862b0a1a036a04ac10702d2025418180c2812b02bc09980951749041e01185d300320c6412980af064e01840bd8653256e0c0c46b813102b2041c13c8b00820f006418180af0632094c19392b711ae04c4467917f10ee050c10093d72c7a041c0b8809923e22ebc5d583c90cd20eca098c1cf04ee08dc0968186804700640f7823d0ba600fc150817b0a8a0c0c06193590045030e00c80af04a605a40988277038e030c103413180c204c46068ba7084a19a40e940ab84d604c403f402380320c0c01f80af0632094c1938061256e233c43b8653004609ac03f83b502b258f45d5817101564832011c019060600fc057831904a60c9c03092b711aa222c11c8023043e071c13b8207046e1344b7e4023803201843298319064e00fc0118b3108d62eba011c3ed1b0a06340a185450ba61c3c177905d06d6146c8f3814928d63d2c011896082f70064057831904a601840f78c050266015c5f68bfd202a2e9429e82d92e0a160c1418b2c81bb037487c417383ea06dc35e81ba82df31fc2598b3e827f0b7c5d341278476301a08ac169030a233c8a99375162a2cac5928d0715dd0396b659647061e479a071c23f184901c61d88070815f00645fc81f504a630bc3878c1300c25c04599400981c6) (ReplayFast.packedGroup 6 0x5a418c83b1242a00ac017c019180e2fa40078c2f22562fe200dc019002200040b4800306321c5c00d83b1242a4f5c10582650056134c01782852da62fa2017c00102d20c641d892151c2200ae09f8c128037006400880030632005c00d80e1005e03e4105826500562d445df8033ae0a335a015c259119e454c015402f8032000c027401b80320044001801b0416099408980ca8037005c00881b2802f0064008800102d2000c009d61d07a605f403e828d2a1601bcbd34011803200040b4831904a602bc008807104b2233c8a98033002e19c48f480190066005c338800102d2094c0578319002201c412c88cf22a6004c1d180570ef1004e019802f002e0f340008169079203840098ba4802f00640008169005e00cc12980af063200440388259119e45fc100816100362ca457780990226005a019c019005e094c0008169015e0c64008807104b2233c8bf88d50dfa08e410f8277006a058400d83c7006500d600c8011039e09ec0008169015e195413b8253043e00bc1e4831900e20964467917f10ee235442f88d7000600d41d180372c3900d600c827704a6087c18c8071015e1bf411c83c7040e00ce0198055060a57b2017c0af0632004401a81cf0caa031c00c831904a600040b4801100e202bc12c802f003600d410f81cf04f6195413b88cf10ee235442f88d700060e8cb0e83d3006f05f432081f92ea606440f7854d00b60a7c15596ab2d9601cc0324035803200040b480af04a60c64008807104b2233c8a9802f26e2006a017c01904a600040b480af063200440388259119e454c447812e8023006412983190082004413b8b29174e304403f970480230064020800102d202bc37e82530472000c18c8011079200bc135825911aa233c43b917f00665d4c2698191040e04f41829335046d00ce1e48031863209ac1008187040e07e4b4496e8805f00441e48041000205a405786fd06320fcc00980178032094c02b8108802702bc030865304020c64b368c4b02b10046020800102d202bc37e801300c2194c95b8011241a233c1f99153002e1c3c25991db0036187440e4017803202bc1298c0506062eacafd8b548027010400880af0dfa0fcc01f870f002618c40f48ba2802700fc3878048802302bc0c3888f040d000600c80030632000403080170392094c05786fd0ca6004c0208273048a02ac32f8211002203fc10c8d1d0381004e00c802f00c2000c0008017039202bc37e92b7119e454c43b82ab0362004c018803324e609bc0b89684806309dc5f08a1d2425004e00c802f00c2000c0008017039202bc37e92b7119e21dc329801306320f241ac8291006207f40ea865f00663d7c008403380c2117410c915b02e6073a018c07b015d00be00c80030002005c0e480af00c206c418c823d04e607540fe809f022a036200bc0190002000c2b8855d03de014c01c8013036201dc3b98359002e066c7f8804305ae3d1a00bc0190006004c00080530ae215742b58155036201dc3b9835905220f2418c8067008d004600c80af04a609dc21292fc8003004c0198001003206c400185730aea06940c7819f059a236c0088067048a003404b90f4802300640d2818f0ae6000c2ba82cd11b606ca000c1b1002600cc18c803b2372004401783590002355c00b40018362019c0378f05003200f401b81ad00de00c4462800306323d147a08edd03c63a0c00087350882098c01a8ed5253d00de0378036807b01bc0cd803781e23ca2017c319237201bc019802f0386066c0788058805f01bc0d880170ed233c45c5401780320abc0a5824d04861e12008c013006600ec18c91b9118a01bc05c8045002e070c0cd819900b200bc16e8003002241d482590710e6a1104525402f837a03247be401780de06c418c8067002e1da49ec83c71c51005e00c800300260d6414881b100ce0f240308319237201bc01d80370066012c01781b5007a052c00b8a8c807b02bc37e8653256e233c43b927304ee10949a7402f803206c4033804501722314001831916ba01340a59073049a090c7858fc704da579494f923905ba00bc013864300da119c42d8477094612e4ab6805f20d241b401e828a809b06c403383191e16005e00c81ef04da579491c802f004e005a025c06f01ae004201ec019088217ac2c8870a8077004c01d801902c614ac1538319028204ac27f80030e5a0acc27a84fb006e00cc2b5856d059a03e418793450dce0f2401e819b008f053c006403d8032000c166806111b606b45468fe300a100ee0098163000606c401b8319271a58a4012806f010e05149a6922d02fe019c1fe964f01cd00de00c804e8067006400183192d56003c0af81548027004c019803b006e0064001831900de00f40aa857f040648aa01ec01900f23c5a01bc019006e00cc00981b10632094c91594d9040600f40339646807b01bc0524037803200ec01981b100060c64076803d05a24b7c092857500de00da01ec033014e004a01dc1b100ee0064019801303ba01340f8806f1be900ce01e80330006014c037803a807b00cc001803d00a601bc507403d8032004c0198003063203dc029806f033606640528d2f055a0f24133814e8067006400981b1063200cc07b94d925be0064001803303920c6400980f729ae53640d8803d047a09cc0ea80af00c24f540fe819300a6)))) (q (q (ReplayFast.packedGroup 5 0x6400480b7040a000c1838001076200340d4834303a2145c016400d80320024adc80b70392174c0d48019079200040018009040a01d40a883b1258a3f24014836b0e1e00340088b471f050036102802d00130024001400583963f22000c0030012083c0008061001a00140c18ba6800b01840008653000a09dc35c8b28800b000400286f100360032002c00d00c200040028268801b0184000865304720014006821f180a30445d7845d17ee1bec3ba8d2b0176134446b88d517ce059c031400d8002000c004806100262e945d3820722ba00348fe88d7078a2e8457b8303175604b458e40138002004c00a827700d22ca200ac0010de20184329876d119e21dc46b8015038e02ecb5e817102d20804b368187079209fc80d861110d6055a00ac0010de2018432980030eda233c8a9887711ae00240349175001a0f145778b2306062cb413e80ee80270184000865303f21ae4593401180321cb4001830717f2304c0fa8009040215240a180ad1a122fa411e81ef06060b0c05f852b018a072c0ae8e71053900060008061182611740fa8003001200341e092971762195c1068b32801f16042c180e31839001600280eb038d001600c8003001e094c0308103000a05a40608c13180e05e422e8717004621ec3d1886911ce0a5461292090792446a002c0190006094c0308017000a004400a80ff00262fbc14b85bb1815005e0018017176245ac60940178032094c0888075040a08a200ac019001e018400e801100260a5c202801517de2fb452d8bf0802b000c91d8ba718160f041fa80208027356c5ee401180320014007801117de37a45f64011a4761dd439e8bfc800b00640d88253021e000c1e4800480070004001804102d62d6c0f9801522d62d9a001c00100062dc40f9801516ce48ec5b1400380022bcc5b88f5f00c22c54000801503e60f440744001800205a418c8011002607d437e801704d600ac2728061267a233c8bf8003060a061c56b80308007006413b8319042e15240a1821b0006073407c81fd0b620a2c14d822d2f1e04e46d28f4a8057004c0fc80130632005c13581f50dfa09dc00dd33b00c1004e00c8011000205a40018013003600bc5fe80190022006c015802f006600e437e80e10632003c12c88cf00c2454c329816f0cde256c01f403380322d445df8cbd001e00ca017c0190022006c0158003006a0a145998c07176200bc13f86e5060609944118c250c8a0a0201ac011007200d401b40398032000c18c810d04c900de5d09199164500d6008801b1d7200ae00c800102d2000c18c83b1242a4f5c015820b04ca00d416f8ba1007e44ac5d140358002) (ReplayFast.packedGroup 4 0x78400682b7056a174c00382a300260064000800300120a1c03a815100521c3c28d80611f064d3400a84d10b7e005c5d8800f1612004460e865704fa05a411f91b72cb9005e000815100521c3c0c08060802b0464000401383c2007c0858129067d001e00c80090392000c00083b103c2003415b82b5055201840a582010406081453082b1132e15840c7819f058a00640b480010762003400482b7056a07242e9800311b63f240a880291f060dac1378b47000d003600c800900020ec40018307125e0034105822b016a007c046801d0026023c15c81a30295004e00c800300020ec4497800d016a08ac00f808d01660c1c00481ff1fc2052c796852b024500360018001076224bc183800d03b2575c4be400d8032000c00083b1125e0c1c004800d0162004c1008015037207240a582b104ae078415240158032000c00083b1001a02c40ee81a90009004e00c8003001a027404d886d0162009400083b1125e0c1c110801303de077404680050396076c0ce817723420d82009c019001a02c4013800300020ec44978307001206e40e482b104ae078411994bd0342052a006c0190012000c05b820500ea00341108019001a0024adc80b7040a052c001807504de06a400c800900060c1c00083b11f920d0c0e8815f0e5a0da47228212801b)) (q (ReplayFast.packedGroup 3 0x54438780150a36003403083b1035e3f240b8836b113258f2005c00300020ec4003800b000a00240a595d7050d002e00c8307125e076404640058032001c0ef81f700060014094801f011a0034030800900de5d5c2268050800b006400381f700020ec4001800b03ba0012005c019000e00041d881f70006001400083b1001a002c0d78009023e052a005c06f00820024100806704de448a003c01900020ec40018007011207740f2800900de15ac183892f000a4da40e5801f012608ac8a68028800f000c183801900020ec400482b703920aa400181e1000e0074087828700f2002a003c0190012072400180010762) (q (ReplayFast.packedGroup 1 0x640018001000a0184004800b0a3601e42b780751f060054014845d0dea003408e8ade801b0064002800100060024005856f00ea3e0c03c80290dea) (ReplayFast.packedGroup 0 0x1400180010762001c18381d8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31831 : (runProg 6 (evenMask 217) (s31831,get4 s31831 0) p31831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h87 h91 h96 h110 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31831 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7361 u64 64),(R u1 Z8 1)⟩,⟨(R u112 (R u78 Z788 78) 112),(R (R Z4560 u106 106) u109 109),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R Z1762 u106 106),(R (R Z5620 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2710,(R Z6492 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z168 68),Z3741,Z7506,(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z4938,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1990,(R (R Z5730 u109 109) u126 126),Z1990,Z1990⟩,⟨Z2859,Z6725,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),(R Z4084 u106 106),(R Z7745 u47 47),(R u1 Z392 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2226,Z5990,Z2226,Z2226⟩,⟨(R u57 Z2955 57),Z6937,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1435,(R Z5376 u106 106),Z1435,Z1435⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3237 u47 47),(R Z7155 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z7398,(R u65 Z26 65)⟩,⟨Z890,Z4620,Z890,Z890⟩,⟨Z1808,(R (R Z5643 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R Z7575 u47 47),(R u65 Z213 65)⟩,⟨Z1101,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1101,Z1101⟩,⟨Z2024,(R Z5775 u106 106),Z2024,Z2024⟩,⟨Z2899,Z6781,Z2899,Z2899⟩⟩,⟨⟨(R Z462 u14 14),(R Z4143 u102 102),(R Z7794 u47 47),(R Z462 u14 14)⟩,⟨Z1305,(R (R (R (R Z5235 u32 32) u87 87) u96 96) u102 102),Z1305,Z1305⟩,⟨Z2258,Z6054,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6979 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4436 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1478,(R (R Z5510 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2600,Z6342,Z2600,Z2600⟩,⟨Z3331,Z7194,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R Z7431 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z941 u27 27),(R Z4688 u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),(R (R Z5666 u102 102) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6594,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,Z3858,Z7641,Z303⟩,⟨Z1122,(R Z5001 u102 102),Z1122,Z1122⟩,⟨(R u112 Z2064 112),(R Z5805 u126 126),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2920 57),Z6839,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4232 u87 87),(R Z7832 u64 64),(R u91 Z535 91)⟩,⟨Z1338,(R (R Z5273 u87 87) u106 106),Z1338,Z1338⟩,⟨(R Z2320 u46 46),Z6126,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3088,(R Z7028 u47 47),Z3088,Z3088⟩⟩,⟨⟨Z717,(R (R Z4458 u32 32) u96 96),Z717,Z717⟩,⟨(R u78 Z1532 78),(R Z5565 u109 109),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2646,(R Z6400 u64 64),Z2646,Z2646⟩,⟨Z3390,(R Z7254 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3712,(R Z7465 u47 47),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R Z4730 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R (R Z5700 u102 102) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z6664 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R Z7675 u47 47),(R u4 Z347 4)⟩,⟨Z1148,(R Z5032 u109 109),Z1148,Z1148⟩,⟨(R Z2159 u46 46),Z5856,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4303,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6193,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7077,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z749,(R Z4491 u102 102),Z749,Z749⟩,⟨(R u65 Z1689 65),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6453,Z2680,Z2680⟩,⟨Z3465,Z7297,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R Z7369 u64 64),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4579 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R Z5624 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2716,Z6510,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z172 68),Z3776,(R Z7530 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R Z4944 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2003 u47 47),Z5742,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4106,(R Z7758 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z6946,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,(R Z5388 u126 126),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6301,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3259,(R Z7172 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z7405,(R u65 Z30 65)⟩,⟨Z899,(R Z4634 u109 109),Z899,Z899⟩,⟨Z1816,(R (R Z5647 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R Z6560 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3808,Z7586,Z228⟩,⟨Z1107,(R (R Z4986 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2028,(R (R Z5781 u106 106) u126 126),Z2028,Z2028⟩,⟨Z2904,(R Z6790 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z478 78),Z4174,(R Z7800 u47 47),(R u78 Z478 78)⟩,⟨Z1314,(R (R (R (R Z5239 u32 32) u87 87) u96 96) u109 109),Z1314,Z1314⟩,⟨(R Z2268 u48 48),Z6066,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3039 121),(R Z6998 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1496,(R (R Z5515 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2605,Z6354,Z2605,Z2605⟩,⟨Z3352,(R Z7201 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7439,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z952 91),Z4700,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),(R (R Z5671 u102 102) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z6618 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3862,(R Z7651 u64 64),(R Z328 u87 87)⟩,⟨Z1126,Z5007,Z1126,Z1126⟩,⟨(R u112 Z2076 112),(R Z5816 u126 126),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2927 57),(R Z6853 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4240 u87 87),(R Z7842 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1372 91),(R Z5280 u87 87),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2434 112),Z6140,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3095,(R Z7036 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1553,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1553,Z1553⟩,⟨Z2660,Z6410,Z2660,Z2660⟩,⟨Z3417,(R Z7262 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,Z7474,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z4907,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R (R Z5707 u102 102) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2817 53),(R Z6678 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R Z7681 u64 64),(R u68 Z361 68)⟩,⟨Z1182,(R Z5045 u126 126),Z1182,Z1182⟩,⟨(R Z2210 u47 47),(R Z5871 u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),Z6910,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4371 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1393 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2489 112),(R Z6222 u47 47),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7107,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z754,(R Z4504 u102 102),Z754,Z754⟩,⟨(R u65 Z1700 65),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2691,Z6469,Z2691,Z2691⟩,⟨Z3472,(R Z7304 u47 47),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R Z7382 u64 64),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4588 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6532 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R Z7549 u47 47),(R u1 Z176 1)⟩,⟨Z1081,(R Z4967 u102 102),Z1081,Z1081⟩,⟨Z2008,(R Z5757 u106 106),Z2008,Z2008⟩,⟨Z2890,Z6752,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z424 65),Z4118,(R Z7768 u64 64),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5156 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,(R Z6026 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4427 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1469,Z5403,Z1469,Z1469⟩,⟨Z2560,Z6310,Z2560,Z2560⟩,⟨Z3295,Z7180,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7416,(R u65 Z34 65)⟩,⟨Z911,(R Z4646 u109 109),Z911,Z911⟩,⟨(R u4 Z1825 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6565 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3828,(R Z7604 u64 64),(R u78 Z256 78)⟩,⟨Z1114,(R (R Z4990 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2034,(R (R Z5786 u106 106) u126 126),Z2034,Z2034⟩,⟨Z2908,(R Z6805 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z515,(R (R (R Z4203 u32 32) u87 87) u96 96),Z7806,Z515⟩,⟨Z1322,(R (R (R Z5244 u32 32) u87 87) u96 96),Z1322,Z1322⟩,⟨Z2276,Z6082,Z2276,Z2276⟩,⟨Z3060,(R Z7008 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z705,(R (R Z4449 u32 32) u96 96),Z705,Z705⟩,⟨Z1500,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1500,Z1500⟩,⟨Z2609,Z6364,Z2609,Z2609⟩,⟨Z3359,(R Z7224 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,(R Z7450 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R (R Z5682 u102 102) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3874,Z7661,(R Z333 u87 87)⟩,⟨Z1131,(R Z5017 u106 106),Z1131,Z1131⟩,⟨(R u57 Z2089 57),(R Z5829 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z6868 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4252 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1376 91),(R (R (R Z5290 u87 87) u109 109) u126 126),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2444,(R Z6158 u47 47),Z2444,Z2444⟩,⟨Z3099,(R Z7050 u47 47),Z3099,Z3099⟩⟩,⟨⟨Z737,(R (R Z4467 u32 32) u96 96),Z737,Z737⟩,⟨Z1573,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1573,Z1573⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3424,(R Z7275 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R Z7480 u47 47),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z4913 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z5717 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6688 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4056 u87 87),(R Z7696 u64 64),(R u68 Z372 68)⟩,⟨Z1198,(R (R Z5065 u87 87) u109 109),Z1198,Z1198⟩,⟨Z2216,Z5962,Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z6917,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4387,Z599,Z599⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z5350 u32 32) u96 96) u126 126),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6234,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7117 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4512 u102 102),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1720,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1720,Z1720⟩,⟨Z2697,Z6473,Z2697,Z2697⟩,⟨Z3491,(R Z7331 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7391 u64 64),(R u65 Z22 65)⟩,⟨Z882,Z4608,Z882,Z882⟩,⟨Z1799,(R (R Z5639 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2727 53),Z6541,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3791,(R Z7566 u64 64),(R u65 Z202 65)⟩,⟨Z1090,Z4975,Z1090,Z1090⟩,⟨Z2013,(R (R Z5765 u106 106) u109 109),Z2013,Z2013⟩,⟨Z2895,Z6764,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4138 u32 32) u96 96),(R Z7781 u64 64),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5200 u87 87) u109 109),Z1288,Z1288⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z6965,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1473,Z5409,Z1473,Z1473⟩,⟨Z2582,Z6326,Z2582,Z2582⟩,⟨(R (R Z3312 u96 96) u126 126),Z7190,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R Z7422 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,Z4679,Z916,Z916⟩,⟨(R u4 Z1833 4),(R (R Z5661 u102 102) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6578,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3835,(R Z7620 u47 47),Z281⟩,⟨Z1118,(R (R Z4994 u102 102) u109 109),Z1118,Z1118⟩,⟨(R Z2055 u48 48),(R Z5791 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),Z6823,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z526,(R Z4220 u87 87),(R Z7822 u64 64),Z526⟩,⟨Z1330,(R (R Z5254 u87 87) u102 102),Z1330,Z1330⟩,⟨(R Z2292 u106 106),(R Z6100 u64 64),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3074 u64 64),Z7020,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z710,(R (R Z4453 u32 32) u96 96),Z710,Z710⟩,⟨Z1518,(R Z5550 u106 106),Z1518,Z1518⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3380,(R Z7235 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,(R Z7458 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z982 4),(R Z4716 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z5694 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z6646,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R Z7666 u64 64),(R u4 Z340 4)⟩,⟨Z1137,Z5025,Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R Z5836 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4264 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1384 91),(R Z5309 u87 87),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2453 u109 109),Z6170,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3103,Z7070,Z3103,Z3103⟩⟩,⟨⟨Z744,(R (R Z4476 u102 102) u106 106),Z744,Z744⟩,⟨(R u91 Z1598 91),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2671,Z6442,Z2671,Z2671⟩,⟨Z3430,(R Z7282 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7488 u64 64),(R u68 Z164 68)⟩,⟨Z1023,(R Z4926 u87 87),Z1023,Z1023⟩,⟨Z1978,(R Z5723 u126 126),Z1978,Z1978⟩,⟨(R u117 Z2835 117),(R Z6710 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4071 u32 32) u96 96),(R Z7724 u47 47),(R u68 Z379 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z5115 u32 32) u96 96) u102 102),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨(R u57 Z2951 57),(R Z6929 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4406,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1423 91),(R Z5362 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2498 112),Z6270,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7134 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4548 u126 126),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1735,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),Z1735,Z1735⟩,⟨Z2704,Z6486,Z2704,Z2704⟩,⟨Z3500,(R Z7342 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3534,Z7362,(R u1 Z9 1)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z4568 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5621 u32 32) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2713,Z6493,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z169 68),Z3756,(R Z7511 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R (R Z4939 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1998 u47 47),(R Z5731 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2865,(R Z6728 u47 47),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z395 1),Z4088,(R Z7747 u64 64),(R u1 Z395 1)⟩,⟨(R Z1234 u96 96),(R (R Z5121 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨(R u57 Z2956 57),Z6940,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,Z4419,Z637,Z637⟩,⟨Z1436,(R Z5379 u106 106),Z1436,Z1436⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6290 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3245,(R Z7162 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,Z7400,(R u65 Z27 65)⟩,⟨Z892,(R Z4626 u109 109),Z892,Z892⟩,⟨Z1813,(R (R Z5644 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2735 53),Z6549,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,Z7576,(R u65 Z214 65)⟩,⟨Z1103,(R (R Z4982 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2025,(R Z5776 u106 106),Z2025,Z2025⟩,⟨Z2900,Z6784,Z2900,Z2900⟩⟩,⟨⟨Z464,(R Z4150 u106 106),(R (R Z7795 u47 47) u64 64),Z464⟩,⟨Z1308,(R (R (R Z5236 u32 32) u87 87) u96 96),Z1308,Z1308⟩,⟨(R Z2264 u48 48),Z6058,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3036 121),(R Z6981 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1481,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1481,Z1481⟩,⟨Z2601,(R Z6346 u64 64),Z2601,Z2601⟩,⟨Z3337,Z7196,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7433 u64 64),Z88⟩,⟨(R Z942 u27 27),Z4692,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),(R (R Z5667 u102 102) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z6597 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z311,Z3859,(R Z7642 u64 64),Z311⟩,⟨Z1123,(R Z5002 u106 106),Z1123,Z1123⟩,⟨(R u112 Z2065 112),Z5806,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2921 57),(R Z6845 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4235 u87 87),(R Z7834 u47 47),(R u91 Z538 91)⟩,⟨Z1339,(R (R (R Z5275 u87 87) u106 106) u126 126),Z1339,Z1339⟩,⟨(R Z2321 u47 47),Z6129,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3092,(R Z7030 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z719,(R (R Z4460 u32 32) u96 96),Z719,Z719⟩,⟨(R u78 Z1534 78),Z5572,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2649,Z6402,Z2649,Z2649⟩,⟨Z3412,(R Z7256 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R Z7467 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R Z4731 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5701 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),Z6666,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7676,(R u4 Z351 4)⟩,⟨Z1151,(R (R Z5034 u109 109) u126 126),Z1151,Z1151⟩,⟨(R Z2161 u46 46),Z5859,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),Z6902,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2485 112),Z6194,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7079 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z750,(R Z4494 u102 102),Z750,Z750⟩,⟨(R u65 Z1692 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6454,Z2681,Z2681⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R Z7374 u47 47),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4582 u106 106) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1782,Z1782⟩,⟨Z2717,Z6514,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z173 68),Z3778,Z7533,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4948,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z5745 u126 126),Z2004,Z2004⟩,⟨(R Z2883 u64 64),Z6742,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4108,(R Z7760 u47 47),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨(R (R Z2998 u106 106) u126 126),Z6952,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1452,Z5389,Z1452,Z1452⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3260,Z7173,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z7408 u47 47),(R u65 Z31 65)⟩,⟨Z901,(R Z4640 u109 109),Z901,Z901⟩,⟨Z1817,(R (R (R Z5648 u32 32) u96 96) u126 126),Z1817,Z1817⟩,⟨(R u117 Z2739 117),Z6561,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R Z7587 u64 64),(R Z249 u14 14)⟩,⟨Z1108,(R (R Z4987 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2029,(R Z5782 u106 106),Z2029,Z2029⟩,⟨Z2905,(R Z6792 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z490 u106 106),(R Z4182 u126 126),Z7801,(R Z490 u106 106)⟩,⟨Z1315,(R (R (R Z5241 u32 32) u87 87) u96 96),Z1315,Z1315⟩,⟨(R u112 Z2273 112),Z6074,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7000 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4446 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1497,(R (R Z5516 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2606,Z6358,Z2606,Z2606⟩,⟨Z3353,(R Z7212 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R Z7441 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z958 91),(R Z4702 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R Z5674 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z329,Z3866,Z7654,Z329⟩,⟨Z1127,Z5009,Z1127,Z1127⟩,⟨(R Z2079 u102 102),(R Z5823 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2928 57),(R Z6855 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4244 u87 87),(R (R Z7847 u47 47) u64 64),(R u4 Z551 4)⟩,⟨(R u91 Z1373 91),(R Z5282 u87 87),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2435 112),Z6145,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3096,Z7038,Z3096,Z3096⟩⟩,⟨⟨Z732,(R (R (R Z4464 u32 32) u96 96) u126 126),Z732,Z732⟩,⟨Z1567,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1567,Z1567⟩,⟨Z2661,Z6412,Z2661,Z2661⟩,⟨Z3418,(R Z7264 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R Z7476 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R Z6680 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3950,(R (R Z7686 u47 47) u64 64),(R u68 Z365 68)⟩,⟨Z1186,(R Z5049 u126 126),Z1186,Z1186⟩,⟨(R Z2212 u47 47),Z5914,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2944 121),Z6911,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4372 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R (R Z5347 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z6224 u47 47),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7112,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z755,(R (R Z4506 u102 102) u126 126),Z755,Z755⟩,⟨(R u65 Z1703 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2692,Z6470,Z2692,Z2692⟩,⟨Z3475,(R Z7306 u64 64),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R Z7385 u47 47),(R u1 Z18 1)⟩,⟨Z859,Z4600,Z859,Z859⟩,⟨Z1793,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z1793,Z1793⟩,⟨(R u53 Z2724 53),Z6533,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R Z7551 u64 64),(R u1 Z180 1)⟩,⟨Z1084,Z4968,Z1084,Z1084⟩,⟨Z2009,(R (R Z5759 u106 106) u126 126),Z2009,Z2009⟩,⟨Z2891,Z6755,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),Z4119,(R Z7773 u47 47),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5171 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2238,(R Z6028 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3002 57),(R Z6958 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4428 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1470,Z5404,Z1470,Z1470⟩,⟨Z2573,Z6314,Z2573,Z2573⟩,⟨(R u112 Z3296 112),Z7182,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,Z7417,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R Z4647 u109 109),Z913,Z913⟩,⟨(R u4 Z1827 4),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z6566 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3829,(R Z7609 u47 47),(R u78 Z262 78)⟩,⟨Z1115,(R Z4991 u102 102),Z1115,Z1115⟩,⟨Z2040,(R Z5787 u106 106),Z2040,Z2040⟩,⟨Z2909,Z6812,Z2909,Z2909⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4204 u32 32) u87 87) u96 96),(R (R Z7816 u47 47) u64 64),(R Z517 u27 27)⟩,⟨Z1325,(R (R (R (R Z5245 u32 32) u87 87) u96 96) u126 126),Z1325,Z1325⟩,⟨Z2278,(R Z6090 u47 47),Z2278,Z2278⟩,⟨Z3062,(R Z7013 u47 47),Z3062,Z3062⟩⟩,⟨⟨Z706,(R (R Z4450 u32 32) u96 96),Z706,Z706⟩,⟨Z1505,(R (R Z5520 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2610,Z6372,Z2610,Z2610⟩,⟨Z3373,(R Z7226 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3689,(R Z7452 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3875,Z7662,Z334⟩,⟨Z1132,(R (R Z5019 u106 106) u126 126),Z1132,Z1132⟩,⟨(R u57 Z2095 57),(R (R Z5830 u109 109) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R Z6871 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4261 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1377 91),(R (R Z5291 u87 87) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2445,Z6162,Z2445,Z2445⟩,⟨Z3100,(R Z7052 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z739,(R (R Z4468 u32 32) u96 96),Z739,Z739⟩,⟨(R u91 Z1591 91),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2666,Z6430,Z2666,Z2666⟩,⟨Z3425,Z7276,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7481,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4919 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z5719,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6702 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4067,(R Z7702 u47 47),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R (R Z5075 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z6922,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,Z4388,Z615,Z615⟩,⟨(R Z1418 u27 27),(R (R Z5351 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6253,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨(R Z3183 u46 46),Z7123,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4520,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1726,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2698,Z6474,Z2698,Z2698⟩,⟨Z3493,Z7335,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,(R Z7395 u47 47),(R u65 Z23 65)⟩,⟨Z885,(R Z4616 u126 126),Z885,Z885⟩,⟨Z1802,(R (R Z5640 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6542,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3794,Z7567,(R u65 Z206 65)⟩,⟨Z1093,(R Z4977 u126 126),Z1093,Z1093⟩,⟨Z2016,(R (R (R Z5766 u106 106) u109 109) u126 126),Z2016,Z2016⟩,⟨Z2896,Z6767,Z2896,Z2896⟩⟩,⟨⟨Z436,(R (R Z4139 u32 32) u96 96),(R Z7784 u47 47),Z436⟩,⟨Z1299,(R (R Z5206 u87 87) u126 126),Z1299,Z1299⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨(R u121 Z3026 121),(R Z6968 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1474,Z5412,Z1474,Z1474⟩,⟨Z2585,Z6330,Z2585,Z2585⟩,⟨Z3317,Z7191,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,Z7426,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,Z4680,Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5662 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6582,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z290,Z3837,(R Z7622 u64 64),Z290⟩,⟨Z1119,(R Z4996 u102 102),Z1119,Z1119⟩,⟨(R Z2056 u48 48),(R Z5793 u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2916 57),(R Z6826 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4221 u87 87) u109 109),(R Z7824 u47 47),(R u91 Z529 91)⟩,⟨Z1334,(R (R (R Z5256 u87 87) u102 102) u126 126),Z1334,Z1334⟩,⟨(R (R Z2316 u46 46) u47 47),Z6110,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z711,(R (R Z4454 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5551 u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2634,(R Z6390 u47 47),Z2634,Z2634⟩,⟨Z3382,(R Z7237 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3696,(R Z7460 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z984 4),Z4719,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z5695 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),(R Z6652 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7670 u47 47),(R u4 Z341 4)⟩,⟨Z1141,Z5026,Z1141,Z1141⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5837 u109 109) u126 126),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2936 121),(R Z6883 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4266 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6174,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3104,Z7071,Z3104,Z3104⟩⟩,⟨⟨Z745,(R Z4480 u102 102),Z745,Z745⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R (R Z5597 u32 32) u96 96) u102 102),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2674,(R Z6446 u64 64),Z2674,Z2674⟩,⟨Z3441,(R Z7290 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R Z7498 u47 47),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z4927 u87 87) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1981,(R Z5726 u109 109),Z1981,Z1981⟩,⟨(R u117 Z2843 117),(R Z6712 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,(R (R Z4072 u32 32) u96 96),(R (R Z7731 u47 47) u64 64),Z384⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5116 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2222,Z5982,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R Z6931 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4407,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1424 91),Z5368,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2499 112),Z6274,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R Z3233 u64 64),(R Z7136 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4552,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1736,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2705,(R Z6489 u64 64),Z2705,Z2705⟩,⟨Z3505,(R Z7350 u47 47),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3538,Z7364,(R u1 Z10 1)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4570 u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5622 u32 32) u96 96),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2714,Z6494,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z170 68),Z3763,Z7522,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4940 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2000,Z5738,Z2000,Z2000⟩,⟨Z2878,(R Z6730 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4092 u109 109),(R Z7753 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z6943 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,Z4420,Z639,Z639⟩,⟨(R Z1446 u96 96),(R (R Z5380 u106 106) u126 126),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6294,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3246,(R Z7164 u47 47),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7401,(R u65 Z28 65)⟩,⟨Z895,(R Z4628 u109 109),Z895,Z895⟩,⟨Z1814,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z6550,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R Z7577 u64 64),(R u65 Z219 65)⟩,⟨Z1104,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1104,Z1104⟩,⟨Z2026,(R Z5779 u106 106),Z2026,Z2026⟩,⟨Z2901,Z6785,Z2901,Z2901⟩⟩,⟨⟨(R Z466 u14 14),Z4166,(R Z7796 u64 64),(R Z466 u14 14)⟩,⟨Z1310,(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),Z1310,Z1310⟩,⟨Z2266,Z6061,Z2266,Z2266⟩,⟨(R u121 Z3037 121),(R Z6989 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1487,(R (R Z5512 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2602,(R Z6348 u64 64),Z2602,Z2602⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z7434,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z943 u27 27),Z4695,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1851 68),(R (R Z5668 u102 102) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6600 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z316,Z3860,Z7643,Z316⟩,⟨Z1124,Z5003,Z1124,Z1124⟩,⟨Z2066,(R Z5809 u126 126),Z2066,Z2066⟩,⟨(R u57 Z2922 57),(R Z6847 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z541,(R Z4236 u87 87),(R Z7840 u47 47),Z541⟩,⟨(R u91 Z1368 91),(R (R Z5276 u87 87) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2432 112),Z6130,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3093,(R Z7034 u47 47),Z3093,Z3093⟩⟩,⟨⟨Z722,(R (R (R Z4461 u32 32) u96 96) u126 126),Z722,Z722⟩,⟨(R u78 Z1543 78),Z5576,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3413,Z7257,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3716,Z7468,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R Z4732 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5702 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R Z6670 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R Z7677 u64 64),(R u4 Z352 4)⟩,⟨Z1153,(R Z5035 u109 109),Z1153,Z1153⟩,⟨Z2189,(R Z5862 u126 126),Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z6907,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1391 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2487 112),Z6206,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z752,(R Z4496 u102 102),Z752,Z752⟩,⟨(R u65 Z1694 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2689,Z6456,Z2689,Z2689⟩,⟨Z3470,Z7299,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R Z7376 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4584 u106 106) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1787,Z1787⟩,⟨Z2718,Z6526,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z174 68),Z3780,(R Z7536 u47 47),(R u68 Z174 68)⟩,⟨(R Z1070 u87 87),(R Z4950 u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2005,Z5746,Z2005,Z2005⟩,⟨(R Z2884 u64 64),Z6748,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4112,(R Z7762 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5130 u102 102) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6018 u47 47),Z2235,Z2235⟩,⟨Z2999,Z6953,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1459,(R (R Z5395 u109 109) u126 126),Z1459,Z1459⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3261,Z7178,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7409,(R u65 Z32 65)⟩,⟨Z903,(R (R Z4642 u109 109) u126 126),Z903,Z903⟩,⟨Z1818,(R (R Z5649 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z7596 u64 64),(R Z250 u14 14)⟩,⟨Z1110,(R (R Z4988 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2030,(R Z5783 u106 106),Z2030,Z2030⟩,⟨Z2906,Z6797,Z2906,Z2906⟩⟩,⟨⟨Z493,(R Z4200 u87 87),(R Z7802 u64 64),Z493⟩,⟨Z1316,(R (R (R Z5242 u32 32) u87 87) u96 96),Z1316,Z1316⟩,⟨(R u112 Z2274 112),Z6077,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7003,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4447 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1498,(R (R Z5517 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2607,Z6361,Z2607,Z2607⟩,⟨Z3355,Z7216,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,Z7442,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z966 u87 87),(R Z4703 u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1859 68),(R Z5676 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z6626 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3868,(R Z7657 u47 47),(R Z330 u87 87)⟩,⟨Z1128,(R Z5010 u126 126),Z1128,Z1128⟩,⟨Z2083,(R (R Z5826 u109 109) u126 126),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6862 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4250 u87 87),(R (R Z7852 u47 47) u64 64),(R u4 Z554 4)⟩,⟨(R u91 Z1374 91),(R (R Z5286 u87 87) u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 Z2436 112),Z6146,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3097,Z7042,Z3097,Z3097⟩⟩,⟨⟨Z733,(R (R Z4465 u32 32) u96 96),Z733,Z733⟩,⟨Z1568,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1568,Z1568⟩,⟨Z2662,Z6422,Z2662,Z2662⟩,⟨Z3420,(R Z7269 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3722,Z7477,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4909 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R Z5715 u106 106) u126 126),Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z6682,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3959,(R Z7687 u64 64),(R u68 Z366 68)⟩,⟨Z1189,Z5053,Z1189,Z1189⟩,⟨(R Z2214 u47 47),Z5954,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2945 121),(R Z6914 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4374 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1409,(R (R Z5348 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6226,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R Z3180 u64 64),Z7113,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4508 u102 102) u126 126),Z756,Z756⟩,⟨Z1706,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1706,Z1706⟩,⟨Z2693,Z6471,Z2693,Z2693⟩,⟨Z3488,(R Z7317 u47 47),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R Z7387 u64 64),(R u65 Z20 65)⟩,⟨Z864,Z4606,Z864,Z864⟩,⟨Z1796,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6537,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3787,(R Z7558 u47 47),(R u1 Z181 1)⟩,⟨Z1087,(R Z4969 u106 106),Z1087,Z1087⟩,⟨Z2010,(R Z5760 u106 106),Z2010,Z2010⟩,⟨Z2892,(R Z6761 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),Z4120,(R Z7775 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5195 u32 32) u87 87) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6959,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1471,Z5405,Z1471,Z1471⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨(R u112 Z3298 112),(R Z7185 u47 47),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7420 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R Z4648 u109 109),Z914,Z914⟩,⟨(R u4 Z1828 4),(R (R Z5653 u102 102) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z6568 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3830,(R Z7615 u47 47),(R u78 Z268 78)⟩,⟨Z1116,(R (R Z4992 u102 102) u106 106),Z1116,Z1116⟩,⟨(R Z2052 u48 48),(R (R Z5788 u106 106) u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2910,(R Z6815 u47 47),Z2910,Z2910⟩⟩,⟨⟨(R Z518 u27 27),(R Z4212 u87 87),(R Z7820 u47 47),(R Z518 u27 27)⟩,⟨Z1328,(R (R (R Z5246 u32 32) u87 87) u96 96),Z1328,Z1328⟩,⟨(R u112 Z2285 112),Z6094,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3072,(R Z7015 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z707,(R (R Z4451 u32 32) u96 96),Z707,Z707⟩,⟨Z1507,(R (R Z5530 u102 102) u126 126),Z1507,Z1507⟩,⟨Z2611,Z6377,Z2611,Z2611⟩,⟨Z3375,Z7230,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3690,Z7453,(R u4 Z143 4)⟩,⟨(R u4 Z978 4),Z4707,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R (R Z5686 u102 102) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z6642 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R Z7664 u47 47),(R u4 Z335 4)⟩,⟨Z1134,(R Z5020 u106 106),Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R Z5831 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z6873 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4262 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1379 91),(R Z5304 u87 87),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2446,(R Z6166 u64 64),Z2446,Z2446⟩,⟨Z3101,(R Z7065 u47 47),Z3101,Z3101⟩⟩,⟨⟨Z742,(R Z4470 u102 102),Z742,Z742⟩,⟨(R u91 Z1592 91),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2667,(R Z6437 u47 47),Z2667,Z2667⟩,⟨Z3427,(R Z7277 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R Z7486 u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4924 u32 32) u87 87) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z5720,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2833 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4068,(R Z7704 u64 64),(R u68 Z377 68)⟩,⟨Z1221,(R Z5076 u102 102),Z1221,Z1221⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨(R u57 Z2949 57),Z6923,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z619,(R Z4391 u109 109),Z619,Z619⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5353 u102 102) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6254,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7126,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4532,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1729,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2699,(R Z6482 u47 47),Z2699,Z2699⟩,⟨Z3495,Z7337,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7396 u47 47) u64 64),(R u65 Z24 65)⟩,⟨Z887,Z4618,Z887,Z887⟩,⟨Z1803,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6544,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3797,Z7570,(R u65 Z207 65)⟩,⟨Z1096,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1096,Z1096⟩,⟨Z2021,(R (R Z5767 u106 106) u109 109),Z2021,Z2021⟩,⟨Z2897,Z6770,Z2897,Z2897⟩⟩,⟨⟨Z440,(R (R Z4140 u32 32) u96 96),(R Z7786 u64 64),Z440⟩,⟨Z1300,(R (R (R Z5222 u32 32) u87 87) u96 96),Z1300,Z1300⟩,⟨Z2245,Z6046,Z2245,Z2245⟩,⟨(R u121 Z3027 121),(R Z6970 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4434 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,(R Z5417 u126 126),Z1475,Z1475⟩,⟨Z2598,(R Z6338 u47 47),Z2598,Z2598⟩,⟨Z3319,Z7192,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,Z7428,(R u68 (R u65 Z63 65) 68)⟩,⟨Z924,Z4683,Z924,Z924⟩,⟨(R u4 Z1836 4),(R (R Z5663 u102 102) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z6590 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z301,Z3839,(R Z7632 u64 64),Z301⟩,⟨Z1120,(R Z4998 u102 102),Z1120,Z1120⟩,⟨(R u112 Z2061 112),(R (R Z5794 u109 109) u126 126),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2917 57),(R Z6828 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4223 u87 87) u109 109),(R Z7830 u47 47),(R u91 Z531 91)⟩,⟨Z1336,(R Z5259 u87 87),Z1336,Z1336⟩,⟨(R (R Z2318 u46 46) u47 47),Z6114,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3078 u64 64),(R Z7024 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z713,(R (R Z4455 u32 32) u96 96),Z713,Z713⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5557 u126 126),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩,⟨Z3385,(R Z7245 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3707,Z7461,(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R Z4724 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5698 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z6654,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R Z7672 u64 64),(R u4 Z345 4)⟩,⟨Z1143,(R Z5027 u126 126),Z1143,Z1143⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z6898 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4275 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),Z5331,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6182,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3105,Z7072,Z3105,Z3105⟩⟩,⟨⟨Z746,(R (R Z4482 u102 102) u109 109),Z746,Z746⟩,⟨Z1659,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1659,Z1659⟩,⟨Z2675,(R Z6448 u64 64),Z2675,Z2675⟩,⟨Z3443,(R (R Z7291 u47 47) u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7500 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R (R Z4929 u87 87) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1983,(R Z5727 u109 109),Z1983,Z1983⟩,⟨(R u117 Z2844 117),Z6713,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R Z4076 u102 102),(R Z7738 u47 47),Z387⟩,⟨(R Z1231 u87 87),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2223,Z5984,Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z6934,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4414 u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1429 91),(R Z5371 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2500 112),(R Z6282 u47 47),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7142 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4556 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1738,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1738,Z1738⟩,⟨Z2706,(R Z6490 u64 64),Z2706,Z2706⟩,⟨Z3506,(R Z7352 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R Z7367 u47 47),(R u1 Z11 1)⟩,⟨Z811,(R Z4572 u106 106),Z811,Z811⟩,⟨Z1765,(R (R (R Z5623 u32 32) u96 96) u126 126),Z1765,Z1765⟩,⟨Z2715,Z6509,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z171 68),Z3775,(R Z7528 u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z4941,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),(R Z5741 u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2880 u64 64),Z6733,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4104,(R Z7756 u47 47),(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5124 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R u121 Z2976 121),(R Z6945 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1447,(R Z5381 u106 106),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6298,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3258,(R (R Z7171 u47 47) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7403,(R u65 Z29 65)⟩,⟨Z897,(R Z4632 u109 109),Z897,Z897⟩,⟨Z1815,(R (R Z5646 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6557 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3806,(R Z7585 u47 47),Z225⟩,⟨Z1105,(R (R Z4985 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2027,(R Z5780 u106 106),Z2027,Z2027⟩,⟨Z2903,Z6787,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z472 78),Z4167,Z7797,(R u78 Z472 78)⟩,⟨Z1313,(R (R (R Z5238 u32 32) u87 87) u96 96),Z1313,Z1313⟩,⟨(R Z2267 u48 48),Z6062,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6991 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1495,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1495,Z1495⟩,⟨Z2604,Z6350,Z2604,Z2604⟩,⟨Z3351,(R Z7199 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,Z7438,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z945 91),Z4696,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6606,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z322,Z3861,(R Z7649 u47 47),Z322⟩,⟨Z1125,Z5006,Z1125,Z1125⟩,⟨(R u112 Z2073 112),Z5813,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2926 57),Z6850,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,(R Z4239 u87 87),(R (R Z7841 u47 47) u64 64),Z546⟩,⟨(R u91 Z1370 91),(R (R Z5277 u87 87) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2433 112),Z6134,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3094,(R (R Z7035 u47 47) u64 64),Z3094,Z3094⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4462 u32 32) u96 96) u126 126),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1548 u96 96) u126 126),Z5583,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2659,Z6409,Z2659,Z2659⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3718,(R Z7471 u47 47),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4905,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5704 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2810 53),(R Z6672 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R Z7679 u47 47),(R u4 Z353 4)⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨Z2198,(R Z5868 u126 126),Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z6908,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4370 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1392 91),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2488 112),Z6214,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7104 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z753,(R Z4499 u102 102),Z753,Z753⟩,⟨(R u65 Z1698 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z6464,Z2690,Z2690⟩,⟨Z3471,Z7301,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7380 u47 47),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4586 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R Z6530 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,Z3782,(R Z7538 u64 64),Z175⟩,⟨Z1076,(R (R Z4966 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2007,(R Z5752 u126 126),Z2007,Z2007⟩,⟨(R Z2885 u64 64),Z6749,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4116 u126 126),(R (R Z7767 u47 47) u64 64),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5134 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R u57 Z3000 57),(R Z6956 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4426 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1464,(R Z5396 u109 109),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6309,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3263,Z7179,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7412,(R u65 Z33 65)⟩,⟨Z908,(R (R Z4644 u109 109) u126 126),Z908,Z908⟩,⟨(R u4 Z1822 4),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6564,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3827,(R Z7602 u47 47),(R Z254 u14 14)⟩,⟨Z1113,(R (R (R Z4989 u32 32) u96 96) u126 126),Z1113,Z1113⟩,⟨Z2033,(R Z5785 u106 106),Z2033,Z2033⟩,⟨Z2907,Z6800,Z2907,Z2907⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z7805 u47 47),(R Z514 u27 27)⟩,⟨Z1317,(R (R (R Z5243 u32 32) u87 87) u96 96),Z1317,Z1317⟩,⟨(R u112 Z2275 112),Z6078,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3052,(R Z7006 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4448 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1499,(R (R Z5518 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2608,Z6362,Z2608,Z2608⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z7443 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z4704 u126 126),Z970,Z970⟩,⟨(R u68 Z1860 68),(R (R Z5681 u102 102) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z6628 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3873,(R Z7659 u64 64),(R Z332 u87 87)⟩,⟨Z1130,Z5011,Z1130,Z1130⟩,⟨(R u57 Z2086 57),(R Z5827 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R Z6866 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4251 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),(R (R Z5287 u87 87) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2437 112),Z6150,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3098,Z7048,Z3098,Z3098⟩⟩,⟨⟨Z736,(R (R Z4466 u32 32) u96 96),Z736,Z736⟩,⟨Z1569,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z1569,Z1569⟩,⟨Z2663,Z6425,Z2663,Z2663⟩,⟨Z3422,(R Z7271 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3726,(R Z7478 u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R Z4911 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1940,(R Z5716 u106 106),Z1940,Z1940⟩,⟨(R u53 Z2820 53),(R Z6686 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4055 u87 87),(R Z7694 u47 47),(R u68 Z367 68)⟩,⟨Z1192,(R (R (R Z5060 u32 32) u87 87) u96 96),Z1192,Z1192⟩,⟨(R Z2215 u47 47),Z5958,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2946,(R Z6916 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z595,(R Z4382 u106 106),Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5349 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6232 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7115 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z758,(R Z4510 u102 102),Z758,Z758⟩,⟨Z1712,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1712,Z1712⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3489,(R Z7329 u47 47),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7389 u47 47),(R u65 Z21 65)⟩,⟨Z879,Z4607,Z879,Z879⟩,⟨Z1797,(R (R Z5638 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z6538,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R (R Z7565 u47 47) u64 64),(R u1 Z186 1)⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨Z2012,(R (R Z5764 u106 106) u109 109),Z2012,Z2012⟩,⟨Z2894,(R Z6763 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z430 65),Z4126,(R Z7779 u47 47),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5199 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z6964,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,Z5408,Z1472,Z1472⟩,⟨Z2581,Z6322,Z2581,Z2581⟩,⟨(R u112 Z3307 112),(R Z7187 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,Z7421,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,Z4676,Z915,Z915⟩,⟨(R u4 Z1831 4),(R Z5654 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6577,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3833,(R Z7617 u64 64),(R Z277 u102 102)⟩,⟨Z1117,(R Z4993 u102 102),Z1117,Z1117⟩,⟨Z2053,(R Z5790 u109 109),Z2053,Z2053⟩,⟨Z2911,Z6820,Z2911,Z2911⟩⟩,⟨⟨(R u91 Z525 91),(R Z4219 u87 87),Z7821,(R u91 Z525 91)⟩,⟨Z1329,(R (R (R Z5250 u87 87) u102 102) u109 109),Z1329,Z1329⟩,⟨(R u112 Z2287 112),(R Z6098 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3073 u64 64),(R Z7019 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4452 u32 32) u96 96),Z708,Z708⟩,⟨Z1509,(R Z5531 u102 102),Z1509,Z1509⟩,⟨Z2613,Z6378,Z2613,Z2613⟩,⟨Z3376,Z7232,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,Z7455,(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R Z4714 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,(R Z5693 u102 102),Z1865,Z1865⟩,⟨(R u53 Z2763 53),(R Z6644 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7665,(R u4 Z339 4)⟩,⟨Z1135,(R Z5021 u109 109),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R (R Z5835 u109 109) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z6875 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4263 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1381 91),(R (R Z5305 u87 87) u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2447,(R Z6168 u64 64),Z2447,Z2447⟩,⟨Z3102,Z7068,Z3102,Z3102⟩⟩,⟨⟨Z743,(R (R Z4474 u102 102) u106 106),Z743,Z743⟩,⟨Z1595,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1595,Z1595⟩,⟨Z2668,(R Z6438 u47 47),Z2668,Z2668⟩,⟨Z3428,(R Z7280 u47 47),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R (R Z7487 u47 47) u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4925 u87 87) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z5721,Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4070 u32 32) u96 96),(R Z7715 u47 47),(R u68 Z378 68)⟩,⟨Z1224,(R (R Z5102 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u57 Z2950 57),Z6926,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4392 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1422 91),(R (R Z5361 u102 102) u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2497 112),Z6258,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3211,(R Z7127 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4536,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1734,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨Z2703,(R Z6484 u47 47),Z2703,Z2703⟩,⟨Z3498,(R Z7340 u47 47),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7397 u64 64),(R u65 Z25 65)⟩,⟨Z888,Z4619,Z888,Z888⟩,⟨Z1805,(R (R Z5642 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6545,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3799,Z7572,(R u65 Z212 65)⟩,⟨Z1098,(R (R Z4980 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2022,(R Z5774 u106 106),Z2022,Z2022⟩,⟨Z2898,(R Z6776 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R Z461 u14 14),(R Z4142 u102 102),(R Z7788 u47 47),(R Z461 u14 14)⟩,⟨Z1302,(R Z5231 u87 87),Z1302,Z1302⟩,⟨Z2256,Z6050,Z2256,Z2256⟩,⟨(R u121 Z3028 121),Z6976,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4435 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1476,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1476,Z1476⟩,⟨Z2599,(R Z6340 u47 47),Z2599,Z2599⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,Z7429,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u27 27),Z4684,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R Z6592 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z302,Z3854,Z7637,Z302⟩,⟨Z1121,(R (R Z5000 u102 102) u126 126),Z1121,Z1121⟩,⟨Z2062,(R Z5795 u109 109),Z2062,Z2062⟩,⟨(R u57 Z2918 57),Z6833,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,(R (R Z4224 u87 87) u109 109),(R (R Z7831 u47 47) u64 64),Z532⟩,⟨Z1337,(R (R Z5260 u87 87) u109 109),Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u47 47),Z6118,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3087,(R Z7026 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z716,(R (R Z4456 u32 32) u96 96),Z716,Z716⟩,⟨Z1531,(R (R Z5564 u109 109) u126 126),Z1531,Z1531⟩,⟨Z2639,(R Z6398 u64 64),Z2639,Z2639⟩,⟨Z3388,(R Z7247 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3710,Z7462,(R u4 Z149 4)⟩,⟨(R u4 Z987 4),Z4728,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5699 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z6662 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7673,(R u4 Z346 4)⟩,⟨Z1146,(R Z5030 u109 109),Z1146,Z1146⟩,⟨(R Z2157 u46 46),(R Z5855 u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),(R Z6900 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u110 Z2483 110) 112),Z6186,(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7076,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z748,(R (R Z4484 u102 102) u109 109),Z748,Z748⟩,⟨(R u1 Z1663 1),(R (R Z5599 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z6450,Z2677,Z2677⟩,⟨Z3462,(R Z7292 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,Z7503,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4933 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z5729 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z6716,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4080,(R Z7740 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5118 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2224,Z5989,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z6936,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4416 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1430 91),(R (R Z5374 u106 106) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2505 112),(R Z6284 u47 47),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7144 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4558 u106 106) u109 109),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5619 u32 32) u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2709,(R Z6491 u64 64),Z2709,Z2709⟩,⟨Z3530,(R Z7359 u47 47),Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31831 ok31831)
