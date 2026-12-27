import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s28621 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244315) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1008919572671741980) (lf 1368103) (lf 1368103)) (node (lf 516145) (lf 8265105228598277226574) (lf 516145) (lf 516145)) (node (lf 68725718491165) (lf 6936804515414115024916) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 2885804043) (lf 3178833) (lf 2885804043) (lf 2885804043)) (node (lf 130304812916909) (lf 9371954890327439704108) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 9372063002007264231514) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 6936768489915630878746) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 94566925828124) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 918833287546896436) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192781) (lf 8559964867118130970636) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 7674638258362913259556) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236565) (lf 136348502524016) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 918836586081779770) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14430036119) (lf 5903651735997144842254) (lf 14430036119) (lf 14430036119)) (lf 2072701))) (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 1035951066443415580) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 1144027563506401358) (lf 14161584323) (lf 14161584323)) (node (lf 1843407) (lf 8560280123490093989908) (lf 1843407) (lf 1843407))) (node (node (lf 112709673787531) (lf 3342681) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 9371765740242601426990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9372081023002843512934) (lf 1679437) (lf 1679437)) (node (lf 16712016041) (lf 7969840201240773361690) (lf 16712016041) (lf 16712016041))) (node (node (lf 117110136283283) (lf 139647037456412) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 8265123228703135580212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 7231844329804901122060) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 8117423167627042734118) (lf 1007733) (lf 1007733))) (node (node (lf 33537050976269) (lf 837764092583575580) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 8486511182484352008250) (lf 8389107765) (lf 8389107765)) (node (lf 136903762043081) (lf 8117414147233648443406) (lf 136903762043081) (lf 136903762043081)) (lf 8523751521))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 9297942734051098345516) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 9371954912317672259668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321745) (lf 7674593214670058078230) (lf 6510321745) (lf 6510321745))) (node (node (lf 113811198713999) (lf 3309929) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703085) (lf 9371873826633658515502) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301325) (lf 846773495223779376) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 6789194540624220913696) (lf 1941707) (lf 1941707))) (node (node (lf 12282159251) (lf 1144013269854748677) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 9372062981116543303732) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076821) (lf 7305703363693911605260) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 7305766433879904206896) (lf 8121131093) (lf 8121131093))) (node (node (lf 12819062927) (lf 1035923578652311580) (lf 12819062927) (lf 12819062927)) (node (lf 1135011022429913260) (lf 9298086866831360507980) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12765696388745191374922) (lf 6789095454835348815892) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3514795))) (node (node (node (lf 1384583) (lf 3227973) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 8265069181109560524844) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 9371981935014948159574) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 8560226081394077073430) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9731956877) (lf 3539315) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 9371954891426951331886) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 6051198665889813790732) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 8117414157129253093408) (lf 1941709) (lf 1941709))) (node (node (lf 14563877015) (lf 1144034160575987717) (lf 14563877015) (lf 14563877015)) (node (lf 9150418326558640242840) (lf 9371909859828724056118) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510330671253) (lf 7969849200743446724620) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440164409) (lf 7010609525898806263864) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013838499) (lf 1035927976698888220) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 53332555816989) (lf 8560009907512451268628) (lf 53332555816989) (lf 53332555816989)) (lf 3244303)))) (node (node (node (node (lf 548875) (lf 3490077) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1008922871206674460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4094042145) (lf 8265123242996786741326) (lf 4094042145) (lf 4094042145)) (node (lf 139103053766861) (lf 7010609506107596963860) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 13624254603) (lf 3342673) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1135001672419770412) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 9298194964217533874272) (lf 5302231115) (lf 5302231115)) (node (lf 130857454854310) (lf 7674638252865355120666) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 10403111059) (lf 98964972404764) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 8265069185507607035956) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 6936669403027247153164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 7674737337554715590692) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944730714125) (lf 139646903238768) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 9298086856935755857978) (lf 4094124085) (lf 4094124085)) (node (lf 48934106603593) (lf 7010483402019495477262) (lf 48934106603593) (lf 48934106603593)) (lf 139105000063164))) (node (node (node (lf 1597603) (lf 3506477) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 1144037459110920220) (lf 7046766629) (lf 7046766629)) (node (lf 945866985711370435) (lf 8265105231896812109908) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114554575) (lf 7674539171474529533974) (lf 17114554575) (lf 17114554575))) (node (node (lf 918813498284261508) (lf 3473755) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 7600977388355065577518) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 9372081032898448162936) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 7674737332057157451802) (lf 892971) (lf 892971))) (node (node (lf 954862087049461892) (lf 981879285692973100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 9371927873127721943092) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151171) (lf 8117288045344570212364) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 6936804530807277813808) (lf 974947) (lf 974947))) (node (node (lf 85837127663781805736280084) (lf 94565516541980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 9371954898024021098554) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709622493337) (lf 7674737325460087685134) (lf 123709622493337) (lf 123709622493337)) (lf 8389599329))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 810742498443296812) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 1144030862041284692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 7674638250666331865110) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 9371900848231422787630) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854109071898132676) (lf 1130517868296405052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 7305703374689027883040) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 8264979114614571089974) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632900) (lf 8560081960708442816524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 8560145030894435418160) (lf 7852433461) (lf 7852433461))) (node (node (lf 1564823) (lf 1144009971319816220) (lf 1564823) (lf 1564823)) (node (lf 4228341807) (lf 8265096220299510841420) (lf 4228341807) (lf 4228341807)) (node (lf 12765696388194831515674) (lf 7969687075554907602964) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529))) (node (node (node (lf 1384581) (lf 3227975) (lf 1384581) (lf 1384581)) (node (lf 59926403915789) (lf 8043735273822407524396) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286981) (lf 9372062999808240975958) (lf 5973286981) (lf 5973286981)) (node (lf 15906709669) (lf 6936696432321592819738) (lf 15906709669) (lf 15906709669))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9372062977818008420398) (lf 12550824099) (lf 12550824099)) (node (lf 131405666967695) (lf 7010429357724455305228) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 7969849211738563002400) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458905) (lf 123152819290119) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115755) (lf 1008906379606097974) (lf 34638576115755) (lf 34638576115755)) (node (lf 990909030104334484) (lf 7969885229540465754124) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712007896) (lf 7969849224932702535736) (lf 16712007896) (lf 16712007896))) (node (node (lf 1351717) (lf 981886979388424220) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 9298167931624653324364) (lf 140200551833775) (lf 140200551833775)) (node (lf 68725718605901) (lf 8117306064141126238228) (lf 68725718605901) (lf 68725718605901)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1008923970718318620) (lf 127005875364007) (lf 127005875364007)) (node (lf 466993) (lf 9371927887421373104206) (lf 466993) (lf 466993)) (node (lf 139103053717709) (lf 8560136008302017871892) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13624369291) (lf 3539285) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 8043591159733843034158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 1144037459111051360) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 6936804518712649908250) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 113258757996572) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 8043735278220454035508) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709085556937) (lf 8117261023746805940236) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 7010555472807673069606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51129237069837) (lf 1144050653250650117) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 8265105217603160948794) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584173080) (lf 7969732108252646506510) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 14093884496544902529086))) (node (node (node (lf 303109) (lf 3522863) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 138546787516444) (lf 11879653543) (lf 11879653543)) (node (lf 11953832472922519257092) (lf 8265123246295321624660) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1761487) (lf 7010483406417541988374) (lf 1761487) (lf 1761487))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 918829989012013102) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 792710508485935116) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 8560280126788628873242) (lf 909355) (lf 909355))) (node (node (lf 10256632912558071889926) (lf 1135001673023848492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 9298167918430513791028) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 6789149493632830849036) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 7010609521500759752752) (lf 811059) (lf 811059))) (node (node (lf 1319067) (lf 819750793317302300) (lf 1319067) (lf 1319067)) (node (lf 103916399665325) (lf 1135009369001164858) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904298930329) (lf 6493929535256949604372) (lf 136904298930329) (lf 136904298930329)) (lf 1024097))) (node (node (node (lf 335889) (lf 3506491) (lf 335889) (lf 335889)) (node (lf 3959775243) (lf 9371765739143089799212) (lf 3959775243) (lf 3959775243)) (node (lf 127007486173379) (lf 981902374027870294) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101305049) (lf 8117414151631694954518) (lf 15101305049) (lf 15101305049))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 9371909855430677545006) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707854107422429315212) (lf 5903597691702104670220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 8560081971703559094304) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 1135020364721520718) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297269) (lf 918834387058524214) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510599237843) (lf 7674674273965792755724) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 8560172052492199690288) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830173) (lf 98963563118620) (lf 6509830173) (lf 6509830173)) (node (lf 8523341871) (lf 9371900864724097204300) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 6789122476433113088020) (lf 121510733439131) (lf 121510733439131)) (lf 3326217))) (node (node (node (lf 1384601) (lf 3440973) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 9371909854331165917228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 9150593986731289870426) (lf 7047159881) (lf 7047159881)) (node (lf 15570862244) (lf 7674566195271317061658) (lf 15570862244) (lf 15570862244))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 9371765743541136310324) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 8117234002149041668108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 7969885240535582031904) (lf 7584211023) (lf 7584211023))) (node (node (lf 32437539397651) (lf 1135030259721961477) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178115550791936065562) (lf 9371981917422762115126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12618104419557713788998) (lf 5903624714399380570126) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024123) (lf 7674701321951836094524) (lf 1024123) (lf 1024123))) (node (node (lf 10773132748219717271556) (lf 1144016568389681180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4228358201) (lf 1144026463994773580) (lf 4228358201) (lf 4228358201)) (node (lf 68725987057749) (lf 6936768486617095995412) (lf 68725987057749) (lf 68725987057749)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1035947767908483100) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1597507) (lf 9298167932724164952142) (lf 1597507) (lf 1597507)) (node (lf 17114603739) (lf 8117423157731438084116) (lf 17114603739) (lf 17114603739))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 6863008546213539004462) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893198019) (lf 1117019159479058534) (lf 13893198019) (lf 13893198019)) (node (lf 16712016103) (lf 7674674281662374150170) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 8926396444) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 6493974566855176880140) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129454063665) (lf 7674674288259443916838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129505521685) (lf 1144052852877934716) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860077) (lf 8265123232001670463546) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509781) (lf 7010555459613533536270) (lf 123709622509781) (lf 123709622509781)) (lf 8523849825))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 7527055302971760164908) (lf 12416524453) (lf 12416524453)) (node (lf 13758931139) (lf 9371927890719907987540) (lf 13758931139) (lf 13758931139)) (node (lf 1843297) (lf 7969714098252183502870) (lf 1843297) (lf 1843297))) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450033) (lf 8043708253324154880046) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 1130506870898262042) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 8117306070738196004896) (lf 614443) (lf 614443))) (node (node (lf 10268893331) (lf 1135002772535476270) (lf 10268893331) (lf 10268893331)) (node (lf 855785096552431766) (lf 9371981916323250487348) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698569875) (lf 6789194529629104635916) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7969840213335401267248) (lf 2056371) (lf 2056371))) (node (node (lf 1319055) (lf 954858784151683100) (lf 1319055) (lf 1319055)) (node (lf 103916332548268) (lf 7896134317226884448332) (lf 103916332548268) (lf 103916332548268)) (node (lf 9150562459341049888920) (lf 7969669061156398088212) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 925793))) (node (node (node (lf 598057) (lf 3547567) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 9371783753541599313964) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1008923971792142422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272225) (lf 7674728322658879438870) (lf 15101272225) (lf 15101272225))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8486511175887282241582) (lf 3959873587) (lf 3959873587)) (node (lf 12322920481182758551622) (lf 7674485122781442850828) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501005) (lf 8117396142730743578656) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972959257) (lf 1144030862645379156) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 954863184077553718) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510330785941) (lf 7969840193544191967244) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798679) (lf 7969930285327948841008) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 927841584031383580) (lf 15100813457) (lf 15100813457)) (node (lf 69823216672815) (lf 8265123241897275113548) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 7305631310497920057364) (lf 1810525) (lf 1810525)) (lf 3260685))) (node (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 9371981937213971415130) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 7674584209669826576410) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 9371783757939645825076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523155985) (lf 6789077436038792790028) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 8117540257918819696672) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 1144037459110920199) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9372062982216054931510) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384967) (lf 7674512145478718750734) (lf 14564384967) (lf 14564384967)) (node (lf 2072827) (lf 8117504244514963456060) (lf 2072827) (lf 2072827))) (node (node (lf 11611218085) (lf 1035940071326973980) (lf 11611218085) (lf 11611218085)) (node (lf 4228325425) (lf 8043735292514105196622) (lf 4228325425) (lf 4228325425)) (node (lf 68725987057693) (lf 7674638249566820237332) (lf 68725987057693) (lf 68725987057693)) (lf 3277079))))) (node (node (node (node (node (lf 548871) (lf 3375389) (lf 548871) (lf 548871)) (node (lf 56628540153895) (lf 113257214492700) (lf 56628540153895) (lf 56628540153895)) (node (lf 516129) (lf 963883577471844430) (lf 516129) (lf 516129)) (node (lf 139103322218715) (lf 7231952420594004721684) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 1035922479812231212) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 9372081016405773746266) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 7010555466210603302938) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 94567060045852) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 9371864822732938641460) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418129) (lf 5903651734897633214476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 8560081973902582349860) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236557) (lf 138547391594608) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 9371864826031473524794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 972895731106496662) (lf 6493947546356924235790) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852565098911132447113276))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 123152819290140) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 9372062995410194464846) (lf 13624729795) (lf 13624729795)) (node (lf 2089185) (lf 5903651740395191353366) (lf 2089185) (lf 2089185))) (node (node (lf 112711552835723) (lf 3359067) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155307) (lf 8264979110216524578862) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140421) (lf 1135043453861691504) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 8117414153830718210074) (lf 893027) (lf 893027))) (node (node (lf 117110136316053) (lf 783720902222528556) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 8486484157588052852788) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 7305631306099873546252) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 7674737338654227218470) (lf 958563) (lf 958563))) (node (node (lf 51129237020685) (lf 927836086473162780) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 1008908578629353530) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043033) (lf 7674701296663068655630) (lf 136903762043033) (lf 136903762043033)) (lf 1040497))) (node (node (node (lf 581639) (lf 3522871) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9371729710346070769708) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9371981933915436531796) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 6936768487716607623190) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11745222795) (lf 3359083) (lf 11745222795) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 7896161322331974303790) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130306155323533) (lf 1130506872374657072) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 6936768493214165762080) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 1144013270459334708) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 9372080995515052818484) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972254741) (lf 7674638245168773726220) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 7674701315354766327856) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269903) (lf 95665028186140) (lf 1269903) (lf 1269903)) (node (lf 138551150149804) (lf 9371873843126332932172) (lf 138551150149804) (lf 138551150149804)) (node (lf 12765696388745191374874) (lf 6936669407425293664276) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3260741) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 927836088755142700) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 1117010363386036310) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 6051252716781923729434) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 12550856883) (lf 1116988373153480750) (lf 12550856883) (lf 12550856883)) (node (lf 114912858267791) (lf 6493920523659648335884) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941677) (lf 7231979448788838760480) (lf 1941677) (lf 1941677))) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628641944) (lf 8265123229802647207990) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 990910679573217476) (lf 8117423153333391573004) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121032793) (lf 7674692312553558081592) (lf 8121032793) (lf 8121032793))) (node (node (lf 11476983971) (lf 100063074762780) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 8486511192379956658252) (lf 140200551866543) (lf 140200551866543)) (node (lf 51133398294605) (lf 7231862348601457147924) (lf 51133398294605) (lf 51133398294605)) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 116555749425180) (lf 100617059360931) (lf 100617059360931)) (node (lf 499761) (lf 981897975981359182) (lf 499761) (lf 499761)) (node (lf 123709890928845) (lf 7674692292762348781588) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1144008871808729132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996995) (lf 9371981940512506298464) (lf 5167996995) (lf 5167996995)) (node (lf 127558852591782) (lf 7969786158045244817434) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 12013723795) (lf 98965106622492) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 927840486801653812) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 7010456379322219577356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 7969885242734605287460) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 139646433361927) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 9371873833230728282170) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882133) (lf 7674566188674247294990) (lf 66526426882133) (lf 66526426882133)) (lf 139104999932092))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 126451354222620) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 963886876006727764) (lf 1613893) (lf 1613893)) (node (lf 1794255) (lf 8559982887014198624278) (lf 1794255) (lf 1794255))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7822338317239982850094) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 666609717308719116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 7969930273233320935450) (lf 909411) (lf 909411))) (node (node (lf 954862087250813060) (lf 1008900883457245228) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957927) (lf 8486511179185817124916) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 8560009903114404757516) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 7010591507102250238000) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736280076) (lf 1135001672419213340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 1035930176393625658) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762026697) (lf 7969930266636251168782) (lf 136903762026697) (lf 136903762026697)) (lf 1024121))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 9371756731943835041836) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 9372062998708729348180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288929) (lf 7969786155846221561878) (lf 6510288929) (lf 6510288929))) (node (node (lf 1187857) (lf 3506539) (lf 1187857) (lf 1187857)) (node (lf 97318457409704) (lf 8043744282121173909550) (lf 97318457409704) (lf 97318457409704)) (node (lf 8117504253868195217548) (lf 1130522266342981692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 7674638256163890004000) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 1144016568994218042) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 837769593765707830) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632852) (lf 6936804511016068513804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 7674728336952530599984) (lf 8523817079) (lf 8523817079))) (node (node (lf 1564815) (lf 837768490630152220) (lf 1564815) (lf 1564815)) (node (lf 8523341883) (lf 954875278705459276) (lf 8523341883) (lf 8523341883)) (node (lf 14832853203) (lf 8117261028144852451348) (lf 14832853203) (lf 14832853203)) (lf 3227913))) (node (node (node (lf 1253521) (lf 3260743) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 954857686519414828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 15637979301) (lf 7010483408616565243930) (lf 15637979301) (lf 15637979301))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 8117423164328507850784) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 123154362925152) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 9150593966940080570422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990910679573102740) (lf 7969930265536739541004) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712007864) (lf 8117423177522647384120) (lf 16712007864) (lf 16712007864))) (node (node (lf 29140078370853) (lf 1008908577555300380) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9371954907919625748556) (lf 17114325175) (lf 17114325175)) (node (lf 51133398229021) (lf 6494001592850987663380) (lf 51133398229021) (lf 51133398229021)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 117655261069340) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 466977) (lf 8486511193479468286030) (lf 466977) (lf 466977)) (node (lf 1008927827197329612) (lf 7305766418486741418004) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 8486313017503677579310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 9298276029010826690656) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 7010591495007622332442) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7748434236364146507923) (lf 117656804573212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 8486457135990288580660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085556881) (lf 8559982881516640485388) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194641) (lf 7674638259462424887334) (lf 7584194641) (lf 7584194641))) (node (node (lf 51131384569883) (lf 1144050653720461432) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 963872582355566650) (lf 33539064504349) (lf 33539064504349)) (node (lf 103972048106303450790821912) (lf 6936723447322287325198) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17114718399))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 139646433361948) (lf 12416524455) (lf 12416524455)) (node (lf 11953868501719538221060) (lf 981901274516242516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2089175) (lf 7231844335302459260950) (lf 2089175) (lf 2089175))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 9371864819434403758126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 792714904921833492) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 6493992592248802672672) (lf 811083) (lf 811083))) (node (node (lf 10256777027746147745798) (lf 1144008872278605868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855785096552530086) (lf 9371954894725486215220) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14430134467) (lf 7305658327697637818380) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7231970450385677025328) (lf 679987) (lf 679987))) (node (node (lf 10805764239) (lf 837765192095219740) (lf 10805764239) (lf 10805764239)) (node (lf 139100906021045) (lf 1144016568390123578) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150593986187843240136) (lf 6789077440436839301140) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 8121098337))) (node (node (node (lf 598033) (lf 3522875) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 8264979109117012951084) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 9150566962934502342742) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101305041) (lf 7674701301061115166742) (lf 15101305041) (lf 15101305041))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8265123225404600696878) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 6493893502061884063756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 6936804522011184791584) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 1008922873824018516) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297257) (lf 8265069186607118663734) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311307530437) (lf 8117396131735627300876) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 7674737344151785357360) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830161) (lf 1135006070465789980) (lf 6509830161) (lf 6509830161)) (node (lf 34638576148527) (lf 8265105227498765598796) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569883) (lf 6936696429023057936404) (lf 14698569883) (lf 14698569883)) (lf 3178765))) (node (node (node (lf 1646745) (lf 3457357) (lf 1646745) (lf 1646745)) (node (lf 103915728511147) (lf 8265123224305089069100) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 9298167939321234718810) (lf 13490512069) (lf 13490512069)) (node (lf 15839297700) (lf 7969714100451206758426) (lf 15839297700) (lf 15839297700))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 7600896326860307644468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 7969930276531855818784) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738724379) (lf 1135030260326170720) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 1116992771199991862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12618104419557713788950) (lf 6493920524759159963662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 7969849227131725791292) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 927853678659469340) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358193) (lf 9372062994310682837068) (lf 4228358193) (lf 4228358193)) (node (lf 53332555767837) (lf 7010555462912068419604) (lf 53332555767837) (lf 53332555767837)) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 119854284357660) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 9371954909019137376334) (lf 4765294659) (lf 4765294659)) (node (lf 1843419) (lf 7969930269934786052116) (lf 1843419) (lf 1843419))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 7600878309163263246382) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698537163) (lf 1135033558256975974) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915977) (lf 8117396139432208695322) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83417800140907063963435012) (lf 9060614172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796951) (lf 963869283820683316) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008921229322190992) (lf 6789122472035066576908) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7583965233) (lf 8117414160427787976742) (lf 7583965233) (lf 7583965233))) (node (node (lf 33537319477261) (lf 783720896249823260) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 981886980865081402) (lf 68723570860061) (lf 68723570860061)) (node (lf 136903762043093) (lf 7674638246268285353998) (lf 136903762043093) (lf 136903762043093)) (lf 1040509))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 8043564137036567134252) (lf 15637749925) (lf 15637749925)) (node (lf 14295802051) (lf 1008922872280514644) (lf 14295802051) (lf 14295802051)) (node (lf 53332555800657) (lf 8560009908611962896406) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9731956875) (lf 3457383) (lf 9731956875) (lf 9731956875)) (node (lf 3288719405) (lf 8265069182209072152622) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 936836690067718176) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 6494001599448057430048) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 1008905281637974068) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 1116991671688364084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8043744303020015894674) (lf 6936768482219049484300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 8117414165925346115632) (lf 1728691) (lf 1728691))) (node (node (lf 1564833) (lf 963865983540641820) (lf 1564833) (lf 1564833)) (node (lf 1135011022429913260) (lf 8043708269816829296716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9150593986187843141784) (lf 8559964871516177481748) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260675))) (node (node (node (lf 79791760605869320014184452) (lf 3424579) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 8265060173910305767468) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489772093574) (lf 9150593984532266614870) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101206689) (lf 7674737329858134196246) (lf 15101206689) (lf 15101206689))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1008901981559586862) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551566) (lf 7969633027961332547596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389500973) (lf 7010609512704666730528) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 117656670568534) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 9371900852629469298742) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510599237829) (lf 8117414146134136815628) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 8117504237917893689392) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108083344) (lf 963870381587218460) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911309487) (lf 981896876469731404) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555817045) (lf 7674566191972782178324) (lf 53332555817045) (lf 53332555817045)) (lf 3326221))) (node (node (node (lf 1006739467) (lf 3408207) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 1008900882047959084) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 1117012562409291866) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 7969732114849716273178) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 7600977391653600460852) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434569) (lf 7305586270103599759372) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 8560280130087163756576) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111115) (lf 1144037459715145824) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 9372080996614564446262) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384919) (lf 7969660050658608447502) (lf 14564384919) (lf 14564384919)) (node (lf 2089211) (lf 7969930293024530235454) (lf 2089211) (lf 2089211))) (node (node (lf 12148088997) (lf 112157702848540) (lf 12148088997) (lf 12148088997)) (node (lf 4228325409) (lf 954876378217087054) (lf 4228325409) (lf 4228325409)) (node (lf 68725718556749) (lf 7969786154746709934100) (lf 68725718556749) (lf 68725718556749)) (lf 3293463))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1144027563506122780) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094107697) (lf 9150548944137946316878) (lf 4094107697) (lf 4094107697)) (node (lf 121510733455565) (lf 7305739396888977145876) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 10403029131) (lf 3244369) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 1035951067114553440) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 7231916395095520575514) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 95666437472284) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7896134304032744914996) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553310987325458780586000) (lf 6493947545257412608012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 8117414159328276348964) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477275) (lf 138547525812336) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227823600260169882) (lf 8265069188806141919290) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 6789095451536813932558) (lf 1777753) (lf 1777753)) (lf 139104127525053))) (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1117015860944044060) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 9372081009808703979598) (lf 14161600707) (lf 14161600707)) (node (lf 14698602703) (lf 6493947550754970746902) (lf 14698602703) (lf 14698602703))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 837765195719196718) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 1144050653250650224) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 7674701303260138422298) (lf 1007725) (lf 1007725))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 981883682330198068) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 7674566187574735667212) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7969930279830390702118) (lf 958547) (lf 958547))) (node (node (lf 51131384569877) (lf 963864884028997660) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107757) (lf 9150593969139103825978) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493385) (lf 7969849201842958352398) (lf 123709622493385) (lf 123709622493385)) (lf 1040481))) (node (node (node (lf 1171591) (lf 3277113) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 6862999537914772619308) (lf 3154485291) (lf 3154485291)) (node (lf 47834057990211) (lf 1117009263874408532) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510321697) (lf 7010555464011580047382) (lf 6510321697) (lf 6510321697))) (node (node (lf 113811198697611) (lf 3391851) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526761) (lf 8043735274921919152174) (lf 97318524526761) (lf 97318524526761)) (node (lf 121509793800333) (lf 855780692867924016) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 7010555469509138186272) (lf 1958091) (lf 1958091))) (node (node (lf 14429905047) (lf 1135007170581987382) (lf 14429905047) (lf 14429905047)) (node (lf 3825655849) (lf 7822257256844736544822) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610133) (lf 7969786150348663422988) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 7969849220534656024624) (lf 8389566549) (lf 8389566549))) (node (node (lf 1564827) (lf 1116988373152940060) (lf 1564827) (lf 1564827)) (node (lf 1564735) (lf 7896161338824648720460) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191309338) (lf 7010456383720266088468) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3383707))) (node (node (node (lf 1187973) (lf 3342661) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 9371873825534146887724) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 1135024762163953750) (lf 7047028807) (lf 7047028807)) (node (lf 1013430876934635680) (lf 6493974574551758274586) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 1135002771931398190) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 6789068428839538032652) (lf 16040730831) (lf 16040730831)) (node (lf 16980484301) (lf 7305766425083811184672) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 123152819290117) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424494424216) (lf 981884781841825846) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 990910679573217428) (lf 8560145011103226118156) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 66527500640313) (lf 8117414170323392626744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013854883) (lf 1144014369366392860) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 1008918474234003532) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605909) (lf 7674584206371291693076) (lf 68725718605909) (lf 68725718605909)) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 1135023662652096540) (lf 127005338427555) (lf 127005338427555)) (node (lf 499745) (lf 9150566958536455831630) (lf 499745) (lf 499745)) (node (lf 139103322218709) (lf 7969840197942238478356) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 9372062976718496792620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 1117015860944175200) (lf 6107537483) (lf 6107537483)) (node (lf 130857387475110) (lf 8117360110635189665818) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14161207443) (lf 100064618266652) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 9371873829932193398836) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858316945) (lf 7674539165976971395084) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712428351662) (lf 7969930278730879074340) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069845) (lf 139647037456496) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 954865383100809274) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769429) (lf 7969714093854136991758) (lf 66526963769429) (lf 66526963769429)) (lf 1139548160517701820))) (node (node (node (lf 106501) (lf 3408175) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1144040757645852700) (lf 7046897705) (lf 7046897705)) (node (lf 46734412128323) (lf 9150548947436481200212) (lf 46734412128323) (lf 46734412128323)) (node (lf 2089179) (lf 6493974572352735019030) (lf 2089179) (lf 2089179))) (node (node (lf 918828891447050372) (lf 3539291) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 8043699246124900122670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 720652912837263372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007727) (lf 8117504225823265783834) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 94567060602924) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1008905280094470196) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 7969732107153134878732) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7674674293757002055728) (lf 974899) (lf 974899))) (node (node (lf 85837127663780156267462668) (lf 1144008871808172060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 9371981919621785370682) (lf 68723570810909) (lf 68723570810909)) (node (lf 136903762026649) (lf 8117504219226196017166) (lf 136903762026649) (lf 136903762026649)) (lf 8389533793))) (node (node (node (lf 335877) (lf 3440955) (lf 335877) (lf 335877)) (node (lf 3959808043) (lf 8264961094718503436332) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 9372081013107238862932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 8560081966206000955414) (lf 6510223393) (lf 6510223393))) (node (node (lf 1140973581) (lf 3539307) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 8265105211006091182126) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707800064226900869260) (lf 972891875365814352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 7969786161343779700768) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 112159112429644) (lf 3825410071) (lf 3825410071)) (node (lf 94300641405253634983526424) (lf 9371783759039157452854) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974708232082422267924) (lf 7010591487311040937996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 7969876242132420296752) (lf 8121147495) (lf 8121147495))) (node (node (lf 855771900466610318) (lf 954862082686615580) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228309039) (lf 9150539935839179931724) (lf 4228309039) (lf 4228309039)) (node (lf 14832853195) (lf 8559982885914686996500) (lf 14832853195) (lf 14832853195)) (lf 3260681))) (node (node (node (lf 1384593) (lf 3342663) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 9371900847131911159852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 8486511200076538052698) (lf 5973352521) (lf 5973352521)) (node (lf 15839592644) (lf 7231844337501482516506) (lf 15839592644) (lf 15839592644))) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 8264961099116549947444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13893165199) (lf 7674512144379207122956) (lf 13893165199) (lf 13893165199)) (node (lf 7584211047) (lf 7674728328156437577760) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 1117015861816655968) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 9298167919530025418806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 8117504218126684389388) (lf 1761367) (lf 1761367)) (node (lf 16711876792) (lf 8560145035292481929272) (lf 16711876792) (lf 16711876792))) (node (node (lf 88253503491431971867082756) (lf 102262098051100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 1117004865827897420) (lf 17114325167) (lf 17114325167)) (node (lf 68725718605853) (lf 7674593213570546450452) (lf 68725718605853) (lf 68725718605853)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1144031961552699420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 401441) (lf 1008919573745631310) (lf 401441) (lf 401441)) (node (lf 1135030266232520916) (lf 7674701299961603538964) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 810743597954924590) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 9372063005305799114848) (lf 14698520779) (lf 14698520779)) (node (lf 13282196222757367775272) (lf 7231952423892539605018) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1220629) (lf 123154362794012) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 9150539922645040398388) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229322191048) (lf 6051252709085342334988) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584161873) (lf 7969786164642314584102) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143888187405) (lf 1144052852273938437) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 9298122885732774887482) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297584074776) (lf 8117315068041846112270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204511707326))) (node (node (node (lf 1155205) (lf 3375413) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 1144050653250650140) (lf 15637749927) (lf 15637749927)) (node (lf 11953868503918762827780) (lf 9150566961834990714964) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2089167) (lf 7305631311597431685142) (lf 2089167) (lf 2089167))) (node (node (lf 9961593089371192508422) (lf 3359079) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 7822347324439237607470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 846758100450377748) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 7010501426313609642016) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 95666438012974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855785096552530070) (lf 1035926877858742324) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14430134419) (lf 7674593209172499939340) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7305757426680649449520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319063) (lf 918829986595848220) (lf 1319063) (lf 1319063)) (node (lf 139100906021037) (lf 9372062984415078187066) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265118743802991411352) (lf 7010438369321756573716) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 991345))) (node (node (node (lf 335897) (lf 3350935) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 837764096207568940) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 9371927891819419615318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101304993) (lf 7969849206241004863510) (lf 15101304993) (lf 15101304993))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 981880383795314734) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 6789041407241773760524) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 7010591498306157215776) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 1135023663256404052) (lf 5972893717) (lf 5972893717)) (node (lf 136901614297241) (lf 927841586313281590) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311307530389) (lf 7010609501709550452748) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 7969885249331675054128) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756950164750401552) (lf 1144013269854748700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 963882477960216652) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698504347) (lf 7010483405318030360596) (lf 14698504347) (lf 14698504347)) (lf 3195149))) (node (node (node (lf 1646761) (lf 3490125) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 981879284283686956) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 9371954915616207143002) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 8117288053041151606810) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 8264979113515059462196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 5903633720499123699724) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 8117504229121800667168) (lf 8523735143) (lf 8523735143))) (node (node (lf 10404368996933625331722) (lf 1135030260460388448) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105016045559987) (lf 1135007169977909302) (lf 105016045559987) (lf 105016045559987)) (node (lf 12618104419007622332438) (lf 6789068429939049660430) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 8117423179721670639676) (lf 1007707) (lf 1007707))) (node (node (lf 11611185315) (lf 981896874993221660) (lf 11611185315) (lf 11611185315)) (node (lf 4228358177) (lf 9372081008709192351820) (lf 4228358177) (lf 4228358177)) (node (lf 68725987057741) (lf 7231916391796985692180) (lf 68725987057741) (lf 68725987057741)) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1135026961187029020) (lf 2751782949) (lf 2751782949)) (node (lf 97322144410151951708749891) (lf 1117005965339525198) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843415) (lf 8117504222524730900500) (lf 1843415) (lf 1843415))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 8264961095818015064110) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 1144040757645934694) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 7010609509406131847194) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980732527781374738436) (lf 138547391594524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 9150548929844295155764) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322158224) (lf 6936696424625011425292) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 111225344864161882050265136) (lf 7674701309857208188966) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51129505521677) (lf 810742494416699420) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094074925) (lf 9298140900131284402234) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930391) (lf 7969786151448175050766) (lf 136904298930391) (lf 136904298930391)) (lf 8523817073))) (node (node (node (lf 122887) (lf 3522869) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 8264925065921484406828) (lf 12416589993) (lf 12416589993)) (node (lf 13758963909) (lf 9150593983432754987092) (lf 13758963909) (lf 13758963909)) (node (lf 6510321753) (lf 7674584207470803320854) (lf 6510321753) (lf 6510321753))) (node (node (lf 11745239183) (lf 3506535) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 8486430111093989425198) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 828759095103651888) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 7010510433512864399392) (lf 1958125) (lf 1958125))) (node (node (lf 12282175639) (lf 98964972896308) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 1135006070466281524) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 7010555458514021908492) (lf 1744981) (lf 1744981)) (node (lf 16778936498) (lf 8560136023695180660784) (lf 16778936498) (lf 16778936498))) (node (node (lf 10403111055) (lf 981880382318559260) (lf 10403111055) (lf 10403111055)) (node (lf 138551150198964) (lf 8265069198701746569292) (lf 138551150198964) (lf 138551150198964)) (node (lf 9150593986187708924056) (lf 5903651739295679725588) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3293443))) (node (node (node (lf 1187975) (lf 3178821) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 9371864818334892130348) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 7969930271034297679894) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436088337) (lf 3473779) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 9150593962542034059310) (lf 12550840499) (lf 12550840499)) (node (lf 12322920480632667160590) (lf 5682263784414951669772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 7674692299359418548256) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 1008926172358901850) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424628740264) (lf 8265105215404137693238) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 121510599237781) (lf 7305766414088694906892) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8560226095687728234544) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 981884780365135900) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 9150566957436944203852) (lf 12819325111) (lf 12819325111)) (node (lf 53332555817037) (lf 7969714097152671875092) (lf 53332555817037) (lf 53332555817037)) (lf 3162383))) (node (node (node (lf 1812045835) (lf 3440975) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 9150593961442522431532) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1135026961187209306) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 6494001596149522546714) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 8265060178308352278580) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 7674521151578461880332) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 7969741127546529169444) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 1135033558861054054) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 7600977394952135344186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441649815) (lf 5903633721598635327502) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 8117540284307098763344) (lf 2056411) (lf 2056411))) (node (node (lf 12148121765) (lf 1135019264605519900) (lf 12148121765) (lf 12148121765)) (node (lf 516153) (lf 9371900865823608832078) (lf 516153) (lf 516153)) (node (lf 51132995575837) (lf 8117360107336654782484) (lf 51132995575837) (lf 51132995575837)) (lf 3326231))))) (node (node (node (node (node (lf 286731) (lf 3473693) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 981901273039798300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094107681) (lf 9371909873022863589454) (lf 4094107681) (lf 4094107681)) (node (lf 139103053766869) (lf 7674674278363839266836) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 11476770955) (lf 3260753) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 1116987273641852972) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 9150621011627589025888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130857454854342) (lf 7305703371390492999706) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 14161191059) (lf 95666571690012) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 8043708256622689763380) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901283135817486237712) (lf 6789095450437302304780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 7969849213937586257956) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129505521691) (lf 139646433361925) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 927843785336537146) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 6493974567954688507918) (lf 53332287348821) (lf 53332287348821)) (lf 139105000063196))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 1135030259721961500) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 8043744303011894837332) (lf 14161633475) (lf 14161633475)) (node (lf 1794263) (lf 6789095455934860443670) (lf 1794263) (lf 1794263))) (node (node (lf 774698310208405636) (lf 3440987) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 9371783754641110941742) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132727140365) (lf 1144052852273938544) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 7969849208440028119066) (lf 893003) (lf 893003))) (node (node (lf 954846693886673028) (lf 954857687928700972) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 9150566944242804670516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 7969714092754625363980) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8117504232420335550502) (lf 958515) (lf 958515))) (node (node (lf 51131384569869) (lf 1035922479140667420) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 9298167921729048674362) (lf 8389107741) (lf 8389107741)) (node (lf 136904298930389) (lf 8117423154432903200782) (lf 136904298930389) (lf 136904298930389)) (lf 8389599345))) (node (node (node (lf 1237127) (lf 3309881) (lf 1237127) (lf 1237127)) (node (lf 3020251171) (lf 8264952087519248678956) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 1135023662652325972) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 7305703369191469744150) (lf 6510288977) (lf 6510288977))) (node (node (lf 13892968591) (lf 3441003) (lf 13892968591) (lf 13892968591)) (node (lf 97318524526737) (lf 954858786031042606) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960629901) (lf 855785090914435128) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 7231916398394055458848) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 1008908580172857402) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 8043618185729653817398) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 8117360102938608271372) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 8117423173124600873008) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237135) (lf 1135002771930857500) (lf 1237135) (lf 1237135)) (node (lf 4228341815) (lf 8043735291414593568844) (lf 4228341815) (lf 4228341815)) (node (lf 104576584816600607743361050) (lf 7674539170375017906196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761))) (node (node (node (lf 1253509) (lf 3162439) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1144031961552912470) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 6789122479731647971354) (lf 843875) (lf 843875))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 1144009971320356910) (lf 12282388627) (lf 12282388627)) (node (lf 14027448463) (lf 6936642381429482881036) (lf 14027448463) (lf 14027448463)) (node (lf 16980484269) (lf 7674701306558673305632) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 123154228707424) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 9371927874227233570870) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 7674737324360576057356) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136904835801273) (lf 7674701319752812838968) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 801734203301724323) (lf 918836583665713180) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819292335) (lf 9150593979034708475980) (lf 12819292335) (lf 12819292335)) (node (lf 51133398294557) (lf 7969732111551181389844) (lf 51133398294557) (lf 51133398294557)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1144030862041055260) (lf 127005875298467) (lf 127005875298467)) (node (lf 3825606689) (lf 9298140911126400680014) (lf 3825606689) (lf 3825606689)) (node (lf 139103322218701) (lf 8117414150532183326740) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107553867) (lf 1135030259722092640) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 8560081968405024210970) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 102263641554972) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 7896161325630509187124) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709085573265) (lf 7969687071156861091852) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 6936768496512700645414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537051025421) (lf 1135043454465704056) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 9371900854828492554298) (lf 8389107771) (lf 8389107771)) (node (lf 103971162662587912732344344) (lf 8560009904213916385294) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087))) (node (node (node (lf 172037) (lf 3457327) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 136347495825436) (lf 11342766245) (lf 11342766245)) (node (lf 97926090784102505085681668) (lf 9371909876321398472788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114521807) (lf 6789122477532624715798) (lf 17114521807) (lf 17114521807))) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 8265060175009817395246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 792710506875322380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 8560226083593100328986) (lf 909387) (lf 909387))) (node (node (lf 47832447000599) (lf 1116987274514333740) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 9150593965840568942644) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 6494001588452941152268) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8117396151526836600880) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736230924) (lf 810743593928343580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 1116994970223247418) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904298930377) (lf 5903633724897170210836) (lf 136904298930377) (lf 136904298930377)) (lf 1024113))) (node (node (node (lf 204817) (lf 3473723) (lf 204817) (lf 204817)) (node (lf 3959775267) (lf 819749697698054188) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821735768226848774) (lf 8265123247394833252438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944727638820388896) (lf 7674674279463350894614) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 2214731791) (lf 3285391) (lf 2214731791) (lf 2214731791)) (node (lf 97318457376912) (lf 963865985285799982) (lf 97318457376912) (lf 97318457376912)) (node (lf 8707854109071898132620) (lf 5534662810227242549260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126030764565676202) (lf 8117360113933724549152) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5972893719) (lf 1135019265209892940) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 8265060179407863906358) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726246480931749908) (lf 7305739392490930634764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 8117450194722365145136) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830105) (lf 1035926877187244060) (lf 2214830105) (lf 2214830105)) (node (lf 8523341879) (lf 9298113888429124780108) (lf 8523341879) (lf 8523341879)) (node (lf 14832853147) (lf 6493974571253223391252) (lf 14832853147) (lf 14832853147)) (lf 3293449))) (node (node (node (lf 1646737) (lf 3375437) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 963864885774172204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 1008926170815397978) (lf 7047094345) (lf 7047094345)) (node (lf 15839592612) (lf 7305631313796454940698) (lf 15839592612) (lf 15839592612))) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 819754095744565300) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 7969660049559096819724) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 7674737335355692335136) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9371954895824997842998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 8560226075896518934540) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904768684216) (lf 8117504242315940200504) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10773096719422698307588) (lf 1135009369000722460) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1144019321196298414) (lf 1135019264605814860) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555767885) (lf 6789194534027151147028) (lf 53332555767885) (lf 53332555767885)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1008926169741606940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806195463340117327904) (lf 9150593980134220103758) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1135030266232520908) (lf 7969849205141493235732) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 9371756733043346669614) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605859799080) (lf 7305739400187512029210) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 46731190542357) (lf 126452897726492) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 9371900851529957670964) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8265082710607389065360) (lf 6125039685380314759180) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584161841) (lf 8117360117232259432486) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537319477269) (lf 1144052852743716988) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 9371909862027747311674) (lf 33539064438813) (lf 33539064438813)) (node (lf 103972048137830297449857048) (lf 6936768483318561112078) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 8523849849))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1144052852273938460) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289283) (lf 9298140914424935563348) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144037465285902542) (lf 7674566193072293806102) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 81605370723237347941498886) (lf 3408231) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 7896134300734210031662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1130506870629826582) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007659) (lf 7674584212968361459744) (lf 1007659) (lf 1007659))) (node (node (lf 10256777044238889312262) (lf 95666572230702) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 828762948696850582) (lf 9298194940028278063156) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569923) (lf 7969741114352389636108) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7674692308155511570480) (lf 2056403) (lf 2056403))) (node (node (lf 12819112079) (lf 927837185984806940) (lf 12819112079) (lf 12819112079)) (node (lf 139100905971885) (lf 9372080998813587701818) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150593986187843240088) (lf 7674521155976508391444) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 991329))) (node (node (node (lf 598041) (lf 3522881) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 9297996777246626889772) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 8486511197877514797142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101272273) (lf 8117423158830949711894) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9371927869829187059758) (lf 3959857203) (lf 3959857203)) (node (lf 44535523106831) (lf 7305550241306580729868) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 7674674284960909033504) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 1144030862041055237) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 8265096208204882935862) (lf 136901614280873) (lf 136901614280873)) (node (lf 121510330785989) (lf 7674692288364302270476) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 8117459201921619902512) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 837769590141796380) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705583) (lf 9371909871923351961676) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 7231844334202947633172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244301))) (node (node (node (lf 7379454317793767374980) (lf 3539277) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 9371927868729675431980) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 1035947768579670106) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 8560009910810986151962) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 837768494254080052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434573) (lf 6493929530858903093260) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 8560226086891635212320) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 1144037459110920197) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1144014369366868022) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384979) (lf 7010429358823966933006) (lf 14564384979) (lf 14564384979)) (node (lf 1007675) (lf 7969930291925018607676) (lf 1007675) (lf 1007675))) (node (node (lf 12148056227) (lf 1008918473160097820) (lf 12148056227) (lf 12148056227)) (node (lf 516157) (lf 7896161339924160348238) (lf 516157) (lf 516157)) (node (lf 53332555702301) (lf 7305703368091958116372) (lf 53332555702301) (lf 53332555702301)) (lf 3227927)))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 1144034160575987740) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 1135020364117442638) (lf 13356277955) (lf 13356277955)) (node (lf 17114603727) (lf 8560226080294565445652) (lf 17114603727) (lf 17114603727))) (node (node (lf 95117487743115) (lf 3277145) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 819750797209681966) (lf 34637770711055) (lf 34637770711055)) (node (lf 8043708269824413548682) (lf 9372063008604333998182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016073) (lf 7674692296060883664922) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980840614172431630340) (lf 138547525812252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9371909858729212428340) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229187940496) (lf 7010483400919983849484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974965) (lf 7969849215037097885734) (lf 974965) (lf 974965))) (node (node (lf 51131384602653) (lf 819749693805658140) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094074909) (lf 9371927876426256826426) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 8117360104038119899150) (lf 123709622509721) (lf 123709622509721)) (lf 1040505))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 783720900679024684) (lf 15637815465) (lf 15637815465)) (node (lf 14295867589) (lf 9298167936022699835476) (lf 14295867589) (lf 14295867589)) (node (lf 53332555800609) (lf 7969732112650693017622) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13892722831) (lf 3539303) (lf 13892722831) (lf 13892722831)) (node (lf 7583703087) (lf 927837188266770478) (lf 7583703087) (lf 7583703087)) (node (lf 130306960662733) (lf 846773493613166640) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 8117315077937450762272) (lf 2056429) (lf 2056429))) (node (node (lf 14429659287) (lf 1135006071070359604) (lf 14429659287) (lf 14429659287)) (node (lf 3825655861) (lf 1144013269855240244) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369429) (lf 7231916387398939181068) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 7231979457584931782704) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269911) (lf 1008901980485435420) (lf 1269911) (lf 1269911)) (node (lf 138551150198956) (lf 927853680941187148) (lf 138551150198956) (lf 138551150198956)) (node (lf 1794139) (lf 6493947549655459119124) (lf 1794139) (lf 1794139)) (lf 3416479))) (node (node (node (lf 1253511) (lf 3195205) (lf 1253511) (lf 1253511)) (node (lf 11745452171) (lf 8043708252224643252268) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 9371954913417183887446) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 8117504223624242528278) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436219409) (lf 3506547) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 9298167915131978907694) (lf 12148170915) (lf 12148170915)) (node (lf 114912858300559) (lf 5903624713299868942348) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072813) (lf 7969840204539308245024) (lf 2072813) (lf 2072813))) (node (node (lf 12416393367) (lf 119855693824090) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628740248) (lf 963870383332311094) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 119311307415701) (lf 7674701295563557027852) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 8560280138883256778800) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 1008906378532012060) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 9298140910026889052236) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725987057755) (lf 8117288049742616723476) (lf 68725987057755) (lf 68725987057755)) (lf 3211535))) (node (node (node (lf 1812062219) (lf 3457359) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 9298167914032467279916) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 1144034160576168026) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 6789194537325686030362) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3422773267) (lf 3539327) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740181) (lf 8486421107193269551156) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434513) (lf 7969669056758351577100) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 6936768495413189017636) (lf 7449731119) (lf 7449731119))) (node (node (lf 981886983751221386) (lf 136348368306288) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 8265060181606887161914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134471) (lf 6493929531958414721038) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 8560280156475442823248) (lf 2056379) (lf 2056379))) (node (node (lf 6641602578041397330052) (lf 1144026463994478620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228259873) (lf 8043744299713359953998) (lf 4228259873) (lf 4228259873)) (node (lf 68725718556701) (lf 8560081965106489327636) (lf 68725718556701) (lf 68725718556701)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p28621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0452050ad95ca0aec5444e2399ea36bc0c48e22a157098c13090a98e7a429e299853500553dde7bb8edd0c8e3b7a7bbc64d0c963dda82ac15500664152852cf0f1e520c847214ed3a14a3b4c2088ec2a14b104c20a8f28a1470b8c1ee901aa14316b43b6508986aa42227cbcf970cd9427e20984151a72060c73f509d8b361db284dcd631c320654775509982d6076a2d8c5af0b61425e0c081951a2142560b0815f0ed9424e2d18582a1231da43b5908f82da0d6a846c5570e79422e296873ca1130d4c03b50879bb635c426b8dd89c27347c6ea81a31dd535de6bb8e1509ae384a842cee51b12135c773508383621992840c04700920cea6c0cd8119a206246b8507f8b561da283ec355027a0cd2424c6670df21d6c102867a8f8b1f14424482791aa209a7c3c48f1f0d41ee7328dcf031234627fbc24d1fed3e2e1268f8aa0f309cc36750778a4e170a43fc8d510fd41d68398d1d031239a2839c181032a342282ac54320a941c6176873ca0df197c7f0506d908241a2835c24907163fda37ac7730dea1e42834c2d5067e0c9a833c1c706754196417884e9f573eac39a5063806e00e4830c2db06a20c4a4a8c63512a1413e827805aa0bf019403482c8a0b7416c4cb505d8c46265a82dc7a512e51f2e47187cb00b5204e44481d510aa204a81ec509207a016a40ac05b102a07b282cc8990fe7239c3f945b18b6201da82bc8bb1151236647688d90e69412e0ea904b0fed4156828811d20a7226c3f4c8e90fd141462348596a09f411c3e44fdd8bbe3f72826cc310bf62f627eec5e90bca2f225e7c0f9026517be2f78bcf17d2178c61f4bcf8bb617745e745ef98e62f7c2f78c368fab3f743ea483f91ca20fa46dc8e511b61cd23eec8e70fb9412e4718810a09322ec42748839106411e47487d4a08b05ac0778076a08703c403b50419116152a40ac8150f9140fe2cb87cd80b61f3444f503da07a1f2a44ec89d207b238c44248178fc2238c40b503b81ce01da81cc16d00ed22ae3aa85270b8622ac459885111fa0dbc35887909f471bf43aa8fa2a06f0dbc81985c8a06b0bac174900ea02f1dec3849016a067214c42c88aca0631dec38087949feb1df47fa4ff38ef23fca449c8e5112540be07980769f671ddc0b985eb1f6540b642c88529083210445dc8d5117540ae7d388ea9fef1ddc1e38ff6a05301d4168487991ea21e27ffc6671ffd19e622386789f4b17dc36e80971f49409e11e8364a04b11fc03b4605892a14b430285d6a047149c2e047ff91ce1ffa810c7cd00b514de3bf86cd04c2098c29b4847915e211a3e2c7c51049232646486ba90630b8c418501f84ba1b3a80ec43f0991228e47a88a29ff31dfc1718ff88b6f1dfc17183dd06fd16ce2d980730b6d0b36297853100550b2e166806d0595406e0a2833aa033127424c802a8cfb199c33e501787c61e5280ac3e90f29231611a822f0cdd230e80a86ba90eb1f1446186ba905b1aec15088c511da20b2414c875116620a280ac8cb0b821f063e088aaa0271dfc1f08384a02323b4452500f892e124c015451b8a362292439c8d510e5403636b84f70912025c2564fcf8dd23f3a805c5250bc61702804c6df0cdd401e063825d07c20aca802c25d056520c60a283348f871f0c4184feb8ee63faa801c405064d22e647288b8a0030934150435f86be1aea7ffc4470cf93ff607582ce9fd709141e882bb0f223fac1504ffb8d7622a446a88c89ff30f741be4fa38eea09341eb81731f461e427fbc2d906d53fd630387869fe718343c34ff18b8212b445188f510dd3fbe12682bf05413fb645188f511d520be46a882e9fd720bc46a88fa9fd3084c38282169fcf012410987051f711f3646787cc9fcb0b9c39e810d06693f8e20f84569fc303bc0ed4fdf8fd23f76474880e820b041c082873c809b0144026807d01313f6e16e837c9fb30b6c19a4fd78aee1cf27eac1110aa6174c29d4fc78d0611e47e346858d0a1b3a7e9c04b0846124422a4fd1846208bc1464fcf8efe095c3674289806a0a2426180aa9f8f01247e34fcd809208cc03b4fcb820604927e4c10302ca04927e3c217005211622bfc57f0e793f16025847900ed3bde38b871b1ded3f0e13f82d09f831dec39e4fbf850a029a7dec30706b53eee05380a90dd20a32053c035014d205647488149f7308bc7dc4d3581d203c469a4fb98092077c10b4fb781d203bc69c4fb5809208c410c486791ce219a288c51100ed1a9e3b8884910a21f143e088eb1156170c2e287250d4e1e0a7cfc777091a05cc7cf87c51092228c7d9c3710e66171a7cfc80310de3e7c0d54fb18ef21b7c3c44faf890601da7d6c6a30f0623ac3e2884911ae0dac35a87348d471a8c354873506d63eae46d88e510993ea603585b49f4f23d442447bf84160ada0dec1bd0675146e3df88f68a2b1454037851a9f4b13d424484ac9f473e341b74fa18232152a7cfc64d09593e7616e83149f371fdc47187e09f331de4372878c90af1f0c42b4f9788fa1da27cac43900553e4e0fe8f91887e19ca7c7c7a519393e3647b884b91da212a7c5c2d706d522063ee88e711010d7e47688c486bb0d7c038835c9f130b8c17482169f0f1dd429285e50b8123ce47a88f28a730e8c04b81aa8a6f175c29b853900553e1638282110d193e0e244844709b13e06035807105a1) (ReplayFast.packedGroup 6 0x461e27a8bd4a30b0b8c19a51838f6231ba8c0c229204145fe3d287b7194945f63d28c7ea2f71bec3aa8790a2a30ebc845c7452115453e17183df229e45428bcc3810d8e1e528bbc7a5176545d604c91738fb21fb28b8c2d707120db28b7c38d074629528b6c06b059d45ae1ed916984ba0e128b3c48d095d459608c854ea2c741642c951618dfa2b6a8afc8a3100545763d28c3aa2b728cc3d28a22a2b342ac1be51578dce0ed43c4515584220cea441c8830139454e8a98ca6a25f1e6c897513f86a244fa8a9c79b0f4a323a5c0cb8709ea2e028a8c3df0f29453e3638384a29b1b9c3c4514b85c61cf28a4c1e9085619ca8a3c06b024d451608c8a32a2871ae41b951418e5a1e4289fc2db062144f6886878891c31c24470513b85ca085289cc6a906e144de1a8876ca26b094c159513384a61b3a898c5250b8544be3d88c90a25b2c0427a8b0aa2570b748558fdaa253123c37f84dca24f0de439e5113873605cc88951258d6617021d5c7470db60eaa891c173115543463a390d0a12f1b6484b512183fa19ba420c20505411ea6420832687570eac3c1479985ba0dfa3cbc7990f521e5c6484799994a1e646464f9f8dfe3e7a88fc7cb0fc1447603a80710b79446e81985c4a2331b3414851178a4e1494615511585b20db2889c6a706d9444607484cca21f08cc10c510d8d7a1e52544d10d075a0ea4544510d967a0ebc524510b82d20d8a884c06b0a3d0a1e14386cea19b148c866510783fa44163718672a20701ac2de5101871643fe124836ea1fb1c2c36750fb84ae0df287cc2dd0e7943de12b8fdaa1eb0e14879c26104c60b32878c087014d43be40481aaa1db1a6481150eb8e92236a874c02105d9439e34c88c4a1bf04640d448c58d0e1a2c35e8705118a437c10950e58a5a158a871c1e103fd43863c1888f11e1437e0ef866ea1bb107c22a50db912e232a86cc60f2079435e3808477090a1a1a2d7c5af0d361da286ac2350425434e08282ff024943461d68782a19f10bc42a805aa19b162c2b850cb8dbe1e1a7cbc69f1f2d4326370843d0cd9431e12e82b6a18b1b7c33650c38ed612143b650c189e6136285fc23d06b542f615982b504b6085a85dc5711126229a85cc165024942de12e837ca16b425c2e24ef18c9a191c77850b3820a04927ddc5e31f762332858c8f72022233284bcfed0f05422e36d8782a0ef04d4839c7f30f754076370901ca07b1b943c350378bba123446750238dc210fc33650158dca18243c348e589ea2392805c87f11513fc637287889fd71b9430887869fab149c2f4848d0b813f0e2928fbd891e17027ddc5491f6721944534fad849a0dca43ec87d112615c27cfc2451181233624688cc9f1717ac7cf4f83808640f25e7c777206d23d63ba8ff091db1dc47d648e9891a3eca455c77711551a9601a8fba8d471a9435146798eb219e2473c6fd1fd5239637b8f8291c71df484548e18ef6405246fc199212d23760cb907291af1ddc7c548d5807e2f3a469c77320ed233e3ba9022919b1dd480548c98aee3f5245ac2391f7922ce0758fc286df1ddc1b7411b805e046a0f7c03103dd07c601881f083db00c40f64431806610c2217c033085d10ce0198432813b00b404e4099805a026204dc02d013504d601f8134826700fc0994137807e04da098c03f0261047e017811e816700f405940b7807a02da05ac03d016902e601e80b8840f01041034435806610d2104c04104110476017811c8897010c225444d80861132224c0430891113e021844e8cf7199c33d485b91ea216a443c8f51169003e467800e90c7233c4314821919e208240cc8cf10311f6646787d88fc7233c3f1486b919e221a434c8cf10d521864718860903f238c40f47f791c61fda3f5c8e30fd52166471886890872164421483d90b220f2415c8591055202e42c880a912f22cc44b488f9166223a404c8b31011230646a88c8911b2354469441d91ca107241bc8e5106d2196472888c90ab215443248a190aa2282444c855111121b642a886c915f22bc4604833915e20ca411c8af1045206e457881a90bf23a442f481d91ce207239ac8e10e69232e46f8734918f237439a485b91ae1cd235dc8cd0d751f4646586ba8f9f231c35d441d90b6107202dc7d100b51f263e7805a8f8f1f2402d47bb8f8e016a007c7bb001d1ef63de800e90a7214c42c88ff0f21229647b88ed114a17221b5c77706d50dce3bb837286db1ddc1b643718eee0dc23c1c7710f051e463b987908b8b1dd42e245c98eea17222e0c7750b81170e3ba85c28b8f1dd42e34fe7845e3f9a7f4c0491fd13f8e0258fe2a00f1c2c8034fdb8efe3f6a7e4c0371f913f1e11a8fc69f9700dc7e5428981da0a22857c0851f7d084e0248212842b012410a42178092085a22cc04b08b1115e025845688ab012c22a445b8096116a3cac77b0f29086602482189f1301247c443858efe0e122ebc77d0bad3e663048f988f171de43c540ad806a02b2054c035015104a601b8128824f00dc0934125806e0492064c0450191051e0238146815700d405540af806a02ba095c037025507fe01c81fe888300ec220437d8efe0df21bfc77f06fd0e063bf838087071dfc1c1478d8ef21e323c4c7790f111e1e3bc87868c0b1df4302503d88c240f2046c08d0d9d42b602d811b0fd21f22520d0ad057e)) (q (ReplayFast.packedGroup 6 0x7547ef811ca58711cc27690dc9f5f03cc7d752c1806611a481052bf80fe02ca46ec8dd19ba061467352bd81f204c295dd0210fda047295cc0d5256f01f404c52b582ce15742de52b382b6040409352b1898202a240ac1dd10294abe00b805d01514ab604180c8a0ab060407d9054a55701b40358364a55301cc03a8364a54f058c09552a5826641642c752a3820604a2950c15b25411f563ea81d4a5430404092529f9f4e20d294ec01f01514a6e0a58132a533218c3fc5297803e049294acf8d11ad4a4e1b886b90b8d41b67d9854a92171d6c1e68849040a41b2484c909121601da8bfc7b922fd4a463738786a51f0594095528d88f603b425e851ea5171e8c511528782da01dc11e9286a51342643b6522181da4882943c239051d4a160768516903b20743dd52838f462e8a940c24106b549fe2ae91a6a4fb22b4816836ca4f7123c2e252798c5a31c293bc7a3192949d6241927381e614728b1c35b06ca0c643af916302691f363e6858ea4e31af436182b2a4df118c20d8543089a164c434889ea4db1b8c336526b90c6227a934c80f0fd2046a933c233042d49963418768a4c7077c0ff4d939b260a6c14f8f0e9b27364c14b81c31b2d364e0e18d9286fb0ba4130837ca1ab1a3486a8686a4c319cc11d866c9553140427e8aa8a4bf1b8421c8672a4bb03ac07984cca22303c4888525b86fe0df40bb81790d9a098401584370991495e0779098a12f159c26285649fab0ecc3c449c38a561cf2091c123138519e67ea85e9212d174e33386788a6f1cec2e585d30a6e0e1292ac71509b1271e907806f213127167658ee707f23b5a091c7b90f5e048a4dcc6110f19048e4df8123138d26ce1708105062926be160826c920f044429d48c785c60df2091c1231385187e43a882485e72304463412382461ed44e24123824643644da87211372432c2ec8603137a1dd4292848d0dbe1e241c3861f085619b433985c113861a3c34c81e91152229c3e086d51382209c44688370cce1bb44608907136609244cd83b7135e0b5c46582f30eb20cf44dd89c98b3a1db2483c6d5070e455c4cd82c104e2129438e461fa1b226d430f86d51385187e4e190d9136a432c30189bd091a1c844dc85250bb217044548873095613dc4db87a30c3e2722482c8a30b81230e16a885a8e431b7c7f9456b8ac615ac29890b90ed9048e92a89bf120a241c39089b50dc2230c4e3873f0e8a1d1c4e289b9135e169c305843f0ac619cc2b5853103ee048a461c721136a495486c89be8e43270c92b89c70dbe49544df86d51fe63ec43c389b90bb2180c3a489bd135e12341d983b71366266c12487210f462722390d255137e1c84378861f136d1c8639187210e4a230a92cc87f09b1495e3d789c2a4ab1ee44e15253867a16143b652518ef6493e16d873ca49b09241b5524783be084a7c9c6e91f250c36186856a8247048c8079246a49719ac2b3524983fa1b8c14652478dc21324268866d01da1a8434f8076a48b0d447ec51218dc64482895c77f2255490e7c78c84a46f041491b524185e207b28cbc45908aa3f4c8cb523f828e0436086810b0e79484e248870b242548f62a180f9023d134e35e86c50999132e26986c1099548ee26384b90d9d204e06e88130a0948e616f82e506b5484622f841b023a4844217523782c6049a91ac6e30cdd48ce3f981308cff00b406c87ba89df19fc2778456a45f0354016803f01f21f1c3f4922ea4631b0c36684cea45f065408e522d90be10d2915c0fb03020472419c543083610ba161c7c910660b0a914c3d107920f345a652278aa21cf2912c0f30a3d488e03585baa443130428f521f81da14728b6c07122d9002e098800b040d479e03f91e7237148760b481daa4370b3c11e823f0edd486611e82cea42f11e422d52158d7a1b1426752138dd244ca908c8550fe1483e0b585baa41b01d4036851ca41703bc167807103b548260749098a40f11943e5520581e61474901c075059d480616d8332a3ff1c14108868889871b9c3c644b38966130c36751fd844e00c401f814d204147ee0aa80f90ade04d22a9c5530e7947e627180c8a3ef043c042837902fd47d617382e106c147ce087873ca3e303e408e51ef860a049232ec65d0b6947b62b685b4a3d7040c093432d865a1cf28f4c0fb031204728f3d1d70139479627091e38b0211528f0c0850151477e2708518a3bb04743f391db8fe623528ecc81b0fdd475e82387dea3ab45cc04d51d38236466409951d185e2046c3f687d91032026c00381f0a39f01ec05b51cd8aba049a8e5ced508223b12400c0fd02ea04cc3fb8800a39315e422a51c7810e03b405451c5a032465a8e1c5e90bda27da8e0c14b237203f43f087f70265409601d9024a37f14ec39e51bd8a4e148c61b51bb81a2033c76551b980fe02d28dbc0dd01a6361a7a6c46d08ce3d328dac7c9115e1a5a8d9c5270a4630e28d8d1b116821d2462551b18e821d0c58b51af83ba07b28d6c389073a0e7c4d051ab888615d287cc77f21f146a64058890a2971dfc8a551a782ce04aa8d2c2570701468e04b81aea2d70b8c8b551a185d60e0a8cfc5870232148c2a5519d81d202ba8cdc11b23331fa43fa51978e061b3a8cac0e1015d464e37e8790a3230ecc16e87890d860e0a8c7c4f5156146363a4918b867e0b548c4c11905e9) (ReplayFast.packedGroup 6 0x86c0128cc308f21d9c8b181051e723c3c6f8821d1dfe19ac79985430d323ce402c805500a2007c00c8013004a009c661845708b213542b690a70b261cf42768899021e365c3ee931c8d0b3f44026821b004a01cc0b6816502d23ce46f88ec30d0a458c3258f0f20aa4c3a8b1c683042d4156013875f003e00640098025198619ac34c8f3308b2415485391f31d011a167e88359009a086c0128cc31e7a08a41118eff1e1e07fc981821704261b8c129868525fd3f46026805500a2086c07b802719863f4479c93191be2442c1ae8ec305de0b8439e85350222458c740818124d2075298ed1b91d014c6666181048d0b0a4425b8684a2c7192479b847509c21152854c2131e1d3f46026821b02da0d8a026c01f0032004c012802719860b9c0268eff043a08a47878f3d1fa21a0c85492b89fa3013477f82291e7a0b9c18c930b1c86016402a821b01ee330c79a931906aa0d443b381050e7a3ce46f885310ade458c8fd85430fea3ccc8238fd0a633013477f82291e7a0b9c00f8019002600946619319215216ea98ccf3505ce007c00c8013004a330c79c9319059a1cf298cc0f72616390c18c80550ade04d43fa885f208e013477f82291e7a0b9c98e8fd11e66106c98c80590a8610ca7e8c051004e330c23f84410942041439e8df102223a047e885411e76131469d931f83124af298ec04d198626ca98cd28f1be14ae623c84588b7705b42429233069f015c2dd404d85ce330c1a7804d0e7921ae3b18592809b3cf418c930b1c86015410d80f7004a041c29a8531022237c474081310fea1fe43f4886b009a3ce495c930305de0d4408d85b303020634761865f1e754c0e93681fea57305b402c805104360064009802708fa01dc2da84410c7212842898f370e2a142a026c0552616390c07b81310fea1fa400f804d05de48f408d8f3303020634761931b1e75013602a930b1c8603dc09887f3101a1fd482380510436007c01281ff04ca1b8c3368fd10a823cec0268ec30302075495c86491a763cdc260847b2605013698d804d26314c6e0c49319a63234ea7e8c0552616390c07b81310fea1fa400f8fd1245647a40c68ec31a763cec98cc0e9262f1314054434f869e4c5a919c16d0ece4c621a7ccc3020a37c418c82ef25d60d441a785350a6219ac79992331e724c6624285b8a4674c2c721805501ee48f491987e6a62f330c0828df105ce0c649858e4301ee19ac39e8f330a6a0444740931702da05a479c8ec30a8606047e85317a616390c02c8055043603dc01383650d321d9c34f8f3908b2150c79a856f22c5410e00c801308f6410a98ac42f1a761284989c0e901514c460c08ec28a0f135c283530f843a3bfa3f2c7e51b2d4c3607480a6a617330c086530989421294983c0a91a754c1610b8f0ea6070554013930101ee01443258fdea60314f42a184411e654bfe20f847308814bf623e85b4a58b0364252809aa57b01f404d504b8296412c099525b8a5a175a8ccc4a7094a3cec2ad8f329fa305248cc92bc8fcb0aa479845a98c9a07522d2c21b19860c641a28f2902da0d6c170873c8833033c0e58d9680af196476186571e6e03743288f3b0fca18e402b8d3b033a129c0ea880f208e026c03d807d1b2e070c74040578cb23b0c32b8f3701ba194479d85a50b5218e401a92fd08323a040c380571b2e0114070808325a201dc0e381cb0c421ba47218f31255a4b2c12983251fa23c3a20cd2fd006a196476186571e6e03743288f3b0fca16a431c853d037e021472192c51be2040c7e581c50c3610640bf80a705ba3f6c02e86c324b54bf632c86571e6e1f942d385a90a7a4bec6cb80571d0206fc97e8e42a58b03e496252fd9d86021405680dd0c724bf46f881031f9610660e2861b21ee05fa02bc6591d86195c79b80dd0ca23cec3f285a50b3218e429e818703aa015c40784d509ae217c79a90dd08aa3ccc20c8467094610ba97ecec301f23f7c0c08e8123c203e403692fd023e0bbc9558ed2a5fb1f9c3f992bd06320d8c76952fb8106038405452f7897a02a2409c3290e79015e3f286591d8618e429e81d5101a015c3ee84a3016a3ccc002855f258a37c202bc7e50cb23b0c31c853d00ae02d400292c5102637c4233855f1e651f9632c8ec30b3216a4661815102ae052c6f88f291c86155408092f680af1f943ee8889101a141402b81d4a5f309041b252f7865a051a97ac1032399481e0219206a5e7004c00c8076a5e3078417652ef8022005c03b52ed820a049a975c2fd0e794ba6035806d06524b9e17d835aa5cb236445b867ca393120427091c8a5c7001404d50cf898a156c22045b18086106c867450f8a1e16c2970c7030d1148ae0a8922aa5bf0c247e452dd810e022436752db890205842bd85b4a4c708bc93152d989ae02d296bc29901654aee01792baa5ab00bc0aa846d25754b4e306878aa5a303840534883806a03a403b450788ce034c252807b1106141a26fc4df09d21b3a967c3890792235a826c3eb07da084a7eec3b7098517be7ee85ef209a17c42fa8bc69fbb3f742f7521181f606342a3921090671174037885d1066128405452cd8ade04ca354c0fb05e2046a138c267013909ae13586a904e14b2e0a580fd209604c28e6c16723994b2627684549f5301bc7d452c78a56166c2b35199a3320472962c1991fbf))) (q (q (ReplayFast.packedGroup 6 0xfc017804d0026009c7e284b30ff20d0c81044b382da015e23c812d01ee009c2bc805708b10d0e0b58ec308f203740678f371b2e138c22a859f0a3902ae02a8f350cd63ccc23c8df1004a3ce42a180ab03fe12cc79484ef0cd2150c23c8149007e00bc02680f7003e009c6618519086a217442f88550fe6226c3e387f1247a169413c80a9232e15b409a83430b25169669d829101b203341298f3723f2365a28cc479003e12840548d3b094a477c79b44ef8a86052401f802f009a03dc00c80cb0f76016c81092bb0fe6228442a87ed086a48f428c8ec3032a34ec0768f37026219241a18596896700940ff8479029200fc017804d01ee0064259805b2576215421a84a109de1464287cec30302143c0878e808a3301ac44180f11a76129479b450f9986060474081110e7913be0a4804d003e004c7e280a902d234ec9178ec2896711e400980271986032c7e281691d86035406e80cf1a763cdc6cb827909c613bc1a2c4b30a3102ae6f880551e6a19ac7998543029200fc017804d003e004c17782e103fa48f418887ed10c6408421a80cb09423f1405581691a76035476140578d06429409840559be20d1402b8f3900aa052407b841b0a8610cc42e834b8fe64b3202bc34500ae37c4242866b1e660d2c225c319025a00640098025019601dc0b6816b1e524294761831f0426033c3f2434b88360c640a4803f025a00bc02680250f76016c4338855086210cc250853d0696112c10b88992149112e24286750d3211342b685b88697121418c812d00d605b479490a5063e085c1098f310cea0aa42258d9709aa135c28c8f36868b117c02a40579be2052401f802f009a015c79c84850cd63ccc20d8341068a143c02d8855086614f42a38f3b0ca20d2c2da450f8032004c065807702d63b0c06a80dd019e34ec79b8d970cae139c94281c30942130474092111e750d2e0b58ed2868b106c242803f009a03dc00c80130ada04d43fa87f910be21a481084490196135403b816b0b3e3b0c06a80dd1a763cdc21884a125090d06242803f009a03dc0b6876725e616ec065856d20ed015e08f80558cd63cca028c149007e013400f848308fe3cdc799867f106634ea026c0592616390c0268f29045a3cf40288479090a11fc79a8f391e664c646f888810682047a028ccc3020a013479482211e1e086c0128cc300ae085c10a82e70e7a0a5418c804d1e520884787930b1c86015402880f7198604447f28e810552365c95f82039f3604c208fc543083647ec94c843280af013479482271dfe08b479e866b1e6637c41108f0f2616390c02a86750d063cd402b8f39110215bc1a5926e80af013479482271dfe08b479e80570cd63ccc1108f0f0d063cd420d86990cea37c49858e4300a2330c08f85b90b6605ac31c8ec304061cf40888e8103020d149654203a616390c028873b021e3a040c085a52595047e9858e4300b2015407b856d089a21b43fe8132820f05ac44140c18b9e185202bc0190026009400f82cd1be20134794822d1e7a089c77f82211e1e086c661866b0ace015c060821680af015c0268f29044e3bfc1168f3d0cd63ccc00c8013004a007c166853d04423c3c02c8cc30cea1a0c34c8f350e7a106c08784331d02217442a88670fe21134915856d241e3b0a060c2e70e7901360838f3d04523bfc012821b023e07fc371804d04463c3c109825305220304811801f0406143c03580a88a1f1da41b042038436047c026908e823f00940838f3d04523bfc00c8013003e03041668cc325d5041e00c8013004a007c06082cd009a086c66181051be2041c79a91631e1e087477f92eb0d0a492a083c0190026009400f80c1059a01349858e430436045408382ef0d0a3ce42b78567043601343428f39022a00640098025003e0304166853d00b2015407b8cc306ba1d7c2c985650e7a226c08787e91d020474915931b1d85041e08a80c10a7a01349858e4300aa086c07b811f0fce1fcc0838f3304064b3479c420382da1d9c34291f50cd60c52083c0f700aa030429e811f0fda218c02c841b08650306026930b1c86086c0608f3504060bbc170850f020e37c418a866b1e66220479c816d11331d9c1b148818836016402a923d0a861fb44318432820f080c1708cc3020e1cf2287c0c1009a009428744b7803e029a101c0c1009a086c01280271986080c79e822904463bfc78781ff2606085c1098fe90dc6439c129836105221b3c03984b70881080e0608f35009a4c2c72180590436009466186851e7215bc44082171e1e087477f866b1e66106c0828df10a8610cc42e88670fe6113410191fa91030134873835c8d0b05b43b383608a1f086c79e82231e1e142610b8fe90d0d030610d804d004a226479e82231e1e084c1148eff0d0a330c08280c103fe4c0c371825308e64bfc14880a525e503066f88fd10436013401288991e7a088c787821304523bfc342875f00b2014400c8013004e330c17792eb0a6a044474090551e7211dc2da92f308aa18e428784d501823cdc6cb8715237222042845055852a4c2c721805900aa014482a847308ea3ccc79b8543247a1f9c3f887dd1142165c3248ec303724afc6cb5055a616390c02a8051043603dc01392f308aa13540608d9723721f843f5923d023e046c79985412602062479d84c51a7522667e8875f009a) (ReplayFast.packedGroup 6 0x12041a2411780aa3b0c0f68f37003e37c4134800f1e7a119402180ab005e013407b87bb0fe6045a134c195033234ec79d80ed2561045e08b813084133c3c33b820883db01340078f3d015637c401780551d860374903881103da390c0848e81030216a20f6c043001e3cf42328df1005e02ac02680551d8603743dd87f3240e1f8407b802502620c6408b81811d02070c0e28d971e62135c05c82950426364a08bc319008601340078f3d08ca02ac6f8802f20421fb407b811b05de0cfc8478f28820f18e402a8ec3015637c42cf81d480ab02ac0078f3d1be200bc02680551e6e041c08b8f3482eb06c47404117836206e47408d9701a601fc26b92070fc202d2083d30b1c8600fc0078f3d00aa3cdc237816b0b0a02ac6f8802f009a03dc00c8013198611dc44180771a76032c071867f20421f1c6cb87f30ffe1fb482385bb00f606248f4811b01364b1409981750e92148c7dd40ab9be205241a14055890202aa028c4d7038e365a007cdf10032003c028815102aa3b0c0838f3880a3003c28c81171be200bc02680f70032004c02880551e7212140838ec304d201dc0f680cb01c203b42b68d971e6e0d0446a8e43021215f47408f3500fe118488f92d886831fd43f987e9101a04740ea853d0c7216f2134c019020e05b47694055801e045c6f880f7004e015408e87ed10c60d0425082691e6611a421a434f82ba05a485243419be2045c28c800f004e015494e804d01ee032c07692d51e6d09a607b802700aa04743f888a10a32013400c84c5097a3cec79b92d508da034c31d80cb01ba365c2c790251d8615b40ae8e430ade4b0c79a40558a7a09a2028c00f1be2009c028853d00aa3ce4134c5430a823ccc79d847f098a110202ac01900a90146007801900a23ce402ac1070ece3b4a028c11701ee37c408e87f111421d7c01380510b2e1644231856d1e6a1a6495c405180a23ccc0078519022e37c402680f70c72015496a928d1e6d01560288f3300aa045c2c2800f0032032c812826902d2192c76140519be2015408b80f7023a1fc445085850fda1d7c0078519009a006466192c120a209a40868e430c9601447618169110509a60658df11dfe007c00c8013004a3ca418b82f1139a02a4166909683db0d3c2dc400f9be2330c00781490965003e69d800f01aa0334761810f8372365a007cd3b03da045c07b8df1023a1fb43ec87e70fe6146402a8eff005e013400f8019002600940138cbf19864aec22e854709420d042c292d508d2118c7998f3508820b342b285d9021a1cf4721810f05ce3a048b1807d1e1e02640ee8269001e122c2558871083a14a409943419be2045c69d81ed0a8e128428c80f7009a4aec22e811d0fd2203c3f387ff004e3ce41a08f330882466479b80ab1d86156c79d80f71986154c0878e8100fa05d42ee81d48683009c22f846706823cd22a3c0f7023a1fb43ec8cc30a8d07b628c81171be200bc0268027198614f40f68f3902aa150c2a08f331e7611fc22084a109763cdc06c846d0f8e411c2a3c09b00fa16ea28cc03f0a32390a0f6c53d022e015477f8df1009a03dc0138cc3090a07b479d85471e66110425086850ebe04343b38e431e520524178811b0fda1fbc3ec8819108e07c41a680070896026a342c4a1022e015477f8df1009a03dc661810d1c860524342816b02da3b0c79480d523a11a166f88cc3090a043472181490942045c02a8eff003e0064009802525e616e406590a70e7a043c8fa8e811e5201f48ea86a883db330c0f684b3821a390a0f6c485009a03dc012812d029207b43af87671e520bc408d87ed0fde211c1a6831908964294769916323fa02ac79a84611e6d07b60a48485005e03dc0f68ec301aa12cc08d82ef05e23ca4334c16d25f112ce01f8485009a009c3f387ed0fe6408433484b31e6a117c2308f331e6e12ec22046698ca216f20f6c65f02d616f208bc0551be2330c0f681170cd234ec0c485ba8cd3007c00c80e90152041c79c85430a823ccc2628f3a820f12140834117822e14f4017804d01ee007c0138ec3030206540cc8e811a763cec084834b1c8600fc028850f1e72433c79986691e6e119c81087f9253615b49198ed28cd303b426091c70d49143e2a19301098a3cca0f6cdf103da143a02bce810222043c02b46618ebe0d721a5c0cb01ba47842608f3683db37c41a580551dfe330c0f685bb9d02169608891f2852712ec330851e85170a2c361829283db167c7218149009a007c00c8189031a34ec79d888301d2029c05484c1263605ac0b4826509423cdc7998f391e523d34178923d0fda206443181ed001a10ba2cfc01902123a040c081891d8634ec0ae8882869701bc22e84790906121423f8f351e6e3ce4799815500a2390c084859f26223a02028c4851e72055423c8f3508ba03dc1a580508b3f00bc026801f02123a040c48d3b036602a46cb84a101a616c228cc025004e010c02085191e6a3c3c0a184790d06116209cc13900ed146602180411e6a458c78744ef81ba06040a880f70a8619247ef405580aa0d0e9858e4280af330c39e4055804e015479a866b1e66015c23484671e720d068e48f36815705ac07892f280af015479a8df1029200fc017804d01560d0c03580cb0f761fcc02b801f0032004c0128cc30ece0d042dd8319214e4bac1b043438292)) (q (ReplayFast.packedGroup 6 0x3ccc962931480a305d405c81091d02003c79e80551e7202ac6f88ec302723cdc02884ef1e6501460848e81030211c402680f700a24aec021803d1e6a365c2c092c280a31924017804d027611cc79a80510e2a3e0a09dc5411e7619240848e81030211c4017804d004e4c0428784a11a7601f404d87d70fb6481c4448f350a0a13548f141399be202e40848e811d8606040ba800f1e7a015479c8471015600bc02680f7004e04e469d807d041211ec09d87c72576411c0f69300827700640098027008600f479a8d9709c6039c22a813b00ed08260ba80b9001e3cf402a8f3908e202ac6f8804d01ee009c79985432576010c79a847523c904e66f880b902123a04761818102ea003c79e80551e7211c4055804d01ee006400980ed04123ccc2a192bb00863cd423a8138841303b415441758172071c6cb80cf036a3b0a08bc1b31b2d02e60078f3d00aa3ce423880ab1be2013407b80271c8600fc05c81751e66150c95d82090ada15bc79a810f822e11d40878f36841311c43b1826882eb02e4721800f1e7a015479c8471015637c407b820902ea3b0c8ee84710636082401f829305110c6e104803f005e013407b847b1e6e037432487bb20421fcc3f6889f026a046c2ca833f05de1d7c9548f288527150479d8471005e013401393010a1e128425d8d3b1e6e0354324867f240e408443387d7110a227c04d850b0b2a0024348844c8513150479d853d08e2082401f802f009a03dc0138f3508e64bfc28784bb1a763cdc06a82890c9219fc8108f290fe61fb444f81350236165418c82ef0cc1082601f802f009a03dc013856d0ade3cd42398455022e135427087cb25763cdc44285872602128428241758172003c79e80551e7211c40558df101ee007c00c81751e6a11cc1048d3b01d24c5c4418f3b02d21504794876504d108260ba8f3508e602e4721803f001e3cf402a8f3908e202ac6f8802f009a03dc01382891e5205a497980cb01c61f1c95d8d97208e0822144cf3508e611c4017804d01ee009c6608cbf0eca09a42a2853f26020a242a08f3709763cea144c03f01b219fc3e487f3115e04d434a869706360c8419186ed25c909a608e90530b2505d605c8e43007e003c79e80551e7211c40558df1009a03dc00f802704d205d48fd87f50fe61fa408e85411e764c5c69d867f1e6e11ec25d930082eb37c40078f3d0156015479c8e43007e02e41348471005e01340128319051205d469d82931b2e0aa479b84d701a6113c436805a8553007c97b42939c860a4c7878325036e3cc2149c319001e110c012850882eb00940078f3d0632390c02a8f39015637c4149821302ea03640668f371b2e410c15481691e620c7c7944175807e11c4017804d02e90a4e18c80b91c8600fc0078f3d00aa3ce423880ab1be200bc02680f7214a0d3c821835b1e6e0bbc06c90ac851319d433b930484d311c4017804d01ee009c03780cb01d2038c90392bb1a76365c3eb8209a60201ec0f6c4a1013502e6721803f001e3cf402a8f3908e202ac6f8802f009a03dc01280b91e6a15bc1048ec304d23ccc0f680cb01d2038c07892070f7634ec6cb8f370fc2219c3f984d7239e113c09a82950cee0c64854426980aa3ce42b7800f1e7a11c40558df10a86106c219885f113621aa0f6cdf1003e07b479b847b25ee34ec0d182931e7507b60078f3d00aa3ce40558df1007e11c4026801f03da150479d93171a76476c33f42099e7a3ce4238801f032a066413482091a763cec243806f262d02e6721801f017201bc23a84731e6e3ccc9848289021f03740878ec28513015479c8df10a8600fc0078f3d08e202ac017804d04f348b43e341ed807e00bc0f682791d8507b606e81ec84f300fc017810f02eb476c3dd410f81a6043a05cce43007e003c79e80551e7211c40558df1017215b410481751d850826017804d003e009c0c08195033209a47408d3b1e763cdc1a5850f03db19243e64175817215b4721803f001e3cf402a8f3908e202ac6f8802f009a03dc00f8019002604cc3fc87fd20422284065807702d23ca43b285930a8615047998f3b263605d205cce430172009c01f800f1e7a015479c8471015637c4017804d0ff2408408bc45509c24b2479b80d31b2d02e6013845509aa390c01f800f1e7a015479c8471015637c4017804d01ee0094098831909c24b2479b8d9701a61eec3ee91b901723a0414a82131e1e0c94083c1c51e610156055800f1e7a37c4017804d01ee009401380551d86041c79a8477022e3cdc06e846f03da167c721803f0f761f743f98133026215b418c845508b21354381868904260a5405c80c71b2d07b60078f3d022e3cdc23780551d8603740838f3508ee16140558df1005e0134013857908aa13540f68e4302123a042768d97007a447c8dc41ed81ba00bc02680f7198232fc01f87bb20424aec3f987ed02361d2409981310a461d742b882d521b5045e0838f35004e4722083c0551d8602ac0078f3d1be200bc02680f7003e010c23281ed1e6e120413481171c86058497980cb240e4aec408853d020e4b6a08bc01f1be2015476181ed1e6e09a424080ab001e3cf402680f70032004c0128cc3022e032c06a844b019e01dc69d81311b2e05b43fd87f51e52208c3f4811b05de0bc477f828903fe09e426f92ad052a0d0415582088683) (ReplayFast.packedGroup 6 0x1f7403a847f03fe19ba3f7c6d704dd1fb61b183128fd30adc3f3c0e505a11f960fb8f948fbb19cc93081fe8fb722ec33e47d985c60f741c247d584ba404a35dc48d0d76230481688a911d11f4e4278851104e2024137841503551f3604280ac8f971f2c1e583c716b51f2e5c783cf16891f2612e8fda8f8f096c10581e68ecb083c0f345df805210942ef451383e6079a288c5130a211aa65c68a0b02e630ca34bc33f079a3d8234ac257118d1a2e7c291ff08f311e422a4685891a17a485a467f8ee61bf412683d71182213c45483730e66171a33bc2bd048a187c137439185ae0e4492646638cce4b92330c77f22b116c622f85b08cb71dfc8554657891a23d222ec46308b9192607e904a823f118c08f464380fe4b5a31fc15524dd18ee06691e68c4b17b488945fb8a4a3eea276c2d909d9177e38090d4826b053c09a45d382a61aa2001c0d3000509c606b82708b77053c9664227844e49022dcc5df238516a63d7912e83e30ecc0f84117892e045a2cfc21d235d165e1a892008b271bdc2e945918bfe45422c7c0d32375160606f91b68afb052446a4547884223222a2c23d1165150604192d08a7f08bc923452981c24ab228cc6e51371143e23990dc8a17077c7f3450988e63f8a277c70b018e0ada276c24907aa0daa275c3df118d0ad617082b489c30fac3ca44df8f82171225ed03306e112ce28d8790891712142de4487847a40e222ec14f083615bc219926b0b25113e07680ae855b0e24156444d88ea138422d41358ade03f409a444b80ea01cc1098025028d10d601f814f0f9510be03a806f05a102de26b80d30fae1f4c42c87dd0892002405b42ab84be0aac046441d8e1613c220cc0eb02750d3e07881da8683198c1a0401382ce004c093428d8d7a1b1c146434b81e60b421a2c051142e281c2f88a1c8687189428a434181e24262191c23f1f5d0246048808f0d9d0c6e0b392ec856b0b7c01542ad85ae4b3c94f82f485531c241f6879485270b7c1709018851312242554203a37203f4101427980de488a134c2b50d8e0ab2104c69923fd07c67ed86c30f1902ae05584c883db07d40f341d3883e1cf4174802a83670b8c85b417587260db20aec0e902770214053405180a2176c2f085df141904e650b8c31023b17fc63941178146043e12c80928213042450485fb13ed042630085ff179102ae37480a7099501460288a270bca2822028c5ed0bce30fa026c14923e100061a18cc3000205240828df0800300040558f39009a3b4c038806d0cb2076a026c0510ada000403a807101563ce401f806d009a03dc0138cc3046609040828f0f1e7a37c42d28e81020e3cd434584650cee04242da81db0a7a3b0c0c092bb03a62882084ce811be23cf432c86571d863cdc0c087151455041e22a92e108b102ae028856d000201d4013856f1e6a11542758459015608cc120868881573ca4028856f1e6a009c00080750ada11542708f3708da013401f810f01563a040818df1005e40843fc80f702620c7c08340ab80a215bc79a8027000201d42b6845509c23cdc23692c91b2e1354087803f025a013407b91b90fc21fdc3e5813100623bfc11c822f214901563708f9080a301540288ec3000201c4036865b03b5015e038806d03b5015679b80570292015204dc4410dc219ba02bc05700a9003600681ee80af00bc01f8001009a015c40c809b204211bc79e8235047609047878eff1e52077417881f08137034c6cb805103723b0a02bc7f911a9014602b80f725361fec41180511b2e02ac79b809b09ce0004036804d003e032414a84191e620fec794823304723c3c77f832501730774103409b81563cdc01f814b01ee4a6c3fc809b00a2365c3fa904700020134825863901723ccc019902108be3cd4271920c817318e4000806d00ea139c28b84a1097a4af469d40ab807e052c07b929b0ff2026c3fa9047000201d4026802701ba412c32486431e723cec0558f33219e156c69d8117088102ae019846720410146028809b8302015698c8df080a3033c8e084d500fe03dc94d87f90fc61fd442f9047029600fc000806d00ea01340138801209618e40288f3508aa15e479c8649258218fc79b8f331e7612ec28b40518c7201fc036807500063cdc28b84a1013634ec25e84c11e663cec20d845f0bb610ba009c0190026059c2408076801f1f5404d400380fe4b62000d319009a03dc00f8019002637c4017800f1e7a02ac02a8f3908e202e40848e8102ea01440ae80011e6e03c482180771e6611d42a18f35008616c495d84a103124c1a000c0b900a2057402a8f391be200042a18f330006010c01e8f351b2e11cc07192f28007007c6f880b902123a0402880551e7200042a18f330a823cec98d8175001e3cf423880ab005e013401387c7208e000c03780e9260234ec08bc4a12579000e6f8801f01720424740805100aa3ce400085431e66150479d80ab001e3cf4238804d02ea00bc3dd87dd02ba00640098077262e11cc69d8f3500fa4b6408b400180a205d405c81091d02003c79e80551e7211c40558df1005e013400f80010b3e06240c6806f1a763cec98981b3262e12846cb8f33007a09e2000c0b900a205740ba800f1e7a015479c8471015637c402680f7003e006400992bb023a010c01e800100061fb479a8d970fb2218c071807708e6)))) (q (q (q (ReplayFast.packedGroup 6 0xe5c27648ef840a213441f83268d67179c35948eb8232216c958489591de23ac46d88a322491f6e3ed8894a58309a411a90bc8f2f1d7c3d38796a57f093443a52b38d561e42958c83505e94ab63bb8249141b122450652a9911e152a7edc3b31fb61b0c7ea512b876644aa94fc5d9219530c61cb82490dae30c294ed0a70b054a6e1c98397148d41063a787410a46162c42d9040a533236c949c8a70b813ece2a58fb30b814a3636682b2a50b02c415b526f8b26322286dc6fb0f2121d637f848910e941de347867a9f57123c86d48cba0ee0bd2359c52502321d0416b81730726232c2e386b90d663eac1b842918d8e0a42935c439085149a60d9837d042907ee0fd831291970b5c3a088a7115a1f044328837205a152c17a83710ec21ad44655261914644c23f8c7f1235e01da925d24b15f93e561728f94a49b1b9c1db8788a4972cb427b8b08811302b43e680890bad49061e783cb169147f6180873c9083091415d8840a3cf1ed48fe51e591e62092275c79f09d5473e0c08e0c918700e401b831489d71ed4648862d0f3e1ed464888c30f5613aa461c8c323ca0ecc1f2913c9e9b0f94818482d8cce1be4102882c83f707ec0fb82149187479c7a6924123ca230c1db87b5239d491e42887c1119949067d891e4a47b28f4917ca7b05762b6a8fcd1f915ea0e845d35223874e0e345d3521182fa1f52907d011224922861c687410a4a05cc45051df8eee212c8ef520782e6179c45552038f6a3242461c7b5118547fe28d8fbc9187230c8fec79f192147ee1e88aa28187030c04951f9871e0e2459851f58f3e1eac64b51f380f6033404e411d8a7a014408e8344a3e30f2c1e48ae0918718b446151dd8f56323a8c5c06f2405230e3d591f109d747743da87410ebe14f45968c8f18de2e8c511834902320e7c3ba85250bce13ac8f98b69231620d44519125118547ce53d88e107be453c56d82cb254606c415d8df30806373a7a6c7b5165a31bc7a68a22a3e31eac8ee87b5191e2e8c3728fd4a3bb47743da874118de2da4511852502e60e34450c5e71141477647087b518de288c56d8173071a179c8ee9038a3cf1ed45d151e58f561ed464751e382e62f3a8acd1590709477e8a888d8a3bb40cc8984f61884a115244fc491099913ae1da825709d6227c1ae91dc9e9b0e342f381730a4a1d0416b8f611e9928f616082bf1479477670092a307051a561da8694a15303e40a490a891431ddc3a883c705b222847f251db81223ca28eac1a11a0547462159106a39f2f946378a7b1746288c2fe81730bc622a44568827101640b47f34573825a15ca8e4cbc9238f20ac45651c38a860bd2275c25709d5230e3a888c28bb7176c7e146878e021a1a899c6e72265470631a8abea37718d458551b78dbe19ca8d7c03b007219ca6c9c5231b25466e0ef828ea333125426741438cce1bdc24788c08227050c29a8112a2d3091415d8bc8a2c74b7405648ed85b21d14476515984ae0f0a618cc3106e11dc63a287710a463a328a8c6b50e620daa476c52311d919f62ba867d025a080419d4381870a0e0416e83c29e5f410c79751458bca44c2897c5e50bfe287a889c1891a5143de0be87d8a1bb09741f08380a1b71bfc46048ed8eba23b2867c17319852086024804b0d19081e10388210ff1330e2928cc2a16b123425650ad848a2f22855c16f22d5410e8218f46801f01f406a8183001d3bae1fc840f1dd542a68cd8130a14b00bc019854e9d1b199c746509b87f606a2411c10502511ef641187bc8f8f0b943e3508f804e00a48385077911e20ea82ac4f70511414e1058596a0a305cc81c504b87ce4552821c3fb1d9d40e61e4824d06dd404e45d85929e9b0d247a64fe7871a09245e4838d012e44041ff81aa9fcb0f1c88a4fe3871a0f241268fba9fbf223c4654fd18cce1bdc4604fbb82e6178c7d7d03306dd3e6e01484390fb93e56173802a9f23404442585c71f071ae41b74f619e7220d224dc70b09361b3a7a6c2d723113cf6042817e8bc705cc2f14f3991463e9c9494127803e049a794c5a502fd3c3e6f8886b19cd3bfe2f1915f03593aee7b2928f1c1d2286450884d0b8e1acc46d4e8d8eb2236a721c20109dd144e16f85129c271c043444d938b16152a450c777114e22b446d902d0d6a0dca2f1c5e31141330e24785c68a27095428949ab871a0e2c4d54cc1884211fc2204c318e6223025e4c0970dba09ba164c07100d60b225adcdf31d06062469e4b459c1e356c0ca8ee0941b1b744604a07847a0b224e6c1a103463b824dcc3211d7523d612b82dd07620e0a46ac3b121ed232624785c8918f01b40358362916737f474681891a8d1fbe04a87ee915f0f8c8b448a18a4a226a44fc2eb05c604a41ae8e00913712342e34899a5ba02a2444c23f059d21ae07580ae90c71af436284c8906720cc431819910d51f9634c868887b71b8433687e50cdd06ce1ed81b29103220476147c987c21f22442ce65031e3462440cd3b03063a02239c69921ce19bc3388473083e1b84220486b90c606347324867a136384c0cc819d19d1218e6df81871b9d20ce7678dfd03023a323fec8330ffa2a2a42ec04b08a600aa42cc23304292156076813a908f08fc168483385820aec57348118bfa179c5f0480986224acc7ec4801884e14ea3ffd145167d1ff615f8a428fe3) (ReplayFast.packedGroup 6 0x3e0a164c2c9091e4d2a164c2c90c66316a164c3690f820b245d285270d2e172223cc1730bce44c2213c6d90bd242d21b5d03104290da67d68c8d24ee21441648ba506d22cbc9678add084e21441648ba5078e1a24512436986d221441648ba5249a29f4124838b06d50da61648ba506d20e34512436985922e9431483690fa21cc4646877710a6325431a8c170c5a1bc423c8c7090a718a416483cb17491f461648ba505ae2cbc64686d70da629f49268c928c530b245d282d916d6495464a8c8d10a2238456e824d06de4cec64682c9174a0b645b588e115ba1bcc12682d7165e1cc43bb924d14fa1b5c3e8862917ce40f43048a2502e631c2314c48d091218a2344d11524f10e661cc86db0492214447885ed02e61e0c393837088f3123c3e844238d1a1a2421184788d2f05cc51242a187a63fdc102906505410986174826107090b2616490171ffd0b267ff82c90d2e0ecc7d6469782ba2cbc34b914f06b91a5e0ae8697229e2daa34bc3e5269e29f456e82bb12da0cfc1658f2a85932b74429934f14fa0aec0ae896d0b6e2dac61e83e506fe3cc416e82c9204e1a5c5974c3d9f624cb2429d34f14fa05741ce83a5165e464464941f1891a321a0aec85324aa32541f2933d1926289492a8c9512da4d3c53e8c8d0582457c2ec85e70bd607c461e8be70a320de41bd8fcb05964d4c6f9819903463b140ae8d3ca6a72cbc7e492a11e560cd419f8b6a9f971c240d881c3056610647c08fcb10cd457e9a78a7d267a324c64682c1144a25b48af935303e23d1c20c8f811f9606c44335353a67a324c92a8c950c2244f461e934f14fa4cf46499255192a32341608a2512da0ecc59792a3202e04641658df2a2bf4d3c53e9255192a32341608a2512da2f9c3e680971a7a405c165482d848a0aec41650f5887615a24b6c96d1fff495464a4c878bd617148af853892df1bdc7ff496d92da405c56e496d87a232541e68b6b0c6a305c3168c71078a28943198c5b269e29f464686d70eea0b8c122914b12da22a47d586672062321a4b6c527091e25bc4b691670b92179c0b790f518794d4611a8338a69f4cf48ab8c92a69b1d2408c82f6a34304a495191a0a69718d460b52558f4632327d6d33d1925214e0be8c708f9f1bf41e887908e571ccc39583d710a63eb21b5c36b0f9e0f1c5b547cf91c20f2456e435f8dee111c33387cf06be22e443d92550b25109e4708b6a8843109c2109110a6134c244f883a7176d11ee362847a8fdb01a401c803700ce1fb29a4d031193520560208814a68f17e41a252bf8eee4afa9a2c8f5038a2352264c6cd099149760378fd324b943363a790cca6870fac818458d8b1a13aa9a0cf3b1b420a6478d467d8dee111c3ac867c8c5331c43148c16a67f09347d548458ee61bec24488c1109e23ec8a0836a9033206442247db825a08043ed8574a67b1ebc646533b8f5e324a809d013115112ce25988d2a6731bc43798ac0a667169c3b64bad81de0b42026d17300992eae2f5933897432eac5d087a317592e86999862317414ce636e80970cad3e863a48fa0a66f17b48b3506d8bb60464292906ca66b48542ad84d2a6671ee45d55331804200940bf481f818e13c240ac21d1029002e3fb881f00154cbe03d80b28ba31cf42d285d102fd4cb69938c930f363252995c27f08314ca624686dd012e12b4233830ca64302b405787cd10d6467400f806b024a20ca98ac0eb05a1030e12e80c2a5534aa441d52d38f564c728c4c39f231149ee1d9878aa40702b43e682630705465600f806b024943f612e90fca2cf149c7de475180e6076a1a3c1730bc249ea186c5eb22cd0abe02a843f0619070608a8568836f06dc3cf87b7240506de3cf87ab263a1ed498a8347078e1e7c16c87511fd63fcc969932526421af436186e7070e2a2c124906b012e213c4268827107e45a45e4832715ce0ae420a820105620abc8ca81c1036e4ca40b98d02a653186c63f53158f3e228498a5009a012498c34453278f6e47d298dc779249d45a61d19168886311ac21849cd832a27327cdc6e11f3526ae1c789aa89371df424d40b788c202da321c0d10c8544ce3bc91328ecb0b943b241d38096074a98ac7b5189123be16c88ef1fed228698d93150f3e4c8c45093258f6a28ca991c7b518fd4c863da8bf0a63b1ed465353158c464c5298dc61b26294c6645388ad11b640b435a8370a62b1edc2755313946e179c64153118a4a148c62a530f8dbe46ba28bc06b0a2d440e0379102a3a703e48e9530b849a0daa980d30114e94c261c6838f146d4c1e4d6924d13a94c1653b924d16514c069268b24a5f31b043c65115871a445297bc2550425274e1c6838913a5450e425901122854a960a792a489ff13fc26c417582e605d28a1d1430b914b9636284d095f7140457d52c58ef24b1296dc47d0ad142c68588790a3ff47fc86d52d989d630ea96bd02d11fe21443e085270f221abc2e446918d22164a88ac17322294b5653a817313514b460b9889b8bd6226a966d1df11ed433e2f390cea1df43bc428436180da01ac1b052cb8f8a09ba0adc15b028d4b261d48245057a2f22815c24d20554b163859132a5873e9c46b42f582320e4c17a502b86d640ac3c14d938e82364a23dc6bd242a134423d851ca5631bbc37d8c14a24b011c02281cc918b19b497f88c489db)) (q (ReplayFast.packedGroup 6 0x4642f081d10352498440149258f6e24062758c408023019c1ee863300220b8c840912b11cf230c31c88e70f3e4b4a473c8e70f5e1e3a473cca90f461e3a461d32d0f4a4c9c42ec7b11951098e13181790fb1047600882e307ba420441890a3028a05b4330817902ee0472403c481207519861ee883102ca05b400890a304660b8c8408145070a1984089826302390d169a38051068a17cc61b465b89d61d6a08ec20f10ba4a72033c3dd05c6189c0a2877f20fa491433780670cb6095c34a90b30fb2201c0a292450f361e9430e8a271662047430a81191c32100c0d88dde900f196c1ee869500ce19bc30e879b0f4a30fa32dc3dd05c6420485182010022019c30e914b0cb61f6429981790a6a00ac105820f0f4a1e8c53d8c8515b61d4c47340678c6619bc30e806718821fc63dc8c4880cf0f7441882e320fa187403386330cde051492286270efe1fc434a90b31686320c64b861500a228dc08c81d11c32377c200921d01de37f23f8d0a307ba0514922926300220b8c30e80670c6619bc84086270efe1d9432d914b0fb214cc29a81790056082c10786df219619cc30984b50d9e18c43864765992e1ee465346838f722cfa330c7d504c208521bfd15906fd019e30e86330f621ebc64840118c6600443cd80658f5e2622008c011036618cc85183dd106208cc032806706ca0ecc330899680cb0f744188145248a0b8c31990a30466420430e905b0d2a019c03280150dbe1fc233ac5f320d919be295914a80230f7441890a3046618cc00882e300ce0d9446183b30cc2264c3d589968cc31e7c3cd898e80230f740088831214608cc00a8215007218fe37182c98d3219ba008c3dd10620194503801105c61dfc0d882c91fae1da2164c3dd002a428c4188233042a1d7c33a80110ada1d9c34182c90cc21d944038403006e00ec7a08df30c7e3cfa403c4031e891d9601b803b1d9a3b24763863f1b9d004603283dd10620b8c0a287d50022187490e466185760b0449a401180ca0044318876485930b248a5852b124e24bc83189251202046431389290bce05bc290861d20c62494480839f0c4e24a449581d10352200c45185c285931d7c30e86330c4e19845408a730f3e0b22330c7a50cc21edc546476581920732330d0a307ba05149229263149624cc171862714ee20c419e82012102452c32d8661135a148429587d9070e07442f08a6d02de05e43a48119214e06a43b287c7100e20145428a431176219441b86f90a9646242c2872d20ee1da2571c59b0ed12b76184835a950f3e5439e48bd8d322e82410c701104122de3828211084644ca44bc527116e22f4808889722ce18f42b84a2f8eae0f3c83449818f3e0f8a4bfc09717e122fe172873c90874b641f147c38dfe0b641e3875d040a1bd445b88bf10961f0c4218ff720064002467cf751ac6068470c43e38f1e45fc1f1862d18f505d616b81748b8b0e5c87f43e38f1e45fc517897f13022b8c4708b7307c62ebc0b982d9222a18944288ca30f8217121f1c98115c60f8c46749818f1e2dac4bf8981175e305c5b98295145e1e3c0e89157150e0b2c15d8add17da1b947f58fd5188a2cec1ae8119067e37bc9538ec095bb28bc3c785e122d220944518adc8b8b1e3c51785e10b8926063c78a2f0bc205cc1c6903910a21a9c3e08ca30b8b1714898848d1301305e14a8a2f0f1e07441ef914f03621ec46519157150e0b2c15d8ec492ff0f148188c9912fe305c571497f92fe2ebc1e288cfa06232643198c6304ba1c243c78a2f0bc218d460e86f7088e233c4b682012509305e517878f0bc21be431a8c1d0c66318c22388cf053e25b25f3d2ab2439233e24788cf20ae1bd25b5c7b119452b76319863518c6459c60e497f87920f1c57188e116e50a8637c82a08f1f1d6c3c78a2e90a71d5496b478f8f1e2ebc30d8c7b02e6214c3cd8ca312fe21443e0836917cd26065f68feb188925fe1e5917122022cec9268a868f7f44e4868478f96d60f743c78ca50f7e2a1c34a8adc8f7f1efc5718b6b07ba1e3c65283d1145e186c63d8621183a1dd4132824507460aec1658f31198a187463185270eaa45ec8ff88fb0bda17ac2f38fab19462fb462286d1076630f421f82610fb91efe5b5916b145e05dc0b781b3070e09741ee878f194a186c63d898112fe1e6c651869507662a1c59d8621183a305c45388ad10ca202c61e8c450a4a179c3a481190a9e06b42158095012e2fb430786e509a2070c36287bf201d30f65b5816f145e0f743c78ca50c3631ec60b87c111fa123c34a8a870c3a318c8bd84031fd6321c5f64c178c3631ec24785c90a4e2f9e30e8c6296d7214c5b58adc974b1ac45e44b6b96d60f845178b730eae186c63d8fdb22ae2cec54382d507520d741e7833f198e23ac6228feb0c1a2fb42f58f6a91d71dd4292874911d52dae429879b19462b8c5b983d90dfa1d5c30d8c7b219618343078c4521622fb23c1c74923110ebe36d83af0f052cbe37383b50f192b763cd8ca28f1f1e3c4294a7d882238ba512c20112df22ec37a496d891e459c80584dc91df06546aa43738a4e4b5c8a1837311ee2326358879090a7188c65247d18a4e23223adcc8d24ee0b2493c46f58eb225ba34bc0b109b91a263ad88ee85930b247ff46298a4a43aa2f4c7530de90da61e587550a4e0e340b985c925ae) (ReplayFast.packedGroup 6 0x542884293802a0a4a15ac0150569074e00a81d29f0700549434537802a14da7bec01521e53d3e00a91c49e7f00548534f35802a4222787c01520893bfe00a90349dd7005480c4d97802a403a166c0150599365600a8fcc9ad300547e2402b802a00aa03bc01500ed12a637e84b2894f35a42538f5b094a3d3a253c4a9094d35a66a38d43094634fa658c21f04563c6240ac267102932be79b8f3509ae365a63dc219221e08d43b742158e121c0410a436b91c20daa33bc015090240ba314c6f30ced08a63ba86288273089409c400d8452003249ec2d712791e9e27587a686e71d541b9481580622052259c755096531163ba933e986344bc98949518be6254248ec4f71239303e3bf90fc931317844c444238d8a108a395c6fd0e55030e0bc80c2975f17ac99442f58e920bd24afc70912bd081e22f82068237060408d40c5893a031205cc21d017126be074921c932f1bbc99c411385ce044a3e9c3a30fa5263e3bb8c3090130b6c40446778dae19da44ac7751129260e2f58efe89ff1bc427f42f585ae0bd2359c7750d6525f636b89ae92e73bac82145b1806616c24b3c3c722290fa636a905485ef0fa4384913483831b8c21f805503d207d417b81c109a3005421f8531059a403c05184d092bf0b941f5825b0416419c15b495ba26e46441d9913f25ea1e2a35ac6b90d6a1dd4292862925252556100893892a31d248cf494f8f4a25aa472c52b0b3615922ddd03720162392113c1670db107760ee8226889311246b584631acd1126230846d1ad109c616d89c2821316e45138a1724b604220f7d1d723e504e61338271000e07ba05ac16702724bb2004c7e310d202d4004844881f303e42dd4297844a0a5c05c494d8f0a3dda4a4c1450b05251619c913b066924e6063870b07c2431a498c0d5175d247624486f109b1246614d82991e41238e6cf8d95052e369a43ac2d311c509b636b8245057a09b2436c0150e7240d480f4817842213bc45b46438046009c0bf459f8b3e205c32142598dd20964051828e8fdb00c48c046d98aba4bb2243c14f0265031612f80c501250ec628084f717090c8e00a8077090e08fc3b54069802a03cc19184870ed5019638282090fca498c239403b802243dc29d4039a22a40cc44d403784924b2c7fb401580ca00543d787b10c46259a01ac62303b5005648c930f18f6311401b80350072265c49c886d129e00ec00a8f9d076224c448e86dd048a0aec04b9169195e32c4412887512a100569878949007600d401c8015070e0e2c1458930802b256c9878949129a25140348c45002a084c49c8c7b132e331c4be8e130db21a644c746d9a61e253448c875f181e1fb44aa873b0db23c3a4add30f188a24e415f8982929b4c3c48c9063131e3c3c9878c7b20b900ee48c803b220e311482f49199232253448c930f0f5e21b44a7493d8e8e0e5481549199232019498786230f5e25ca48cc065127a4c3c4c187470c6618b44ad895f0cf20eb448c4eb38d9a1332032cc7b00c925ce3dc8972927f0bc4759493d927a4c3c3d7893e9e1f1edc4b94e1b9c36191c3258dda9c37386c3268ddc8d130f1c3444ef9832a06046824d638f0e1b9c1dc4cc7849a0a82662c7b50cde1d6a652c2050de9328e409873d19330bec84846bb8eea1aea638c79f18e1325612691e29927179c7e14c8d9be634f40ca8ec4894f129c7a5494d90da2532643c8f3106931166228c7b8f361e8c987898298e31e8c1f14c639bba316e69381891ce51b6601b803b0ad219442b346858db21a124e9c73b0ad10e3e1c789d2988b0aa40324c3da4fa170a61bcddf222639d2032d30f00c930766738dd30306370a60bc6230eb5303e4a288a1129127d603d80cd13ea4cba5f6c1191e1d21b637091ae80cb01944cb44318092011c39d833a80b7106c02d85b110da14f48f68448801b003421845d382ee0bac3ea4227844e47642e94bdfa4c608e40ff835b24720cea1a2c06d00e24a5c05342759fd244d410941398aaa1cf2029c27521e101461a280510271013e027805317be04ca103c41b089104c6103813097bf1fe44348448978303549159173175d11962329020975f060c95e40fb830203ec95d4b73848240923d3cc3b0f4e30fa5b5c0fd25492cee02f81da95bb05248e94a9983761e522a7c5230a9d287650e8bc10bda2eea50ec5eb0c02303a503c65503b527f65de85eb181127d68eb80988b7316e44fe89f4824f049c05349fd8bc217ac5f449f58b72289c2ee89fc9327130422745f5943a17d44fa49898bee17e45ef493580fa035c04c411b81f6046a499c0cd265d046e0a8811a925f0f3c54c492b82d641ba494c7af1765249e039807506b524960b28adc8be324945078a370be228a2492c925188217fc64b49258bf217cc626411d847a0d2a033c11d0c72019a480c5a9192d2066077921c8ecb16a43b247ab8f562a321a6c34d1032167a42ec7af146520c6240851c8fff24043ad47b38f3e1d6a3cbc66f14f51e3e3ff8c488cc31984326864b1ef919be3db87b907c5198677c86471de905765a18a370232313208ec11d263a32a208ec7af0f561e3a033c11d0f2e019c8fa411d90ba1d6a033c7b3194d00461ee863300ce428c41882330c4e00441b28661023a49a41c3861d0cde24943cf87a502b924960b78925168205746408a351896))) (q (q (ReplayFast.packedGroup 6 0x37dc6fa8ce31b7e135c252863a81df34e46f781891cfd026604c8ded0caa487494440999bca03bc07480b10ef202643b687691bda1e1432a89f59346042e33589f8813337b48228585070e03bc074806b00ba01b4037807b0ef2197c3c281b1055218d454c86c70d8a1c0404989d70db2181c2cd855b0aa21cf421482b51f2a0d6c7d68673076a4bc4150810b0132104467b8db10312389204cce271b66062467c407b8ef22f7c0b590450dbe3ec48658f970db20d0432f81db03623f8454c806d00ba032c07480e30d8e1b14380809313ae14f42ad85510ce6268c39e842923fa07844de8fad204e00ac13280f7021606ec04c807b1c9232c46db40999b3610046d1407b81d201ec6a883fd1abd01ee03d8e0707fa385203dc07b019627d402681891d320fe4752404d809a02624face891e863c4c0c4829f13e936de72d8e4f1b6e396467e8e290086117c0a981892575415617d9226933f15444cf504588ee18d454c86330e02116a5efc03517be41146f2cde50f1141163b687690ef2432c3c2866b0caa268a01ac0e900692f7e6bc8bde9bdb1e1c6f2c6bd153100d63b68169006935e63b681690c463f825efc62313f31db40b487690ef206c454c86bd0d8e1e1c3c4828f13364a044d182fb134f1cf48468cc0934b37b46fc8de519da35e46e3859f84ce167a40ac1551029267e39e842905f63e54848499ba26e453c1dc497d855226944be89a7133e26843e1899a93c311f44eec55b0c6640ba4edc1e71e7d0a864da89b713ee2df45c0824d13f627e415f82a093af40bc4e0c6270c2526f615483eb036a25124d1c66d0ece18b490e80e301e201744d781690ce60c1c9408fab07d613840d881b50d8e1b142698bdf0126184c0fa82cd0acd25f631a89a28f8b09241c5906b0f8a25f24ddc2dd137627ac3dc89ec93770b744dd862313e126ee16e87a313d910de21b802a936326c416e82db13ae0f341e78123055227c24d8c2db208a0f1c1e482a9136126de4ec89df13c6276c4ee89e109fa21f24dac9bd137e26d44db89bb0b762702822c3c72089413e3b5869f0d4201da825c1470399411616d83cb13c9410e3848794a077149c85d91669fdb1d248b24fcf9b2e3f3a2f2c5e5228a3fb484550358e0a44ca00ac04500292dae23e816d1fae154c2da458d81fa11b45b5858d090d40be0b585b4947f28fc52a502b8a7e08d400350038ce61f7401281e1237d2a0e27b8baa903f1c2c40f437382e60dca51fca3f149e1a245414e6b8e16400a6e2ca2121b227e2685cdc51cd6065468542ed80420bb2813c1e5042d409616b82d915e11abe03981250d5d40863038ff50d82496a2b5c56b1fd63f2a80fc1cd018e18da80ccd6b0c9a349a2b5c60d0b4e15aa530c50114c1403e0c481831ba90a5e0728076844b089419282969fff16947ff4047808e012419c42ed803e0bb2387c0970dae092424685e302e622a44568873104e40b42568bc90e1e263a805c5e71e714026024823500ed400e06390bc9e730b5c29281731e72330a7efc5151c15137e2918fdf0a9d0dbe0b9839309be0dba800c5a50e7a3ffe874817e9fe70b6461e4edb9fe2184a55ec6f30de21bb455e4aff8a36436a477c8ef1a3e3b6c0d08dd491df23bc0cb8afe9d5f2b6c27b8aba9703140427a8a0293ef288c4fb84f71401298627b8a6096fb0ec45c08ba287630ec45bf84fd16f93a3e747871b0e2e3aba747ce890e2a3a3a7e6c0c724e12d26223896c87ab0f545d48b6f07a62b821eac3d515460f645a443d587ae0f5454e4fcba1963eb43094faf82e6149c61e4fada1961b7c3bc876d0aa2156c39e87dd03c219ca7bdc69920113ad676a8eb505e237525a6cb370c9619347bd4b379dd2191c7734935a5de4bcc0bf407584ce062449a407180ea01c42da4af9969a0b5457c46758e9219d2477c8ef1c112cd611488a6912f1d741028447112e1bd2591c3510ed52c4e035835a95ff37540cd8ce8952701cc88449cf9dd6082c277414184220502357d2db0ac916662cd85990eb507b612a81ec861f094c97b4007800e0c3c16f8212826b00fc09a846320e504262ec85b917b212840848601100d121e0a7859520b2121a355c6af0d564a62381c2c105762ac230cc7830232426a005c6bd0e122cd40058a92826322a4456902d131d002e3d787b9166e2cac30c8ff321b22c8c5898aff1fc6273a003c2db061d001610f800b0fc202cc002800702611a360b3855f25f90506381868d08a2031c1f382b704be096c7ca802b0282412a6f4c3d72325378e24685eb0b81338634c876a86df05cc1b748c982e61712399c69b20fd0dbe47e885106da1ccc61e836f0e5a2322661c88b106a1d2408c82f524a6152a3decfaf198512f63dc8c6681731ebc633404180821ef405c4033a06e05cc25e4031815a02bc00f9146805b00b40188033005e37a467084c51bc5158e4a887490a463f7a268c1f509a2158a401c5e7005a00bc0b988031f5a06b27e2c3cf23fd07661e7917a83af075c0ec80768ccb14443324fad900a149443290a490071c9c392802d005e05cc0d68f3910052076413826a852f00c4020881d052d3eae0b290b29f3b0c84854493581ae087c827893490fb1d6422386f7091e149c43e84d8900f16e44c48c72802b00544034a87802a2a1a7cac0151f290f6e00a83da8a23) (ReplayFast.packedGroup 6 0x34744e68dd282af055c4fb8eb1030238824fbc199030e37320abcaaf1cee063477d414982ae05224f9c9f7170213f44f94477999e378469581891ced0a1e23b845a84ef09dc1434cd583123492207c16721650ffe20783ff1ecd334e37484ce999f237c7108199033a33ca658c1a31a31012613482b300921b3412d825f080d2bd687a802a95e73bac278407f8e1242f2026cdad1c3a35b47568e5f00fe01321efc3df230924fe57984fd15e9101e01582cd08510fd62038f6707ea3d8a199cf2f0e3232c2012c02503c20ccc0a3404388ce37e47a980431d1103ee07d8dda85e3373c49f8ec081f73b5c1788eb68087010c0a880fa8fd32e845ca8b8910fa2e7211bc2370fd20b2a4fac27d05950cae195873c81bf27d406f440787f6101c7b84149829236bc0a68dd095f7492c27e8afa99630ffc2078f6c93eb036c4fa40df93ea037c06b8d24863f1ed43ad431d863a3d9c72983211e390c7618f8e4f063a390218fc31f064a3c6263dc6350a51132636184c888133b3c38c8efa86c70d8c7b184091e5930760f2802a97bf3b2c76b84051db92d9e06d80dd1eb9160606d8580955f2abc6ed48dd91ba16020abc15102ad237606f88dc820f4c0c01481df020d11ae6ed855d1de9119e233846a95bb032c28f89f488cf119c2378f50955f373c38c8de086c7101c2078f3682bf06fc2c1415382be0d8c57181468293054c0a881491c5d036606c8df8852f011414b4a9b8196033c022807688d73d742358f4a947f349438a8d2a81b33cb47248f9d1e25033606680d91b3528e638a8e4c941308dc11e831693f3352438a8d4293eb27d406a80dd1a8527d668c80d91d95269e4d38d87019a3462067c0cf13ea03640698cd093eb34940668d8a819f035406e80cf19b1278679683fb1e85277e73b87151ce111967ae84651ea527766ed87151bc1055e0ab814b1b65163e4d180768b03163c2c08d9a93b33b2c38a8ed093af37fc38a8df8937b08dc11e8312934f03540678cd2934b37bc6f983fb1b9d0cde19b869903f5268e3dc87af12e9267e6f5829f1ae5267616082bf1475266e23f841f0d32115a03ec07d22e91c0e38182bf14711eb63d187648cab29043d68a3c8563054432a408d84be0234158492395523abc55748dd81a2362a40ac0d101ae334236cc50f08aa10942b4465582aa052471c4159829605646dc463b85820afc4914465808611922cfc0ed0a3d15ae38d8d6e8a0f1c6c70f448782d64bf2231c79f181911263be86c90d7e1de430a86170ab6444220dcb9f078e2d9a1ecc30301690d36693818f1ce5013e20d804e8587042c0cd88dc85372da41ec8ada853300a43ee42258e2e38aa10fd1ad13960e2c4ce41398316063c66f410ba0ea3072002c299000903de4f58a09137e285c500824d0f79026668b8cdf19ea346c68a814906420884178834c80f72d4c04c833f161101d66e884111b9d000e01a90d91fd618cc001802d9f524262001c03521b206e40da81bb0c660aa454c920b0ef23fac91b87010d8e1b943c385d90c6a3fc41c381b1202a12843af876d0ed20b0c19e8169135e487425d8509019610e4335828f005a266c63d928105de0ecc17d873d0a7603dc08580750006392c71f821f1cb9000e01f807b0272087c6ce8dfb1e2a3a2c7aa800302920874230911e843f1c6c1338a3e82733c2c77e8de71b2239ec78384d703120c944ec407b9eb23aac6d58f250b3e3c3203ac07508da118c6d48ea91ea63c8c2cf8f0880eb01d403d89a51c7a390440a8e4880f7191c04c80f91afe135c723407580ea191c03d84870ade03e474381891bed03e638d922e80eb053c01f89a501f23aa47a98f2300ea3c2207cc56f01f22b743fd87f50312206c8238e7902723a22085c0cb0892042c1128cfd1a6a357c6a18d671a1a053c10f83250269089632380990536053c112429b99f6135c6674225890e15bc6ae8d3319ae350414d83250009042e67f8d4519de34dc6968d610292089204ccc13170a2aec3448b5280f7284450089eb1b8a00f64df87c313bd00d63118ded007a1da401a8d7902160b0a01ec03d00f61de42c2816b208a196428381b11bda0aa431a8a990d7a1b1c36287010f121b641c38fe1213201bc036805d01d2038c4eb80930c0e166c2a880990e7a10a44de82b51f960ed415084a5082236146ba818919a912966698d730312360a01ecded094a141c32c803d04ca1de42b590c31bca1e144eb85510ce647f47d6456b894a141c3b390c48a0f196423e89dd1bd912966f6876d0ed209040b4803d04ca1de40d884a5134e37944cd92e6894b1954161c76d0ef22a6435e89a30f1100f601e86551bd900f60d880b10ef20aa454c86bd0d8e1b143c38789241600f44d78093013227d43b4409995321af43c38789243a0174036806f0d8a1de482289d713c21d9c4cf403d95320aa435e87870f12482c1c387010d8a1b1c31a81b1013202c403d87790eda430c2c2816b208a1b644eb90990c0e166c2ad855100da0174074873d085226f40499027056a15ac1da82a1094a1c6c208803d1c0a33942838e02807b00bc0a4803d03123a542838e96807b034c01e8d311a9e087c14c8461058512960b580ef029a06ec31d805b1a7a35046978325053e135c54d405b805e034c01e81891d0a39f47438467094a088426b805a8c77)) (q (ReplayFast.packedGroup 6 0x4bcc00d9070803b18b431a85ad0b56169c1c3801d006a02bc01b87672012010c0dd81cb03920fac1f283bf07720bbc86585d90ab6016c410869d00ed016e0a485150552016c23580d880b70a1c16585850542248c15f822b094a03bc68c805b1b9d036615482cb0a2a26d406c82bd12f9055e1508923057e20ca021c0350b5a16ac316801d006e1d9c31a85a70085051e49181399232238c5ec8f46808740c414387950d8a1b1c35e9009015e145431682a90ef61614165909900fa1e1c2ec85510ab61cf42148043038e0ce418e846b12460afc11580bb81de027e1fe8ec4808744940e68093021a3e540a34037815e169c31a8515055216b42d5853d070e1dec2c2876b1b2a4264709804307d60f9416583bf07723a3c17682fb06ae154c39e80770aa218ec01b84a71782275a021c6350b5a16ac3b58d951c260a1c2d39099015e1454154853d0f2a449435e86c700ee0c8c10d80df05da01f43c385d90ab6010a01ac01d0c5a169c3bd806d006a072c3ca86bd0d8e027c3b3807d1f961e1c2a8855b23fa19ca04fc76b0f2a1af43bd809f077e0ee482a8786813f1e54363914f070246448484035803a169c31a851505521dec01a81bb07ca1e4c16583bf01ea02b436f92dc806b16b43bd87950d8e00d40e6810d028e453c1df83b92196154498d403785520b2c28a87870da2027c4f989b7136a25f416080371eb627a44f585dd13cd027e0ab8717106500d601a807d87020efa00ec62d055218d42d685ab003a01140dc85290396071c3ca86bd0d8e01f403b83231f060a3c11d876a80fb18d481882870f2a1b1436386bd055214a402282650b4e14542d6853d070e1dec2c2806d0196039405d828f0812027c3b3866b029225140fe81f5080e0c74166873d0ad20bac2ec846b0272427c03e413989ee140403d409f8ed60c1c1ad833b05ce48e47ca843b080d00761bf809f0b5a16ac316832d0ece169c31a877b05e207243c986a12012099428a853d00ee4bbc00e92af0dc6127c54d8277220a156c3c38139021227cc02642f18b5a16ac80487670b4e18d43bd81cd224a043403b8323028e08ec900851505e20ffa2face891bf2060476542f195f61c6c17885b98806104c795437f813e169c84c432d8b4e1dac84c85ad065a0ae2021cd3513e626d415f804285db3bdc4ec42b98ed616b43bd81cd02a604341a98146813f17d41bf805d0c5a0aa431a877b116a07241f583e50f26027c1db86e70f0e15442ad873d211e0bb424f82772209027e1c383bd0b4e185c3b380cb00ba01b413285150a7a161434c910703fa08642a9843b056a027c07a82b9027227cc4db89b51376013466385b9143104e630081dd027122d631a85ad0ef61e5481881cd0d8e1b14143810d028e453c45a83bd219615442ad873d085244147ca8285012522d60fe90608beb1dac1bf806d0b5a054c196c3eb116a48d20a9c76b0ef61e540e686bd021a054c8a78b23065a0ef42a8878686ff0174036862d0b5a16ac2d3877b11062a64787803503761af436386c50c2e0a3c0498bdf0cd607f44e9837e82131804084419f8332067c0c38dc286030c0487141098b7217d40844d499abe065470a4d299a92353c0cf8d289a9f34640d38ece9a933cec761819d1a7527866a489e119c6066c6f84d499d8634640d08dce899f124437284ce9a8b397c7b78f271b5a05360a68cf093c306540cb8d3a8d871b0c75949c593e60d8a1ffc9c507fe278224bc4970125342616e920299fb33f46848d5b03063a8a67ec185033e33f269bcfb9204e0c4a69ac22b08d61c6469a4a57874e0e8c52b4d31833e06746ab4cb1996234c40ce819919c534d66798d351b9908ae1158ef90306338a69ac1951a2511ae2358d3319da060c6e34d3383020654686446b9ce234940c4846a9a63351c0ca8dfc9a5f156c90a44379b2e10dc2034d2d9dea3de40cd8d6c9a53066c6a34d278b7217d450b4bd9853e3c5a403c5cf0c2d18064c488070c0217b45ec4d23831639d20adc18d1ce10406080815a9a43248c5be891907923d1a68ec06300be16d2678c321000925ce0b391ea8b63350c0ca8df88667435c3438e1308aa00a410942c386660b0a204c1df04290a061409078866725cc1998f6e8587102477a41dd91be372c0c18cf08273377c75c8d291db239d475f818903b9042e161810b027247546de422b9df236fa03ec5b11a3a08ac0c4807d23d108ae7328e6d1cce08ac7374d1d9b9e37646e8822b1bad16c66908d231a363464115c22b0b610e861d089ee99e706040c18cf29a2b1af436391fd051d34260ce81871a11344605a8303081d33fe11f8296944f1ebc5134cfd8336344267dcd2503463bd25efd12124da07d44fb83bd05d6154a48cc91911c5272e676819d1c391fa61c787e9074e0e844e5436386c62f7a1fac3f51dae3b9c1f88edc99f30afc1e4838d1e6132c67678cb11b9d339e189837e99b32d14145447793e620cc38c847686ff0dfc1de4cd7831e39c2667c3d921652e062af8b450ce50c764f9831d136d2d160b3810523de02d257ac0ab01512abe70581811d3d231e9559251118d1b06360911885231af414849f7859a2bd24e6caaf13ee273466f81a71bbd287650e8aaf955e066c0cb819f19e12abe5a28199033a339a50ec9f7139a421c50e8dde939b06944e68d2893ef) (ReplayFast.packedGroup 6 0x10c38d81388087037c2fa84a5008608ac26b8ec881333fc41db90910ece0e1c8ab86e904ca12843bd8585096a143c367827704aa0c3c86a87b900f6026415cc9b7142237144df87c313d502663af909f210e026409c81890e36399212cc6e90f2a1b1c269828f08fa3e0c335876a84670aa47d48071059e07fc23d84cb0f2a1a341f28233207a0efc2514233899648c4374828f0f0e19ac10fc05105d507fe24381f789a62a620cec8df03ba061c0ce8cdc82a7036c40a410d8dd2334c2ad84cc8193218c3ca4025804a3312050c6bd25c9009615485ad0b5618d400e8feb0ef608cc012851d014203242af855d0aaa132426585070e7a2d142078c7b01b243e43528117064903862c088dc819302840128233055216b42d58635003a3fac07083e5019222243b385ab0b5a3fac0868153062e08ec2c741538ece1a72086cfeb1f2616ac3b3851d06c63b4c1c7893f073e0e82064c51d0ed6486406440e1a24a1e548bc832300ee03843b3823b062e0a3410f40e18a3a03262cf8320814316b43bd8ccf0c6a0094119801d1fd60b0c15485ad0b563fac3bd9031224a1e54143832300ee1b1c05087670476339c03e825901920734086923f05ca10da050c7950d8e16b42d5912500ee0c8c1548feb0ed608e415c807d04b20322012c2330b5a18d400e877b00da0174070815306621d9c05081c9021a48fc81887950dc20a1c02a8b810812009489f81ff022e10da050c3310466054c00e80e100ba01b415485ad0c6a3fac0e683e5014219dc07584a30abe157426540a18ece3fac3bd80a10aba02d420781f7014a0c9676989ab14ae26ea0fbccd903ee1a1c4dd41f78caa34a2050c7670a2643b405080a500ba0a1c02a869d062207dc192469d9fd6087e769821f0cb30e3c2b5d1ad07462912289cfeb0947042c19043f59fd63b4c3f48f93062226ac4dd4331a0460072192c2e1086d0c863dc8a2682a701b42d6801d1fd61dec0a987670642072491f8795229e0154204920107790c8600e80e11fd60734161c3e5077e3e4c1de415381c218d40a940e180da16b400a81cb01c24cd43ca41538ed6017403682a91fd61dec0a983eb07ca4ba4199821921220efc2898117059a1cf2119c01d15324264084c6c50d7a03c4074810882b70c841928f2a821334bc88841018762248c57d871b0e261ee46cf8f57127a135c60c40d981d63ff40308322806f14541d8892315f60afc1c48f33195e19042518bbc803b188c01b801d0c5a184c3c580370c5a184c15486351f5201c406c877b059e15a4242831b0585036601b86590059016e69281a71db90136419871b00b6036201bc623198a08cc3b385ad0b56169c00e877b0c6a18b4154803702b622d467f82cb24161e2c1328515019e14f43718b810216349c4f9804d03920fd201bc62d0b4e007438c85a70c6a1454154862d04661d9c2d685ab003a1dec3c580370aaa0404198903110421a7485981cb07d60f9403b902b0196108c084844b0e0627ca198c0370aaa040400e878b0c5a18d411987670b4e15ac198851513890cc63c585a70c6a1454154877b0c020cc467e92fb039a0fac1f286d88e07248c1d8838d26811b662d38515066216043c587670d422e0410c86e308960ec4343c9ab1da500de00e878b0b4e18d428a862d04661d9c2d58687206206ec01b46878a2a18b400e856b006f00dc4e2456b8a2a0aa43169099036a06e40dd8a9900da032c4a291790d8a08640848d21089735147ad42338b5a1dec3b5844b2062384c119856b0aa21cf491c904c8b3f0bb4747859f0e0515ae225876b0ef616b428386870b5618d436c444b8b4e00742b588b50895238e471873c916b18b41548617229a0b2a283d0b305fe02d2225c01d0f1616b42d5856b0ed608f414b85a7244a1dec31a862d05520a1c7fe920b0896155428383eb217e0bfc39e444b943a112c69389f3081a3de22b5c5a7003a22d42b549198e3628e2471d26d0ce20bf411c90e2916b18b438ccfb10c2d1c0e0c281811c21167e38a80348ad7169c00e878b0ad318d43168515093e0baa294c183030e35b2283c1cd0203040492892a0894f27e438b856a893f180469344778e2e3982235c8e11289112e51f89df13ba062469389f31de90cc61988ef48877275c38b8506803b188c00e8cc486ff430c2da42f186121daa175c2f105d5007600e877b1a210cc638d8ece82b703ac957832282730bb476587670271016e02d815b1bb50cb613f886a85e31c6c17842a18902147a0abc73d19321daa02dc05b01b104e62088ed6803b0074154862300e23ea416782a1003a188c31a862d055204e463d81cb0f2a1af430987870bde055c24282c282af145423b82ea82730a8400e86230c5a04e431a861302ae121486582c38c2614542f7803713e63bd420a8f5a82af184c1f283eb00e218d415483870b0a0ccc86586130a2a17bc0ab82ea827318d41548795039a1af40b085b5090a184c0e685150f0e17bc17589230272112c19882c285e31c547af42eb9eb61c5c7bf42a18c460074016421b947a26742ee870281cb039419140438292010c11580ef1372388a101c9d70e32141a01bc601006e03642cf81dd83ba30da06ccead1c3a060477a405b8332061c6e340438456129471682031cc900de38d8832806b3a3c17685f503021c5c70f401b80ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de439e428da1961eb213bc3e705b60cda12cc0e7106109563bc83b51e5108ce2f085f70be62f1a112c77f224d07762be87f50ff2411c3f191f3057a24ca04cc099014d068e385928d0839067e16382c500ed02ee0d180bb033e377c0c28dca833f067c0c98dbc8177068c05d81971a45068e0d18dd3033e383a0d1c0bb1dc20604751405b9a5a34c402d419d8c6e181428a418d83ba06740c68d03034636f20c6c191031a337a101c20319f6376a101c9cb032a06646b641f983f248d20fac04b25c2114460e41a7834e064c68241e1844a3892066c0d7019905866b183bc82a7149461e411d82a6269a080cfa9106103de68d8cd119ea33c468b40d981921c6c02140c98192371c6998e7081930324699818319d9032666a8dda806f16c4765401d806e00740b391eb003a00dc0e2877b0f2a1af45c040a181420bb2058c4771c9102862538195087501362098f66806f188c6628623006e12040268635243d013601b804d1f5202c2026c0c90ece013401b848109e600743bd85850c6a07140d8862d0552145428e9275241a40c43ca8feb00ba1134362843f00aa169405085510e7a49ac87181ff23fa03dc1fa40c9806e1dac026811d003a1dec31a81c503620aa428a87951fd6032406c832101ef19544f040d986f20582064cb6b0e7a1544050404d809a00dc240801d0ef618d40e285150a3a49d481887951fd60174148844d00aa3e4c0fa85a5086e05e41de404d806e18d48118514806f03dc026801d0ef618d40e2862d055240c43ca82870b4a00dc68e80711f523ff409d86c5010a0324146866b03ea00ac214873b21f605fa064d1f7050a1cf42a39104806f007407b81c50f2a1dec01b87cd0192007407b8635038a18b481880370ef61e543e685a5050e1b14042873b01b2156c053817f085201740ff40d98f2a1b1480e40c98aa61cf42a88862806f16b400e81c50f2a1af431a9031050e01343b381b103860aa431680f7090a1dec06c81e10aa61cf42a887870192086418890fb07fe00dc101810084330a1488241e18ef61e542d286c50d7a02148fb828d0f12078433589a3080d072636386bd051e34549784147a0624d4423540f7809a00743bd81c50f2a169436386bd03621d9c0df9031055218b431a81470bb20724269855b0a8e34740388fa90e7a251416784390cd60a3c0ff83ff05520864119903102de1dec7ff897d01ee0e2c4dd40f7843208cc4d887b901ed08ce38d821f934a065469e83fd1a71086638d809f813e3b020ffc17905d200aa0e4c1470c5a184c0a3804d003a1dec0e287950b4a1af481882a90ece06fc2a8855b0e7a07240ff823f05962514882910725e107fe00e804d038a1e5435e81470ef6154439e81c90b5a18d481881c3055218b40d88767090a06fc2c280f520120ce418e83ff1246080c15f8d3d1d8a06544d241c986f21e244034147803a07143ca86bd0362070c0679031055218b431a804d0ece06fc90a8787039201c47d485ef128a08641678146839300740e287950d7a1e1c90a804d0ef616940d881c30ece06fc81882a90c5a18d424285850b5a07fc0e4823f128a086424f831d10ce080c7b783fb1de9080e1d883c912450726242849f039107fe3ca921520620aa40bc83df093e268c0e482cb1f6a27dc17481ec8393033c07a9009028f051c225416185f60eea08dcca30ed5013608d801d055218b40b080850ef6408c7d4804d014e455c794404d80e23ff402641a580da0d6a0b0c11b003a07143ca921509a611f42ad85b502da1daa08dc01d023602140e287950d7a0aa4316877b02c206942d287cd0c2e455c0bf416180e23ff40b041a5838a1e5435e8787055241fc2d680d90ad1046e00e81c50f2a1af4154862d023601c47d482cf02c3184c3c3804c82371dec3b5811b0aa2156c47141399a923b9a08dc01d038a1e5435e87870552046c2b48139139a0c8209cc2cb13ea48d208dc1b1003b188c00e40bb834a067c0c68e6880ff40c4470807e804b26ac4d083a513dd00760128fa9003a02c631a883081331ba413d86ce80f73c0c38a8f00808708ac83d401d803a0094021923302da43242da404d8c2a087a01ac2ed1d1e00d40c082028087009403882a91f520b3c3bd801d008600b463d862d00f61e4c02680a70dc24b72026c77b0dd201347f8878704f648ea026c77b06361854026832080f716cc0e6816106fd010e03d801d004a18d4316823300e216cc1548fa9059e07fc68e84a10ef6185418d8ff101321e4c0e481cb07d60f941dc82ef008648cc1998e8f094e0bb449881830fae25f43f582c10236275a021cff107ca0ee41f587850552161486180b10d86133424b84931fa60ad418981e90a7e108c02189b712fa1ee43e289ea81633fc41f283b907d61e14250877b096a143c367824321ce143c3b583e507d60aa410c866b0626010c4be89bb0f721b5c3bb8a01142e28446e2848f06bd0266119861500e20aa47d482cf0ef60c6c2ec81ff094240c43ca8abd09a611f42da816102da073405880990f72280450b8a111692371204cc3ff213e1c6c05d400f8f72003a03dc01d0dd2009431a862d046601c42d982a91f520b3c0ff8d1d09421dec2c2861506363fc41db9157070e09643c981c903960fac84884850ece026436184cd051e3f4c29f84230f7201ec15c8043a13e) (ReplayFast.packedGroup 6 0x18cc00640e1a59e40cc2ed40df8eae3f1206bc3cb0bd103361e4930a801b189c006409b812e1b743e9400d819a026c2cd800d0b0a037c1d9801122ba1e945118c6f165a2da42f385250e92046406b40df8b3600348ae800d0b361de418d80df008a0e1c3d28a23174631bc5b483cb0bce05cc2928ff281bf166c006838702c217643d28a2301bb2e8c61d8c6f1e722cb2066c00d019a189c63f40d98d3249b2066c00d1922166c6248a330be6026c2c28525019a0ecc008878f167e2ddc3a480d7a5520e92066c59b001a31242928c91146617cc04d877906360e1c5d98f3902e62cfc0228b77016f0b641e38c3c808b0514022409b801a020e2d4915280d30f2c1e88aa4808b0d4459182772489006e7c68de8801b18c400640158f4631d46208ba91e722cca006c633066e01a43bc831b003600540069257207a036200dc3370c4e0bac006808304fa01a41da827f0c261e144958779002a16842d1804500360c3c8ed80b70c86134c163809b0d321c3200dc00d010609fc2d185a100d2011413e83b5076e09cc30987791fae15dc0e2849701ae168c2d0823f019a0b1c1f3801a819b0fbc16788bf05ce017492f802a810701a43bc8fd7001a24ac2bd85771f0203342d0804501ba0ee417d876b00d21de47eb85770af600344958f81019a168402280dd07720b8498d80830596184c16987850bb20e1c11f82d100ba365c06a830f02de1ee43d18b6f18ea31045d483c702a5037611283750399036619680d881b71c148ed40d980ea02c41014045808a039206bc76b047a046a066cf81220640a42de40698c661eb200ac00d090249cc9128491002a03343bc84e505020d2c03084811fd601a42de40d585460a9c36740cd9f024b148b640b78ef2168c2d28323002e05fa034c5a300d10056006848106c649ca006c337002a06c400640b18f4602863dc837e81070ba416f83b8809f02c4744400d851a0054006816b0916020c904834100061d9c0278075014206ec00a40a1814210041fe80ee8163350c0c48df881432d6c38d809f9d4a357c0c48e148107003c146407b8d7e1b242664015998a15ec00a4059882a16e200ac59b051a016400a85770c4e0894042861523ee1de42e84015851a166c4e08083001a1d9c146805925ea166c2b684a1097e00542bb86330c4e18c40e280c1044a48343bc85a51fae476c0bf802100f201ec04f811d029202847f4868106323f6438683b9052a099453e8137013b1fd43fc90470fc602740598cd080f7105410f807a81430ce413481c90649005612c84850b46143480484bf0b360114007801509d21de4313823b0586476a041c28d00b200343b385a30b3615dc31380c1038608943bc80f50b4a05fc00b904e80b3166c14689c1001a0a3402c859b0c4e131426386150ef23f5c041867280b30a342cd89c1051a166c006804f00f6010c3b38149090a15b425086270c2a1de43c280d9096212ec2bb85790c620fd47eb8429241a147408e805d0ce60c0408b8699150e409c84f8d8100b2388a041c23b050a0c0203dc63300eb1ee43d18a28809f089c198804e80b303dc0ee8074809f1df430a403583123a3a006ccc5001a0d04146859b138215ec006920901620a3400680350942078421d856d094e03340d88e8f263e1f5c3fb857c807f02dc8f9403581c64262007c6270c2900362bd828d001a003c176400d801a0a34007c00f097e12ec336400f8b360d0a006c28d03c210ec058814b007e003c2cd856d0afa1fec3fa87f90fe6206c42f8415009e021401a80cb01ba2d9c09d91e1215e4c5c006403583c210ec0178035080607147a440358e2a01ec02c8467006a119203dc7150f761fb4111822d00f63c4c7968307050a498a027c0b10ada0a340f0843b0afa1fcc406814b01be02840ea4035898a4bfa007c28d03c216842b6800f006a0bb4910804f1a3239946e7857d0fea1fe482387e310d2020c065811d15ba20c425d84d509c63b1c1038ec881074c7c25082a10a2a039c26a91b91b0d013e02787171ced013e06a80d70106013a06ac7171a55020e38b8d2b03123782027c7171a5637842be87f50ff2411c3f1931f256e128415e82a11266039c6c740359c761c5c716400f8b420a340f08035244215b400780cb01aa036c08e88310a3e102468284d509c612ec07e8d41009e34fa007c28d03c2168401a922102a215b400784a10665003e211800f02960754406880f0fe6411c9718132806b0a342b680b1006a10ec2be87fb0fea206c42f82f10196036c06e8b6701be038497d854101064c5c7df800d894209947a5800d00f50bc6058856d083a3a3a0f0c2f124fd05460218151081e1c5c6794151832a060c38b8dcc801f07840a8800e86870d0c309442388121054682841d8f721922207c7171a25102667b87171a0107563dc81d482a305446d887171b7502c648c80b087eb139c12c43df8f4e1d6a0ffc17703fd0eee32f844882871dd40a143b1a04a2be21d2c39f23190e863b3866882b305440ac41f98d4207e2117c22f081101a62408068871f0f3441641d38efe074a1bfcc1b09ee2faa04cd2dd01310d8e31787ac866f1ee43da8598866718c428a43318ef20c6a192c7fd0f4228f218ec0f10a390c3e2bd81cc851b18cc14642eb8f720b163ad879f0ffd0b0e3bf817906f60de44ed873c8573)) (q (ReplayFast.packedGroup 6 0x45ac91f901e866f0ed48d2433381063fac06083238f460c8a13bcb9116fe09dc5cc432398b231bc5d1830101ee448a176c0c7066d030602d833281571bbc8b0405b80b6288c03a805b8156016c4b980711f5206fc0e2816f005a16140608c5f1922310463a91b30bce44c445388ad0f82219441b880b205a23c41768ba90646325c19c8a8102760b4416089e107663e845994339a68a1a5459983a516dd0c8e2c886d321a20ce2176c5e7071a259c5b7924516660a6e16b861922e10306055863700b625cc0388fa9038a00b4060829b05da04ec1688867200e32c451e832285db2cbc041429b8182016c4b98fa9037e0714016829b0276273443383b9248a490214dd29101050306055863700b625cc0388fa9038a00b406086130ef21b9424882ed181e0b3c8ab813b068601c47d48491181e0b3c0e2873b0a8e133424084e50b6a1b3c83e837b05350d0e8a5834305350d8e3d18c58853727844778a3d05350d0e3bc912685db0bb40bd838d0746294a176c0c1047b4534101c38702f71e8c17640ab80b606fc0e181c5005a173c315817d02f617544b98fa90b0a040411e8c5f1922310460d8ba90a4602ac215850f04060e341a18b33248a3f745b7813b078e219a1a1c2d70e9204646bb90870a9a0fec46542039882325c2f886d307361d14870854881572bd405580a1040508f608089731f52020c1a1823d2522029a1a1d1e110ce080c1e58b7c85bf1f3c8f291688333214c464405b80b6020c16f8c5919220d0c1c6839f074606621a1cc6f0a4e05bc1a18ba322ae29ec7f58be5060209d46f18415080622a4259882717490d0e63783cb11563fac18042df8106016c31b87a318be31d429382df071a0e7c1d18ba906732ccc9a28a8085bf31d40e181c502de0ce45d4915715021b5c16083430d7209142e48ae1115222b4803893910e6209c40582df04620d2c192814b17d605241b185390806104c6b287671a990d8e3478a8102962fac0a4826b095e07a42158670868705bc195cfeb06550ce663a897b0b5616b40b78feb02962fac2e188a9115a209c405902d20723f9c5708a81066f1c2c0cf9134865731d40a585c323922faa192c611099d06665d18b2d268a29ea02dc16f0c5605f402d8c59192203dc5d1875525621e441c688f7109621d41b6405b82fa016c3d18ba880b7020c31585cf0efa16ac016819924e60b7c11e87a30142016c68882028333173c04181c3038a00b43d1832515c247c467c82bf1e8e3b142dc819925be37ca192d2711fe90bc61e591fe85db31646488c3b18de2e8c07b920685bf4cac075851923c107d6685900f1a3e060467441578086427c2088dd11a3606247334109a52a45ea01ac66711b63a343a98c5e805b271c016833d006a00740018a990552288c56d8c8f0e020e9c642810907ca0fac5d1868916d1042684c8fa9006a2a64084800324120d04316861705d900d60dd803481c71d5457f8368806b42647d480e300ba01b49049257068200b43b381b1066e18dc0ab8035064a1cec16f403581060bc43bc81f51a2200d20fac78b0aba00d601a822c82af068c134870b018a0acc365825b059a1cf419590272122055c0fa82fd13650cde0d88333a042020a192c2e121f24242178ca2318b232445d18c6f15b60e347d1402d837600b20a6c38d17450346068814c84eb288c6378be503e229ea0fbc447207501fe74e8e0903123552016c1f7213201b492b802d036206e40da8275003a18d40a3903100fe45e413ccc59182a2e8c5b48adb0f86321213ac02d047f3ec404141f7a1321dac13c41e595c20f245d4410d8c0e08fa03ecd4b1c020624748402d8682495c0dc802d04d20bc40fb81b5213201b41dd82791f52154403e86070c6e401c38581a3226a0ee49228fc70ed501f639e826903ca01f48a58fe9200901f60f283bf077a0b6c13a402d805a0bc42ec81f724ae0e1c0d881b5064a18dc84c920900da0eec13c8fa90aa201f4116873d066e04346708944821b0f540868c91066631ba19bd15705ba3eb2086cb5b0e3610447b3407d8ab6185c248810d0d8601f2199cc5922462e8a198cc7502e62ea2192c2f103ee42647d4860701050c8e1e88ada806b10ec01a84a6805b0bc42ae802c861f31646478ba316d223b461d430198de17ac5f242f183ee432c04141f78c5a426490482791f520bb4001855b03ee185a176c62d0c6a00742c29031153248545118c5918de30546428be50eb2111c2f5903a85d719346d542e982b20ac46ee42e1a2960b8c16fcf7d07090b0e29b85d680e701cc035851c85330a6480142a18c960a8215ecc490b0e319a153c25f092d05560a781551b690a8e3238e368543191c738428d8c9a3aaa140c69907b509fe47b917a84ef149c6f1427394b6298453d42598f3a30d211fd2f924b502262968605011108f63729198847714b42b240fd814203f2116d28b1451087e3d18a0a840f0b5c1c491de83c31e7c62941dd814232420e4c1c90cc1009601289ab14ad0756039851683931904322863d1de5020e3d68082836f229486d407b80f6134c8ed416b814610da0a9cba9036e2dba0a8c5f90bc231f20a5cbeb0bd631d20a4cbeb012e2a02099cafd14b60e445bf411b8bc217dc5ed40fd97e213d461040f797460f2c64840ef8a4a3eca073c3e1059503960b987bc801b) (ReplayFast.packedGroup 6 0x23aa01cc19d0072050462080bd18ea179c1c687ff0662317c8d9801302f644dc05b8b6e82f7310463a838d0ffe402c5994141817a00e41c6817a824f050445b40bd817a317c01c808300264054648838d0ffe1de45f586d5024e2a040a48249058209bc4128fa720d62dbc89b814918822ccc1dc882317d9049e92686e718822fac2fe85230ffe2ccc3a481190eda1da4661833d0d1e221c1568ae104a6126c60d8699024d02f61b187b3002602f40f283cb226e1e8c53d8b6920d640b447f917b0c5630520f2c0bd010604ce1dc8fb0817b02f401c80830266490492686e704a6126c95887550f22067c47b87a301822cb2099c0830dce02f4129849b0072004c1f388b702660d441db880882670f2c95887550f0e1da43c885d9033e1a3c47d88f30a4622ec6618b2b0b262c22060c523005902f601c80c1017a0d8a060c65b033d02f6041901503f204cc1f78755018202ac12680bd059648f43c888fb11ee18ac413884b0a2a3d0c1398397179213b45a740bd8266030401c8083249a45340cf8387017a213441b87a3165a0e945b441338072020c00981f90eaa02ac060879103ca48f489b824d11ee212c47d8827253604cc46b8bc9148d07960f28fdd0b964c6a0f2c6e7018207920fcc7a315b507963c385d9229a0e1c0cf852303ca1e8c59641e5a586330a0cfc7a3187500e601c819c830f17040c385c8833b4a0c5d4419982e606620c6c5270162234a0bac2d70e8602c201cc039006905860b9885302e902c63bb9318809b05cc3e84039871a020c0588feb02c2317c5b78beb078e0134198803918e901367f580130c56181c81090e50476306c0ee85150a1e1e2c0e192df038a06c4026908482c3020c8658feb0c0e0c8a080c1610f1502c604180131fd644dc3b4876d0d1e0404191833118ea052c62f8c9117d62ccc29386d505ae4b4445488ad104e22ec446880b205a08f481c917106e22a0457083c50802090c35888170e3a322c05887591c8619ea0b3c3e704a6273c9624101a042181c7e4823a817b3fdc46b8aec8027040400e86350b0a004c31680bc8073149c01c41258c6a3052084cba318de05cc08440138202004c00e91dd0eb5042662c8c8f174631bc3a7873f073617b42938109165a1a142e18be50f820e647c98a7a8213149c2f6839b05ae1a9c44a87be818303040f24101802600d68f3875a80271614009801d0c6a18b405e803481f3446c4b340cd891e149c64a40bd8552288c62c8c1518de2b6c2478527017a0f948188795190a1af43ac84470f0e176481d40bd974605340b980a1849a02261e48bce80ef40e47f28a9c80b72d8c5698c6d0f86302201ac0130c5a18d400e85851446316460a8c6f191e17b42939167091e229c3e0886511e200d461d87450b2203bc2a48a7b023210ac8838b2c806b0e9c2f691670f8222b481688a9117616142d685ab006a2e8c1f2805b17ca19e438f90312076111c642405ba04643b43478593190900d61d3896b073205cc4b38a7b20722da40fc8adb00ee067c05e82f6805b1d241034013845a016c016803501061de40448fa900e20334540801319220b44160831b1065004e02d80830112004c0848035019a2a040388fa9005a324416882c10086059c0574013806a0334044808300b62a045d482490bb20e8c62080711f5200b464882d10582028431b861318ea0cc437291311cca004c454822b104e1fba050cc911f5218ac3048101029202bc0508d42819b020c37391570f0e022404180f9006a1de402d802d175203345d4838d0bb2310431b861318ea0cc4909913115c222b48169038819b32441c685d90ef2317c31585cd0b96182460d810101422fac24480c90daa0254256886f1f4e21e448e8447191640d439e8ae105a60332044c0350106016c01685ad04062a041768089033a49ec7f58a8119220b040a58149264206346a381250ba60b2a0cecc5f18ea149c5408c9105820e8c5d4824906620caa044cc910c561814044819d0142052468685291a490bb63bc8c5f0bb2181c3088c7517d6149c6f188a9115a209c405902d22d22b8411e83e1067108f65d483311fcd080e01a80830dce1e1c2d585ad18be181c308863718ea2fac2938de3115a40b48ab8c7512f62ea4198838d12ce40e45b78ae107ce0bb2093c593191503068f891fa806b016c01680c11f5201c401a8637024e020c084915705a2401c91e88330086184c0b3c4c7098a029c01091910fb9049e01a80c11f52016c01680830ef208f4093903d0f1602bc0b083d90319049e30982031fe1004e0388fa90d1a059c0098127113d03e692691a6806b00d480a808280370f5c00d88d6806b0304315810100e23ea402d802d006a020c8ab80af05a2042402180c901f20f8420081f4821346448d34035818218ac08080711f52016c0168083006a02bc16881090d1a059c2da848521890426085804301920e1c0588b7d04e630545f280f704921b7404b8415195a211201ac0830ee61b9c8a6924d0f0e0e1c2e68109206a1e8c62c8c3b1746305407b8b2d2486148c8bd82d70e9200d447c41098f4631645d18c1515b603dc0848b2c8183020c060833322ae1e8c1d18a7a86671e8c0a640c181063fac1998083018216b402d833707c2455c1a143378ef200b419b833906871e8c62c8be515b629ec3aa82de8673))) (q (q (ReplayFast.packedGroup 6 0x149c56d80a1182904be0b9838d0a4e1da489b81010d1e17642e188a9115a22ec816905115b2164c55d410d973231bc6368c0915a60c7c3b491370d1e2c842c99049259d033601c862d019a31645c88c4f0c6a00e43808c010de204345ae8967078e213c417903107da2b347f782010fca0c7a086d3430071033601c8635007218b4009810d078a0fb4096875b0f6a2e8c56d814d182a0334637412d8d321da2092c27703d6170203bc38d02e601dc42887c10b92170c24785d9207a27f2086d0310071042682b9166817b2e4462b8689159901de0bd817300ed020601c81090c5a02043ad80bd18b2323c6378f4d190a04942f685270e9e111c7de903b115222ec3b18592817b020466240ab8dc208ea040c039021218b41f286350156020462c8c8f18de30ec60a85231f0e22a445387c11176224c4788591206229ec64288d50eb2111c3b886f5165a15d416982d5040204b419d8b68810300e4084862d0156014431a81410f5e31744b88c73187e46f460c8c890de23f0c2478759088e22a4453903b12da21fc45d88930b12136427f86f50b2615d43888223086a050c3f08081053a02ca055c109007218d43af862d07ca14f4055896912ca31646478c6f182a149c2f6848f22ce22a4453887f1176224c05e8b690eba40c464286f7088e1bd42c9903b12da13642ba822308e2034c097903e817b18b46378635182a149c4b583e505c6098c0f2914b059a043433e8c848157042401c86350c5a0f9405587af18ba31cc5b68c190eea123c0a08c89017a2cc416e88d514fe1b5c1c78adf0e120974457816f038609cc15b8a25115102f601c863518323174223862d18e6149c4ba83e505aa0cfc1028adf0e1209742e98149115202f443f891d17d108163ae8205079a1ea437a414984e63ef40b7849f04c23f3c1c041419e9a00e2055c109007218d431683e50ef60b8c13181e521021cf40b782cd12be043405587af191231746398adf183209cc2238775091e22a443f88bb225213642c986f5053a1c447e8410d841e06fc19d410982120f7c0848141244602fc0a4810d0f5e2e8c5b483c7048505260099137028104260a08039017e04245d3810d02922db431a8c7302e609cc456902d12cd05263ad8c7302e6323c62e83eb0c6a306413988a911761a448188c88821b2e9c63981730072488c0868b6d12ce21443e0826e821b2e9c639817318ba0fac31a8597183209cc0868201042222a44b78c888213052405f875b0f5e04220a4c2ad02920aa401c4149828202fc16187af02910b0e0099136855b1ebc5d1426f8c6a09ca121cc3b0bfe0c3a0bdcad31fee2d8a0a4cadb16d231bc16c83d30c49050601c82a90c6a02fc8fc810d0f5e2e8c5968adb18de0b5c1e48624821b31745d38c7315be30640b985270143123c05040bf8c5a00e205bc75b198a4772055c6f30dda2b6201cc22d007204340a086e51faa02ac01c810d0282052462f80b702f631d45408b33073e1b940098c9105823fac62081190c6e124460782cb017e2dbc3ae82d5067e23ac659928f197902fe57087ff15020b043bf83dd0fb20984363876d104637cc2018dcf243a3dec05f8859133d05ee4bd8605092a182416183e101ce1ff40bd40b796660e7c1da82571f3214642db838318ea31048d08b6f05a6046465a875d016d07ae2ec903c829302ac01c8c5f021a05040a48a8119220b040be817716660e7c37281eb18824a8c08c86370922303c57082cb1be20ddc6f983fd08060f346f78dcf16de48748a584210a7507ae0868feb028105260be8c7516660e7c1da82570a323fe462092a316de046465a875d05aa02da0a0c0ab120104360558c5f0072004c648810d18ea149c0419157150205241d182c102822ccc0f591e70eb6090c2e9916b0eda1da485c928100d63e040b480af0085090e6488a8117d631d42468c5f0a4e052c57092c9120a20920f5cc9115020b041d1814917d6043463a848d02961b544bc897702de1f3444d88a9115a479c439882710162ebc256916904d614e40d6850315c207ac0e7840302320f8481f8d6082830b741d987c924060ab2086cbeb19221b540be8083021a2a040a483a305820b845999021188205042fe8b6f0dbe0e9441c8873104e40348b4826f18362b84121849a85c30b741d992111a120ab61658d3a821b05f41da825711ea04348d08b33188218ac1cf811903ba3f7a13ac48f1ff6459a139cc5d18e61f4460c423d8a4e459c6f18bbc847710fc3ee4229825a46aa055c039010602ac103d19103f307147ed40ab810600e43d18c59165a1d5411d8c6f0a4e081c61d91570232179c11e86e5015607e45b482d5079e08a43c841f98dca210c1ee82e3229641f409581f90ba62004607863683f32b6c165923d03f108f630990ca840f31bc5968feb22ae0c045f28a7b1bc60ea445488a7104e20fc8b48adb040e2da406f8a2f12aa3052103d15714f63fac5f2809718de25ac13181e5229605bc13a8415040d08ee3aa877302fa408461d81410a461d245b483cf074a0b5441a88f32566216a114c8f911ee483c114422b90b20cea103c521059a226c3e388a903d22072055d2b10156080e2488c0e83f30f446f941e587ba0b8c84082e082f705f43bf86090376208c419414187ba452c2188536817b22a445d902321da1a3c93740b7867e) (ReplayFast.packedGroup 6 0xbcc41e842d04a2093c14d83a5269a05c402041998dbe066211ecc1120162c32026d1b3162e30e45fe895705ae05cc247804d0de205d461e813118861f2c45b8a6c842b1ed4625420f82e6179c1e584b282832fdc5828c0502822ffa0ccc8b70d322312060c0c111ed05866058c0314c60f2c0cc412d9816300c58583cb02c104360098721019901a60ba80691509022602688ad205a26440ba8967193e22dc5bc40699f0a1a2c212924e80371c84086861b003601a45608ad71592433c0b985e71152229c4568827106e202c816838d05362a5c92690d914863f9c55940698112436409685e7042a1bec5588069041e2b3a114c38d0796448a10ac38d07960852096cacb15720e341e587550df645ec47d88f7109603048a88a9121b2493455692ad1475022655a8ac5025a2b0a00dc61b021a1c8400d90d90111088e603822918210226111838d01123f8c63f422998462c343a786b284472ff46178c39009a22b48168c3902e63ec41c390388037436400d40e58bce03920f2c79f164d05063a586b280374a7c390810d0c360e341eb824d03ca05040728c5107ae1d548bd9123003623dc425915107ae45ec47d86fd17b64ab4980414183ca0f5c1268141044507961eb824d03ca08a45e28c27091205cc3958bce84530f5c3aa912300362f1c16f822884472ffc7dd8bb883cb0f5c5fc81e517ed043686c810c84231ed4640410d8c361c84111810d0f462b045688ab315d22b5c56484f70e9e46cc3a0858b17561acc2fd8a4323a22a5a086c99704220e34086423ba59208e6414900c84230e34108422996224934534421187ae093411486d50422096411c879d18a621143aa917b0a461c8c39892cc84731e74606421182e612342f582110cfd08a6114823902e61e742f383d7049a12a43de8c0484731e745ee42298f3a2f32111c61b132e1c843d1838d021a2b045688ab315ae2b2411184f72366178c5d588a3148649346618a96821b022436a82bf045213dc08688d10e3a1a3c11c88110bd630e211cc10d10de0a2421590c4845330447f18bfc8447088c2f585fd1589088e55685e71555085655b9123157102261268bc317c22f5c0b98527091e022203bc74f00ed084639180b0841f1d5485842098f462cf2102c7a3188d08063d18ae483d70f2c1b940e381c6320a0f2c173095103360098621019905ee2ac8314829b0f444974149879e2d1a097cf8504524552096c04d0f8223f41e5917a81af0a7c89440b18e5e1ca439880b10b8d00f616b803c819b004c31180cc814302844b340cd819a04bc09680cd819a035c0a48ca1184a26545db8ca702ea05346414175888e1bdc3ac86670a4e123c02688a9114e21fc45d889309ba136427f85930ae215d438884fb0d2610d462281430fc20944059414d8c36004a0a4c013019a035c3d780671842327422386f70eb2261c4c5875f0c3631fc29385ed091e4cdc4b6903b1152229c43f88bb112613642c986f50aea11bc0698223029e46d206bc0cd0f361e8c60f8c9b1762004c30d8c7d009a1f0447e80d68283302c5fd8abf07ae481a066c0cd025a04be05c8c6a825b1e6c092c7a318c904263cf8c2c819b004c0669309021230945db8ca70de2186c6418173091e013445488ad10fe40b48288967131e2bac5bd8a8f0e0a0f9c7c2821104a6110c34b82b6821b3e9c1e49151257d03661f4900d0856036454741099252019c984861b0f5e31fc2f681730d4e41444b38ae704122dda083c7af18410336009879b0199038e3d18c7c819b03343d18bb0819b186c3d183cb183e038c63e40bf8a360132050d033009901de293817302ea013200dc393003500f608c90408073439c34c847319c216bc2878239020d004e01c863500b6284401c8013007a28041f28a2301423d340668a20807b016c4f58a01142200e40098a2300ee288401e80bf019b0c7c3ca862d0ed21af450b868f0f0e164c2ec8108807b0fac1f6803c817f016c050c321144502063ac85970fb6491203bc05b0026288c096831e80b700e431a80a10eb600e4040805b0c5a0f948ab9031202e13ac05f8feb00ed02fe3da8c5918de2b6c60a8c8514f60c045f287750df2459c3338245141a22a2050c0390102016c31683e50ef6004c80b80030c6a1da489e8fdb22ae40c43b6923d05961e5434782410d7a1e1c2ec80bf124a033405e80a118ae2d74566890b163102f630982991f36131402181770a760892050c53d1fd608f445488731176028405e8593021902f605e8c8481432da45a98a4d201a0282066cc6d16c62b4c4858b20817f0f943ca86bd0f0e18b43bd914f05c6452c0bb81bf067608bc10a80290a76423433940bd98262f8c8068a7881432d5c7f58b4e80b700e431a805a80ef1ed461d405b819a00e400980a100b631645ae831f17221db4154838d067a02f202dc0a1019a020401c8013017e016c09280390102033405080bf00b6149c154807680b72e64154805a821b212455d40a1819a020401c80130c5a028462c8b91189e315c60081730cce1bb4247810d0eb604bc4708acc825f13ac614824d09c23fac35e8bd30f121b541c386ba821b2e4489b88e102022c6456685d922364b3a050c03901020334316801311c20434050812597462e845c2831f091e149c3b481250d1e404a050c10d071a05cc097875b0f6a)) (q (ReplayFast.packedGroup 6 0x2bac4cc87750b7e329c06c85d9186217ac6268bf5268a2a3c36b824506be239c65085a70e661db41ac835703ae199206ccca715d631ac8b388a910e6209c43f80d917ea4d1454786d7048a0e8c0a1826d194207a437082c911cd02fe1ee80be816b02d409282010a4e1d5403380ef1482123c2f383d10f9e23dc47f901110ae17240c381930f46105c623833d2666239a0bac7a317dd03be24788d511ea0f140b781b6816b04942938755016902e601e80e30036004c05c8c2515d61bfc635848f0a4e2d0c3ba8ca7073e0afc0778a8f07860b2c36b8245197e23040c8827481df16fc0778c310bd631340e78bf481df095c5758ca7057e2d0c1cf8c6b091e149c2df91671152229c456887310fe219441b880b01b22fd437481cf189a05d40ae8749074a03bc7f68ca916f6161421583dd0fb205bc95181a9080638646f9921b0ca6070c92e8d76839f1ba44cc805511cd066683e81e481b3329c48e88e7088e036465040b9807a04943aa80e30a4e00f400980b9020e019c2478a4107860b2c3d18ae515121f3c1e888f71e6240440dd81871d850646454862903221722083c8e70bd6179c3d18985188e2fbc374805481731d540718527007a02d603391ff07a20802033c7a3183d00f6071801b002602d40f5879b0172041c99b88a9114e22b43e08873104e20fc40588f100ce1f241c385ed05ba1f540b783e111aa1d7c3d78a8b131a17941d78c490e3e1c9c01e85a716ee06644c58987151605bc2f68bf10f9a025c5d784270a7213e40e784150826100c13583271ac2087481f41998c160aba05ac0e30036004c0f5879b042202e408385ed266e1f0447880b50f56066410540b5816a1ebc57340b5820e4cdc3e088f1115222ec0cc80b514a2329454285af21ce3d8487c40b585ba1dfc1ee8b2306a244dc2cb8699016a07ea108d3450035083e1e686f91081082e574873f075d066624785ed0eea1b6c1d781990e4a22a47de41eb8026038c3cd80b903d61ebc59f41eb8bda0eb43a38107266e19e445488a70f8222ec43288f10756434403386d10da62a2c5f8898d00aa1e3c624854f085649b434786990b2632720ccc3af0e463e7a071c0130332186c07141e58c16169c999908306a614420f0c7fd15ce2fc48568a8a8333004c3cd861b0f5e31fa066c0cd1bc500f616e87d502f200f40cc40558b4e182c02a843f09a106f61f0825705c6098c0d987d9031a0666166914a831b1f1c105827d037a09a20bacb430e8605746268c310b1603ba0b8c0ad015e150400f826300d6412a0b0c7050565050631080128037004c310801a826309245e4882511463e9c474410d8f6a2fca084c7b5151503368e391688183190c483409b8f4630e203bcd3d03223a0a034c7a31901006e0098623003601a45d98013019a006c0868069130201dc5c98b87171a1d5429385e723fe0f1464988a7112620dc43280df07ee0ff45a580bf15ee04643a48fed0dbe452417c40778c362e6a034c10d0036033400980770f4601a203bd0d90f462e2c5c18b97171e17f430d8b9f1f8622a4439887f07d224742158447117a4312034c7b51769006e0098623003500b630f916880370334009810d00ee186c016801b21b249340348c211892204463f8173219e22a44568827101640b45458fe717e101a61c6924d05de1de404d86f1016203040b990cf091e200c4568131205a259c528806914e103061c6930517c20924160804c816330e46178a6d17a2149c541409b98222ff45e18a650bce1c3a03bc02d0c361e8c03b809b016231440b985e70a4a433c456902d071a0f2c1b6872d23fd02c637d820f016102fe89b92450b0a15ca058c6fb249a43641c683cb22f623ec47b884b22a22f6c9568a748137493486c83cb0162309c5338bc502e6440412485eb013502c68bd80bf186501de9268160809b17f411c8bc8807b0f9c829402d803600f430d802d009a46c403b8c07185e31a462a8b1f26221acc2f390cf0232229c43288370a961d8417a407780ee088c1c680b102e6179c86788a7115a20dc449880b205a0a6c5a08967219a2bc422184471f0a2ce2058cb2919020b5c08c83490f0620ec447929f1b25013601e861b005a01340a0810903c205cc2f390cf01121e7c58e4089915a40b440588a7106e0e4c14d404d807a186c01687550112013429181e50bce0bc40584089807a186c016839305ae02243a4817108c61d541e580c122f505c63aa81730bce0632044c2d703d61e7c61a402d820217640168b3f005a0e34624900b18fd00b6044802d16363144096c393201500b6016838d0796448c59240b184522c1a016c0890a461d5409683cb005a09fa044c08917ee309c587848f07960dba044c08904522c42044c3930796448c619404d8f3e2c5201ec01b0f46186c026803d180e30bc6348c55163e1bc445086b302e6433c2478b610e9a04c463088b714e100f68d88077044600f43da8b40807b1bc43bb8393042205cc867848f0bce02c4098803d01122a3203bcb17189630e45fe839300ed013686c8101071a17640268c2f18aa402c58f404d871a013411e817112822ca45818175219e1c3c59c88ad149622dc816896715e105c61c691b3047a1bc414a900b12c22f8436a84891f620ee40cc8c79088e1d643a482d70eee3a3442688050cce0464331873509be) (ReplayFast.packedGroup 6 0x3bbc2b78e36822b10043dc8647017a3b348ab82ca821b00cc3b482410c6a18e428a82a903a2249c1ad892500d645b484a8e1b021a191c151856f1dde143c22d84550bbe159a086c1d10ef63b342008b370f26071444c8c5a821300cc31c809701c6184c2ad83a12189041e2008042817b18e45be83c90179038e080878707ca4432066c3c707922aa454f40bf96fa0f2455480bda31e470204bc0330c5a00f43d887b903a218e40198617131218d428a8c6517de31f460f84f50b763bd40dd9348811307541a74039a43a05a40d24033807200cc01e86390ec900e601987a5007900ce01980391f61019e02e8b3a80671e9434187a500ce00cc0e88779073e1ee4633898d18fe17840448bf1206e22a445388ad10e6209c432880b12a231248ab8a8b03c2033436e809703e2468c2e983e104ba3084186816f022a401c49c842b0faa437413082311f12274c3c28f4e81131e9403387b918fe1784633839f0066074431c87790dca40f47f5878922ae31243c782bd12a219d444888651842202c4588089035e193c3fe82cb012a13cc44f843d104602f48178dfa81131b941014067811200cc0be81d10f4a1ee459f839f202a40848ab8bf100ce31243c78a8b12a246a48d1409b95260d3a019c03301131e9425e40338f4a1a0c3d280e3011202c431c839f0f7204045d98bf1131a31fc30982d70a4e05cc05f8033187a2a2c12683c715ce2ddc08388b7184216ec7c740898f4a038c7f5809b0d061ee45d98c7f189205cc044847881373fac2f085f3013630ca071c7a50d0604343d281d1202a04241cf87b917662fc44c68c490f1e1ddc16b895101c6222c4488fa7101620f496791a3074a2b9c545812716ed04363038100821317640804107a58a127424c877902ce3e54298873c81ff40cc1a340ef81de2ee42808c0281df13f48c340e7966a3f0a06cc75901b1038e31c92431892199c3ac856281b3111c06140cd95163e945f840c3891e459c81d88a90c8e496205fc3970492025c36e8f8a816317dc2f08be080cf17cc2fb8bd080cb1f348ce817080ab1a7c86440419e76034478d4039807a00e4865403b842a312201cc039002600f4306860f0bb2006c30d91570076010463880b1262201540328c6715062f5a032d167114e21940328a830219019603383e280ab04245464041828200e46388c230f6a308201dcc712646320201cc03d0026006c0a087850c1a183c2ec83870c36455c3bf8823007200ec02087a3222e037c7de88a9114e22b43e0887310ca202c47e8065017e01545808bd516a204643aa917b0f9e100c55890ab035101563bf80970dba015418640bfa22e3ef43e088fd115a202c06f8c2b17962d648bd8097019a100c56390ab0355019688b8a49018629aa020c0410f462fec88b8b0b177e23340668119012e229c55f8983106e09740b783a50fb22d52020c7a314c500ee306860f0c36010406c80bf0f462c946288bdb02321d5404b82df15aa09742e9806518ee111c0718b6504c6452c056803b084a33aa071c3a5190e076206cc7a314e902fe3d18c3280831e8c60540398efe208c1c38041007202fc058931101b2025c5418b3f18ce1e3c8b38983114e03340b7883715ce0e948b58b7681b34c445eb8b0322ce229c43280c380aa3fb2058c0b1189102fe5388a5d1516459c454887307d20156215829880730e1c3bf8c21161a301c5e18a6517fa04641608097130605bc02a919d02e2458c1f083dd00721c3202ac119070e32ac67182cb01ce01943ea916b19d20b4c02a83fd11d5010653b8c11165231fc62a896117c230e416080970e92046411d900d2366013456b887110ee1adc123824b00ca219441b88b9101620ac63c8fed074a06b413586f51d1a10b407f8040817302b48ca80ae816b22140c2819b1a0900b636e8245005902ae4ce8ad480cf1e3c6c940558eb21d745b8403d8026188400986230036004c071803d016a174c1f0806700aa0b743ea816f02f231ac2938c25091e172445488d5151e329c5418bf511ce22ec0558999050102ae4cc8ca10b261a3c1ed4055994e2d0c6358c2513320f8412e80b917ea01541e18381216e3e6c0ff405598d630945a180b917ea0e7c4cc86e901562dec16a80bf114e20dc1d28c4d00aa182c6548743038102fe3748c6b184a123c293899907c2174c2df91670b921764618816f189a1f54130873b1dfe21b4357870508b605ac061843681572d0c05c8bf5073e1bc4247852713320f842e985bf05c645ac0d980ab02de32a42e481991152229c4568c4d02ba063443f8865101630c43a4854f1f9e06b42158705012a32842698447218102e6378848f0a4e0a542f58de309ee1b5445488a70cae21cc43f883707d2247426d845f08861114223893319421f847c2886116f60e9421940ab8e9e123c293916b02de172445488a71176224c34880d91941019e00d80b5007a038c055812505ba1f540b785270eaa019c24785c9114e1f0444988fd11ce02fc3d181d916e902ae01e8125007a038c00d80b507c2004c05c85e70bd6041c1e1837d02ea02ac10240b981c6149c01e801b016a02e403383c303661e8c06f8b7481b30b8c09740b98eaa149c033916723fe22b4104880b073e1e8c06f8403130a2dd48b581bd02de437c10240b5807a038c00d8013017202d46358c25091e)))) (q (q (q (ReplayFast.packedGroup 6 0x1430e8be68147001400a80110c621874313818d022605e43bc86e703061e240808387001a17643b481910c26028c09380a500c6120c23f80c9099a191c6cb80dd0e36010c8c5827d0f8d029600281830c3a0054008818d02f21b9c3c4800d0ef2040431386310322028c30985d9070e061c1aa8353025a017405281cb052e025a052c145039a045c1978329102607b479f40a3800a189c30e8613001a1da42ec8387030e0d541a986310c660a1413d80a50972028c3678d691292064c096c187000a004430e86270c6604b20c9c0630d363cfc3e3870c825b3cd409687a5032504b64b1894b12b204b44a14193928e24ec4a98f3912b906463b4852b258e266c4a4418d830e05940bc8779216505d6002813f8c3a05d200ac0050c3a061c01c80050c6218743138633030e05e48ab86e7031a0d7449380650f1204041c3800d0bb21da41209281027e0644309851d0326049c0648647002a03720c9c4c50431064629592c71336424a0c6c35d251e05949408ae283171e24006876c830f05e400286270c3a060c84e876d001a3b6c3c54183800a18740c0c633006b19bc01a40b78cde02da0bcc0050c66187404141758c66230a007c00f017505c67f889c10f15049e0938c6282d719343258d6b03060a320b4c7370a56208a068ce551b4a3da478f80d11e89059e70d815d8c96065480c40b98192191c3268c6280d702e47f5806a825703ac095415982b2063c0d08dc082b333940c58d06829732e465b8ccb0b1a3322095c053113104a60f1919a816302c40a5406b825604a403584b682af3d9474d818f1aa505360ac814c8197356c0658ea2828f094c0a3828e82ab3d1c6d38f6b1cae0344790413f828a04fc1ad415187720f8491e414d85620ba40a78dae824f049c67781831b91049e0ca81811a1d03be0778126828f44d42858268824b049476f411f9dbe047c750413d99b604f46c640d988da141444e80d882870aec53a41418d3219b209ec1951af504be7508d5903123832093caaf1db904968e78ea0823f060c6ac411b82e64b5427e8a5e82333a7c70581891aad04560c78d24822307bc499410987960532083c64308ae11d4284807a81fb03f40ee40ef81de06140cb8dc681df39c40c58dda81c7166c295815f02f2074a020cda10082394206cc46d0b29011e1c6856a8067046c180402980de1d42005cf751eca0fe479d4005806618b401980470066001400580d907da0f94088838d020e0014019802901c503660058033023e041c00280d922ae405c08a81d1024a0b2c15d8ec50f7203ba06cc00502220e34083803301c60aa4014c5d90f720462005c005006618d4470812509c20fac81881d10c72047c08380e30bb2002c0889157005204541658feb057614540848eca80171bac81887b9001646ec58d80d9164904963dc8a94823f00cc0238033020e000c3374107807a1ec40028107007904660778b1b15de2c9457b82d91f5d04563dc8a4882231ee457b41098c722bec89641078f722cf2029c0eb00a648ea07dc07d00aa0fe403f40ef95de0f3454a40cb8312383a05ec6151d76356c0c48ea2800b00cc3118005012719bc02d406580da2c4a02acdf11a760624740402d82c642ca002c0330c46016c316863501260fac27086eb000a000c01640058066024c27086eb07d6188c02d862d0c6a0014016c7b90f6205446328c7d2692036460f40058066024c1f59031055200b47f5800500530fac316914b229e0b8c088853b037e00a41158334800b00cc311805b0ef600b47f5809309c2208c81e8ff10d8e1af41f59031063207441548635077201543b48065098212ec902844d09060a3c11780970a3a070c0df80cb000a10046e78ec71d9a3b2408f8e2c800b3ba47628e311b123af40aa8004812f041c0fa40658f72074470d8b3702322b1c1e48b8c80ab3fac1f5862300aa430c3b58147027a16d202ac62300aa0192049c0330c46016c31682a90c6a024c00181bb0f721ec460f8c6518fa2dd457288972691024e019862300b618b41548635073e1ee43d8809302a2307c6328c7d16ea2b9416a83cd112e3ebc9a483e51761024e019862300b61ee40e8862d055218d4016877b1fd6024c3b68585234e3ea403882cf017a0cfc7608401012e0f9476a4097812e030480040bd96ca2d5433a8b58812f374473381190d51024e016903d0bb23fac019862300b61ee40e8862d055218d41cf928f124e01943b4928100e6386c08c8c3318562d64563852705aa0f3404983e5166d024e6198b8d0d5230f2032c16d0b6900b6019802d008f188c02d402d806618b433787b903a218e404b839f006618d400182a90a2a011c5ea8c03159e3144077848d0dfe1dd476e8cbb005a29bc1da8b9305ae0f2407f930a808f00cc31a8639012e000c07185150c26176415487b903a21dec084876b21421db4859855b0aa21cf4169806501f60fac2708047028e0b9417390310d7a1b1c36281bf038e0a1c3c484070772024c196828507fe02f475a40fb8c7214540e8839f2002045476e80fb01920a141dc41158c7204345be80cd1f5d019615483e522ae44f411280650596055a086cbdb09ea302a084c0330c6a18e404b839f0006038c28a8613055207443bd81091eee253408683eb06aa40c459b90b3080204547798ecb0a8a462c064845b037e) (ReplayFast.packedGroup 6 0x22076c78100ed039e32880d881c72a841e38aa681bb0f2c0a440d98c46004600880d90c06041c0718a1e815726740a180aa813b3ec418391b68023188c06e8c7101ba004408380d90c1e18342ec8113226e087c30e80ed022e1d243d18a1313da1d541e582d701390376083811101b2183c08389ff14661b543068a0f002227c42ec80dd01ce44dc4ea87690d3228b437686210c3a28143338775142a1d6435a827481cf28cc30789ff0c1a283c4f28fb1070e1b542ec811d04ca039c983411d93e2279450789ff135a491c83541178f46274204ec525013a42c2008c107002204566388111a64a28d2008c10701b2183c3069157022200444ad914b0ed2330406c860d0c061de436f82988223183c08a85d90c1a0444089c621043e149408941118bb2183410391571466283c4d689e513aa04441ce80e7867e194c16a8749091a18743108a15119a28143ae88a9114e13dc0738873106e33348e184aa822b03b44ff41138f46278c06f8a02820f041c03641118daa1b74545403b98e200ea083c001040e0362072c3c701c90406160806a81ef0e1c3c440ed8f4627ea071c7a31435037616b82d913aa44dc4f240d9819a188c03b40cd8c72187401e40bd82ca434c39e40bb846a34da03bc07710ba28da05ac28310d502964e4818a813b1ab43554097829e04d2049c5cf126902164de87e680fb26143d8896a80e301c4168400d8b3a003203bc7a30f3628c2036c6390c3a006a035c397026101962ae801480ab06040494051813e191c00c404782aa00cc10d8076807f03345be403985b648fa016c0b51101005600a8f7702d60a84323811480333a9c6b081891c2d005608f834d03360614687400f8c02032a002c15900f900060c380050c4e187400a800f1f9206c4000801106ba0194071813b02f200640068005000200440c3835d02f2003c00a80650276249c0e181c503623f24318861d0ed20904016878705a214749388cb1039248f2016c005000200440c3835d0ed20054032824105a2001400781871f920004008835d01c6189c30e81b1002a019409d81790032184c3bf83790afe06fc0a6875f124e070c0e286310ada14740168039082a100c6464039823a128401c840102723ba484280d880733b347658d871d92135c06c402d830e00140008011124e0194318861d0a3a003c00a813b03623f2470d815d030e00140008011124e0194318861d0a3a003c0d881c5169a1004013cecd0c8e3b2a00ccedb1399000600781b1030e3f2400a80050c3a189c3198019077200042cd8027139a3b6c0414027800a00541dc800f0c3a18cc3e68ff10105000600a80470772006400781bf038a06c40c38fc9000a18c430e86270c6600044e680831fe2044c309400187724cc4321813b0832021442a8f3d00de01740328f3f1f2a3ddc000894908ae455491e4019802a001430e863307723ec4461400f800a18740c3800f0032009c3bf80111f5600e4006802c807300140c38019004e004400a876925023e040078005030e009c3bf8fab0022187401c8043012e003c0028187004e1dfc7d580110c3a005401f80390c62049c49380650a3a054432380c8807f00140c380270efe3eac008800f0c3a00b601c810a804f00640078015000a18743138187067a00b4006859b02e21964013402d801e0054002861d0c66061c0c683b9008e042c09781bb243a206403f80f100aa046438d864701ed0066002861d030e2f9c00c402780a202f200cc005030e01ac0078019021600541dc4019830e42e400f8019004e00140b481750ef22a1c1ae400f800a18740c389af007e001430e806d005a00342cd8171001d00b60028015030e0274008802d00ca029c05780210dca40f426287dc805b001401f801507861874313802c813b0054099803f002a001430e8627078200b605d800f005a185a036c015000a18740c3817500da01ac04e406d82da0d94036911d1fd602ba04ec005030e02740a2835c813b00541dc8005030e005401f81750a82073404e861d0c6602ec4c980ef008e0b143238124813b1de42958feb015e204c1b0406b80220d7201fc015000a18740c3856d254242e4947816500d60d1400f930d014e03b41b2859b21661dfc1e086591eee052a00ac0050c6218743138633030e15b4132801502de3f240d881bf0386060c05281790ef2455c37381010f12476c2ec8387001a09543b4801700f2044c30984a1022e09f493a807b08fe18fc083870d02be0a5416385211e6a00fc0b380dd08061e8c1d88ba9187a31d201fc0cf022202742be8d7d1c6e33d401f8e34822f0014313817922ae060c080861d0c6618c400a81871f921b9c3c4800d0226184c250876904aa01e40df81b10ef2476c36380a50ebe070c0e282650ada0474147866b0282041c3868295028e0c6408b8403029a044404e81371afa38cc05987df1c72150c234922c8223337c0888d70822f323420a8ee91baa38c47718ee50a861172089c7790a56064480040e382ee038c96340a5800a005431381790ef2455c051c5a51e7900b62959096802b0014318861d0c4e18cc0c380150022028c0dc81bb014a487440c806701e203a404187790dce3ec4080812d005a00343098113022e04a445f8949150e365c20f84cc82531cec79f8129203504b62cd8779005a0642052c0a3030e)) (q (ReplayFast.packedGroup 6 0x740379157018202a40028011143627ec4f69037115a40b415481148113019c05a407d80ce01f2037c633249a000403780719466019c03a406fa49a019c000807c809f019c3d280fc800b013c3d28004809f019c07c400580ce03e4002862d0f7228ca018cfa900e1001631681d10c56019c09380311f32145407e80051dba01b4077804f1a4a05f466b400580623e64002404f87460e3452c4031a02a00041db812703a218ac033804f0112189c01880ad015e113c011806f1f52110407e8ddb1de63bb42a187f08113013c000862b00ce03f41db81d100ce145469287b912fe2a2a027c12700020edc31580670ef2015c8ce8089037606c40958bad246e027c200804e8257019c31580fc82530bec3b641278c0e432a092c4111ed1047e033915a823b18d451940dd81ba106a01ac067006904569678122820300ec1f140b78eb207da034c4fd009b1d64061863d10f900ee3da811f022a047c3d18035023a02dc000924d21964364546860d0c062fcc16083a3007601a4080804d176a09141d987c915d1047608e811f8f72305a08ec0350c421e8c61140b7816e188c473411b87de038c477411985f6270a08bc2fb0e79044e3d287fc81df46743e6844f006203ba048c70b0121023612f808d05560aca00ec01d13a1035606a82ca81af011c01a40cb8246032c06b411193f6177450d410f80aa02d633780a88123024405a410d8c46011a01cc7390071026604c8898821300343b641078a564bb207dcedb0c2900263fc8461001103e6313801281ef120432e40d9937a0b4200ec01100ee188c0494011812600443da8c710c4628d2008c6df0f0e00740088075003b1ee4054801d01b103060608a150c462844073c7b9142503063d18a1281271ee4054407d8f4a02a200dc01b00fa2a8a00dc6390c3a006c091407d8f722a92036d24d0001019e07390ca802f005c0604063802e2bca030c01716e5017e00b829280bb005c4414053802e3cfa025c017059900ae00b802a805b00b432582a2805b014c72e401780ce012c000806d00ba005c030805f038a018c16780f70ef601f492680a7012600b4021805500ff0c24688876c80c7017c03683ed00fd017e07c806d00be01740308063224a24d4316807e81f3012c000806d01ee0f947ed807c80cf01b403340f780da01fa066c6cd09e101b602580f7000203340fc806c81ef012c00080cd232201b203fc07f129e2632049c63b125a0aec49b407d934601f203fc7b90f4625ea025c04b00fe3ec448f404b9236024c02583eb0f462482025c04b121e0e1c03f891f00be01740308063121a03e448183b712120cfc07b809310420fb448b8689024503e6486804b121e024c835884f105e03dc41083ed122e083c091409381f2012c02f805d00c2018c0498a07224903e603f90cb123d03de07c892080970174025806100c603e449088210c4618cc31a9017122e246c28e82cf122a244c48880cb01ed03e63d1891a80ff01fc31187b1122903de27e84471ea5035e15d89a881970afc09140c58f72004a060c2b50e7902fe14392170ed1002e126800a8023194400840b5a5ba0312054c0130c6608b204dd103001a3ea2043c551018101fe3cd892080a7193471c401d8b3a0072024c12b00a602d2019c033008f18cc0094033833e3102005c7590015009634c90e70af21da2007c6310c3a009400786270c6600cc020c7a318dd00ce958875b00660f2c11681730106432c7d887790dbe03dc2ec80a505f61cf42908f91187a23dc8a0403380024a2a012c61d0c6600cc30e86330c4e18c4007802516de1d6c48082db06a21de47eb876c804b31d460d8041192e011c6208033004a179c514402598363f0c456902d20d60092023cc75091e1d6c02480470065012663a83670bb228a419880f8808f1de44e18fdd11ca2a0451483031922040428c8bea80830b641e38625145100969268a80801f1e7c319861d001e00943bc836702a609c4019c00114510096275879f1881003e3af813e8017111c33387770a4e123c46c866305e621ec06b86a2800f043428084fd177500160dd800103621e64036823f000206ec0d8879900da015c0da81b90c5a18cc31a805b010e001c30b86130006002c002910b001e0b6c19d81df06d5001602b8bad0009003e02b80248017000c02b8bad233a002c0078025a43a442c46382db02f5003e18b8561236d002e005800f1f820c1407d400f8e761564188400b8136015c014879922160bf41858109067601fc08c852f0a62155c11780bf08aa0122003c057175a467404d8799000e002c185878b004a003a005c057175a467404d87990f1600943008f791d463cec6ad8f0516fa099c08d40078f323f64005878d24e2001c0238041007e00cc10d81a71e6d002e012800a810f041c06580e90152021c92440cb820e019c02b86c105160a4408781f3226a032c166925104260424088924d0c2d04462618601008104263bd92ea8083055c0aa83f10081032e3bd8613046648dc45988cf07e6032a083c8191fc2058c0fe8316801718040054005a33a0014083818f07e2101469e410787e210147414005a33a0014083816303b604241f98e7e8213063c1f98fb6820f35340c78e9281c748a407140078a7e001a02cc059020e0ff42008ec0820f01648e540e38212038a004c0d309ae) (ReplayFast.packedGroup 6 0x19c003834101e248743b6400780da019c03e8009219618d400385150976006c04e876c803700340124007803a001c00482a90596432c0e28633227a007c018801b00b1007e0368007000a00440df807d038a491400482a90f2a1af489e87790b4a05fc045801d00ce0b2c05180f5008e1db43b48b4d06b24b7c030807b003e100401b401f801218d40338047055200fa004c00921950056008800500ce1e940584009802a001c0048103239a01f4002806701f615643bc80bd0ed9005600380090206473403e92df0ed9002600280070ef2028c004807d000a001c3219331002a009c01680c70e1600cc0e2803b00de00e4020801f011e018c277926508b1010600280070ef23ca201dcfcd0f1100e6036801d14120d2a019c007001200c40368779000a190c00a8017004e1b7c048402580ce1454039861101ed006e0368779022d0056004801b000e1e1403680312636009400a4031800a021a016c00500ce18da012c007000a1de42d2802d02fd005600a8011003a0b2c012402d800a019c3bc80910c6d006e3c28009002a01f400280070c864cc4036801d00ce44dc094801b0386071431b8b4d01c600b438580310ede0c4c05d92c12572033411b40318e1601b41ab92671cd60adc03786cd08b2207a016c007000a1de406d401b80121e14002800700ce1de48ed84e50c6d002603e800500da019c00d8fb10f0a1db403a8613001212ec04e402581c60fbc0898c8c80131de40368fb100fa006c3b681170a4200143c28129000e01148ed83870c6216940bf808b00f2028c2b685d9002a05bc06781bf038a15fc012802d169a1c3406e82950b8622b440580091c3615f43fc87e30166362c32582ea80130044326802d0352191c778857d001204f2013c07d00da004489f811a8037003403e401580fa019c008805b00da1de40068015138604a47d8401580fa01b40338011000a016c006876d226e432c3bc80fb022e148431890cb0022001403380fb070e00cc00e801518362a0463a8ba916de09240724015a196176403380150f462da406f8c14802b00140338040801b432c0028067001a166c07d4007800e009c00d8067002200d4023801d05961c2401c806f0ef2432c7f892b50092489400a401b800e009c00d803900de004400280670062432c7f880fb244a019200dc007004e00e400e8f8100da00ec00d80ad05fe1db201dc067002500e60368011003a042c5049314804f432c0038039014e009c033803b001a004a01dc0310f0a007403382cb00da004400287790252021402d810900ea0ae418386130a6a14cc153802b04b6079c04e82a5096a1b3a01cc06700220154865803b004e00740338007059601bc7c0806d002200143bc87850062010c00685b51fd6154491280c9009e0ae401c805f01aa407a021c03100da004400e80b9025203cc06c403b803a001c15482ca804f01b43bc830900fa432c113876c80371de408382b8800f001c00d8011000a019c3d187b9004e39940238330804f001c3dc87a300da432c2ec801b0022007400280670806104c206804706622a045d48e810b8a39fc36b824906121f4c04a8042800f006c008801d000a019c01d80071d863fc40e88be514f62e8c0358c6e800f004403380071746003c02d4007a1961e142ec801b0022007400280670ef207443d2866f1cca01fc0218993004e3b2c2c2800d014a0aa431a800717362e4c5c38b7d016e184425c8ba101361c0404c40078022074400e89931d961e1400280670ef205cc56a80070792184425c8ec501361e4c04c40a5802200148be8173176501fe337806d0ef201fa01dc011003a45ba00dc0ab017e02542008411082a007400d803b14a9006e15d801b0802105420590cb0bb20044052817321de2322052c2bb0802001405240ab80da004400280b5071a10542088401017e00ec15d80ab02e6029605780a522f902ae7348d031cce099c1838e62814b004400e80050c6a0aa40558abf01fe232201dc011071a01b486585d905de0074002877900764c0496a8e691cce0bec1a88a4f014a1cf205fc01d00ce0b043d187b9008e2a0205ac0b505820aec00dc01b00ce2e8c3d282a9176502d600e806714aa1ee452940af803a00140338a73058231ba056c7790b360c6a053c06701ad02962908ff280770074033803b0f2d022600e8779015e029c37292dc8063007443580eb108e1b947f58ff10a8a1dbc052803080fb040403387b701ad01d63bc8119014901b6000801180da18cc008406d80ce02a403680e680e30f3c5af406d802202242b6806d00e2007431a83c52062019c0548003055202fc06584030f723b245158447140501c603683c5003a004482182ca80df0074217406d80da01ba018c01d00ce00c2036c01100ce02a4002806d00e21ee42ec903d022101b603680670152161c03380a90f7219bc32586471416000c7738feb0c6a1452038c06d2062019c05487b914561d640fb8635140501b603e806d00df001403380a90f72286a036c07107d60f9429380670152007486585d90c6a0fb409187b91352278c4f68a0307163fdc8198fbc8023004408f401d80ce01b405487a500da001400e806700de18dc00e806700ea047200ed24d000200440568feb00ce493400e91570152001450d89ed141618d41548a0301c2048a056c067249a))) (q (q (ReplayFast.packedGroup 5 0x7400980250042453c0df92450002024c00f402580121ee4016801880131ee400440218f72005a00ec0211742003c012801d088e01a2019c7b10219006e8c1800c8027004c3dc801a8027004c3d88ada80631ec400c402f805e188c001402f8152024c3d8801e80170e543a382d7001500b600a8897001900ae30e80288007000c03b4029800600f2013c0030f5900960018b888047000c647402180062e5200fc003146100760018b9c8037000c56f40198006319200bc00316e900560018c1e8027000c57240118006329a007c003176100360018c7c8013000c64d40078f5e3052002c083000701b41038007037600343dc800f001201b40028067000e015c00e8bad000618cc01a9245001a06c40088e830f4a0292008c7a5078e2dda007c0030c6600348bb87b9001b000c0338633001e0672004c00300ce0074004800f17460b04529400980da0014003800300ce004403e9245037206c40048057003a2eb43bc8401002609a40068217204e00847eb89c3261a48dc0284013804e001a006c003000e019c03e81b9000a015c00e8bad00da1de4134820d02c2097c029801708a600342c14005836a001a001c00700fa000c00880670026002402b801d175a00a403680050ef206c40da81bb037218dc9228019205e482419280150036038c0168b5b044e3d1a00dc00900ce001c02b801d175a01b43bc870b03463f34159808d1cd6096c228804b002d0066003807d0006019c002863700da06d40dd9245037206c40048057003a2eb43bc8019003e008c0718fcd020a006a011c01100ce058c02b802900ba00745d6806d1d4e3d146b0818f1ee60c24092401f800e1de491b801f00ce001c02b806d036a01f40dd92450006001431b81b90026002400e8bad0ef20484011802d1f9a006a011c00900ce001c02b801d175a191c7a1401b8e16068c159808d1cd6096c228802a803301b40038067036a01f40dd92450006001431b81b90362002402b801d175a00a43bc8019233a4c3407490f100361b940118021012248748cb8fe901c60344012802d80ce001c0098027803a01f40018112804b3a0c7228df31e2236647a08f431e5600bc110815b01a6025a00cc00700ce00440dd81b10026002400c801f0c8e027a00fc06d000e019c0da807d0376491400180050c6e06e40048057003a2eb43bc80e30e16068c7e682b3011a39ac12d8451002e012c00f80670189007e003807d0006019c00987cb0b0e01c4633401980da001c0338011036a01f40dd92450006001431b81b90362002402b801d175a0064071826903464994735401b81d20222004c067000e00a418e8635006a) (ReplayFast.packedGroup 3 0x440048017021e0fac00040098012001c00883e50c46008c3db800107c5001e003863900150026004800b8052007a004c0090c720012004c635002a003c00c802f014218b400640078f4a008a000c0090f6200243198623000e00043d78c58800f00243ca87070c46001a000c00900020d9c31987950e0e1bac82190310c461ebc56d8c8504f2111c316801b0a4e002c0408b2c8013043431987950e0e004c00487b90061004e3dc8014801340c400487590c461e5437584470026190427e80c30c5a006a009d03100121e5437580130c5a1ee40064013888e0132000c62d006618cc3ca87070dd6410c8188623021a)) (q (ReplayFast.packedGroup 1 0xa002c7b90219000600087b100020014086802901d9001630e80470009000600380050c660002003c61d0003001c00880010c46008a000c639000e) (ReplayFast.packedGroup 0 0x200140018639004d000e00280270056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28621 : (runProg 6 (evenMask 217) (s28621,get4 s28621 0) p28621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h111 h114 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28621 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z4852 u78 78),Z917,Z917⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5718,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2368,Z7118,Z2368,Z2368⟩⟩,⟨⟨(R u1 Z187 1),Z3689,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1117,Z5177,Z1117,Z1117⟩,⟨(R u68 Z1862 68),Z5836,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,Z7333,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z415 65),(R Z3978 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R Z5359 u120 120),Z1319,Z1319⟩,⟨Z2044,Z6762,Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z7506,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z653,(R Z4712 u120 120),Z653,Z653⟩,⟨Z1497,(R Z5528 u120 120),Z1497,Z1497⟩,⟨(R u111 Z2233 111),Z6917,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4884 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R Z5749 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7168,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨Z258,Z3732,Z258,Z258⟩,⟨Z1151,Z5221,Z1151,Z1151⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u114 Z2707 114),Z7357,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z476,(R Z4048 u78 78),Z476,Z476⟩,⟨Z1349,Z5390,Z1349,Z1349⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨(R u57 Z2915 57),Z7601,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z669,(R Z4754 u78 78),Z669,Z669⟩,⟨(R u32 Z1513 32),Z5567,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2276,Z6997,Z2276,Z2276⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5071,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1760,Z5773,Z1760,Z1760⟩,⟨(R u64 Z2468 64),Z7221,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z317,Z3799,Z317,Z317⟩,⟨(R u32 Z1197 32),Z5267,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1965,Z6455,Z1965,Z1965⟩,⟨(R u117 Z2740 117),Z7423,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z531 79),Z4309,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1396,Z5416,Z1396,Z1396⟩,⟨Z2149,Z6822,Z2149,Z2149⟩,⟨(R u57 Z2949 57),Z7653,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4779 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1551 u78 78),Z5661,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2316 u47 47),Z7057,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z5141,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z5810,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,Z7281,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5297,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2008 111),Z6734,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7449,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4645,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1444,Z5480,Z1444,Z1444⟩,⟨Z2180,Z6851,Z2180,Z2180⟩,⟨Z3062,Z7688,Z3062,Z3062⟩⟩,⟨⟨(R u65 Z845 65),(R Z4808 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1593 79),Z5686,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2352,Z7080,Z2352,Z2352⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R Z4861 u78 78),Z942,Z942⟩,⟨(R u32 Z1620 32),Z5725,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2382,Z7128,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z208 65),Z3696,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,(R Z5188 u120 120),Z1121,Z1121⟩,⟨(R u53 Z1874 53),Z5845,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7337,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z5366,Z1326,Z1326⟩,⟨Z2055,Z6769,Z2055,Z2055⟩,⟨(R u117 Z2847 117),Z7546,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z657,(R Z4718 u120 120),Z657,Z657⟩,⟨(R u32 Z1501 32),Z5540,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2244,Z6937,Z2244,Z2244⟩,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3533,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4888 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1706 u113 113),Z5754,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u111 Z2441 111),Z7182,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3738,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,Z5247,Z1172,Z1172⟩,⟨Z1942,Z5872,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z7377,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4158,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1368,Z5396,Z1368,Z1368⟩,⟨(R u57 Z2097 57),Z6789,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),Z7633,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z675,(R (R Z4764 u78 78) u120 120),Z675,Z675⟩,⟨Z1517,Z5571,Z1517,Z1517⟩,⟨Z2281,Z7016,Z2281,Z2281⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3589,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5084 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,(R Z5785 u120 120),Z1787,Z1787⟩,⟨Z2472,Z7232,Z2472,Z2472⟩⟩,⟨⟨Z330,Z3806,Z330,Z330⟩,⟨(R Z1229 u96 96),Z5276,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z7427,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),Z5424,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2157,Z6827,Z2157,Z2157⟩,⟨(R u57 Z2956 57),Z7658,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4783 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1555 32),Z5665,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2321 u47 47),Z7063,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1095,Z5149,Z1095,Z1095⟩,⟨(R u4 Z1833 4),Z5815,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2599 114),Z7297,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z371 68),Z3868,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5311,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2013,Z6739,Z2013,Z2013⟩,⟨(R u117 Z2789 117),Z7456,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4659 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1458,(R Z5490 u120 120),Z1458,Z1458⟩,⟨(R Z2187 u122 122),Z6864,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7700,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z864,(R Z4818 u78 78),Z864,Z864⟩,⟨Z1597,Z5691,Z1597,Z1597⟩,⟨Z2356,Z7091,Z2356,Z2356⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z4869 u78 78),Z961,Z961⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5731,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2391,Z7135,Z2391,Z2391⟩⟩,⟨⟨(R u65 Z219 65),Z3715,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1126,Z5200,Z1126,Z1126⟩,⟨(R u117 Z1900 117),(R Z5849 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z7343,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),(R Z4008 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u122 122),Z5374,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2067,Z6775,Z2067,Z2067⟩,⟨Z2871,Z7569,Z2871,Z2871⟩⟩,⟨⟨Z661,Z4725,Z661,Z661⟩,⟨Z1505,Z5552,Z1505,Z1505⟩,⟨Z2265,Z6954,Z2265,Z2265⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4899 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1735 u50 50),Z5761,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7193,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨Z281,Z3760,Z281,Z281⟩,⟨Z1178,(R Z5254 u120 120),Z1178,Z1178⟩,⟨Z1952,Z5983,Z1952,Z1952⟩,⟨(R u53 Z2729 53),Z7393,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4182,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,Z5401,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6807,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z7643,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4769 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1531,(R Z5582 u120 120),Z1531,Z1531⟩,⟨Z2287,Z7041,Z2287,Z2287⟩,(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z5101,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1803,(R Z5792 u120 120),Z1803,Z1803⟩,⟨(R u111 Z2481 111),Z7253,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3826,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5284,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,⟨Z2753,Z7432,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z4546,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1424,(R Z5450 u120 120),Z1424,Z1424⟩,⟨Z2163,Z6833,Z2163,Z2163⟩,⟨(R u57 Z3003 57),Z7665,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4795 u78 78) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1562 32),Z5671,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2328,Z7071,Z2328,Z2328⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3674,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1102,Z5164,Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z5820,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7301,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z5326,Z1302,Z1302⟩,⟨Z2026,Z6744,Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z7469,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z605,Z4665,Z605,Z605⟩,⟨Z1472,Z5502,Z1472,Z1472⟩,⟨(R Z2210 u47 47),Z6886,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7735,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4825 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u32 Z1607 32),(R Z5704 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2360,Z7108,Z2360,Z2360⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,(R Z4878 u78 78),Z968,Z968⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R u111 Z2430 111),Z7141,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z249,Z3725,Z249,Z249⟩,⟨Z1135,Z5208,Z1135,Z1135⟩,⟨(R u117 Z1909 117),(R Z5863 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u114 Z2694 114),Z7347,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z459,(R (R Z4034 u78 78) u120 120),Z459,Z459⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z6781,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2878,Z7582,Z2878,Z2878⟩⟩,⟨⟨Z665,Z4732,Z665,Z665⟩,⟨Z1509,Z5559,Z1509,Z1509⟩,⟨Z2269,Z6973,Z2269,Z2269⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5061,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u114 Z1744 114),Z5767,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2454,Z7197,Z2454,Z2454⟩⟩,⟨⟨(R Z306 u15 15),Z3787,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨Z1959,Z6256,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z7407,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z520 79),Z4246,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1392 u123 123),Z5411,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2128 121),Z6818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z7647,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4774 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5654,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2292,Z7048,Z2292,Z2292⟩,(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z5114,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,(R Z5798 u120 120),Z1815,Z1815⟩,⟨(R u111 Z2487 111),Z7266,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1998 u47 47),Z6725,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2761 53),Z7440,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4588,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R Z5469 u120 120),Z1436,Z1436⟩,⟨Z2169,Z6843,Z2169,Z2169⟩,⟨(R u57 Z3013 57),Z7673,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4802 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1571,Z5680,Z1571,Z1571⟩,⟨Z2348,Z7075,Z2348,Z2348⟩,Z3376⟩⟩,⟨⟨⟨Z175,Z3680,Z175,Z175⟩,⟨Z1108,Z5173,Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z5831,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z7314,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1314,Z5339,Z1314,Z1314⟩,⟨Z2034,Z6753,Z2034,Z2034⟩,⟨(R u53 Z2819 53),Z7479,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z639 79),Z4671,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1479,Z5507,Z1479,Z1479⟩,⟨(R u111 Z2220 111),Z6895,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7755,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4844 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u32 Z1611 32),Z5709,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2364,Z7112,Z2364,Z2364⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,(R (R Z4855 u78 78) u120 120),Z926,Z926⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5721 u120 120),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2377,Z7120,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z202 65),Z3690,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R Z5183 u120 120),Z1118,Z1118⟩,⟨(R u68 Z1863 68),Z5837,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z7334,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),(R Z3980 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z5362,Z1320,Z1320⟩,⟨Z2046,Z6764,Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z7510,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z654,(R Z4714 u120 120),Z654,Z654⟩,⟨Z1498,Z5531,Z1498,Z1498⟩,⟨(R Z2239 u123 123),Z6920,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4885 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),Z5751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7173,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨Z264,Z3733,Z264,Z264⟩,⟨Z1157,Z5228,Z1157,Z1157⟩,⟨Z1935,(R Z5869 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z7358,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z482,Z4124,Z482,Z482⟩,⟨Z1351,Z5392,Z1351,Z1351⟩,⟨(R u57 Z2086 57),Z6786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z7612,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z670,(R Z4757 u78 78),Z670,Z670⟩,⟨(R u32 Z1514 32),(R Z5568 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2278,Z7003,Z2278,Z2278⟩,(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨Z2469,Z7228,Z2469,Z2469⟩⟩,⟨⟨(R u79 Z321 79),Z3801,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1205,Z5268,Z1205,Z1205⟩,⟨Z1966,Z6456,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z7424,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z4312,Z535,Z535⟩,⟨Z1398,Z5417,Z1398,Z1398⟩,⟨Z2151,Z6823,Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z7654,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4780 u78 78) u120 120),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5662,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2318 u47 47),Z7058,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5144 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),(R Z5811 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z7293,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R Z5307 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2010,Z6736,Z2010,Z2010⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7453,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1445 u96 96),Z5481,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2183 u122 122),Z6852,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u64 Z3069 64),Z7691,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,Z5688,Z1594,Z1594⟩,⟨Z2353,Z7087,Z2353,Z2353⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R (R Z4864 u78 78) u120 120),Z954,Z954⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5728 u120 120),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2385,Z7131,Z2385,Z2385⟩⟩,⟨⟨(R u65 Z212 65),Z3707,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z5189 u120 120),Z1123,Z1123⟩,⟨(R u53 Z1877 53),Z5846,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7338,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5369 u120 120),Z1328,Z1328⟩,⟨Z2056,Z6770,Z2056,Z2056⟩,⟨(R u117 Z2848 117),Z7547,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z658,(R Z4719 u120 120),Z658,Z658⟩,⟨(R u32 Z1502 32),Z5541,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2245,Z6940,Z2245,Z2245⟩,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z4894 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R Z5757 u120 120),Z1712,Z1712⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7186,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨Z277,Z3739,Z277,Z277⟩,⟨Z1174,Z5248,Z1174,Z1174⟩,⟨Z1945,Z5957,Z1945,Z1945⟩,⟨(R u53 Z2726 53),Z7383,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4162,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1369,Z5398,Z1369,Z1369⟩,⟨(R u121 Z2112 121),Z6791,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),Z7634,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z676,(R Z4766 u78 78),Z676,Z676⟩,⟨Z1518,(R Z5577 u120 120),Z1518,Z1518⟩,⟨Z2282,Z7022,Z2282,Z2282⟩,(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3591,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),Z5087,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1788,Z5787,Z1788,Z1788⟩,⟨(R u64 Z2473 64),Z7233,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z334,Z3808,Z334,Z334⟩,⟨(R (R Z1230 u96 96) u120 120),Z5277,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z7428,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4420,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R Z5427 u120 120),Z1409,Z1409⟩,⟨Z2159,Z6829,Z2159,Z2159⟩,⟨(R u57 Z3000 57),Z7661,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4785 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1557 32),(R Z5668 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2322 111),Z7064,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,(R Z5153 u120 120),Z1097,Z1097⟩,⟨(R u4 Z1834 4),Z5816,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2602 114),Z7298,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u68 Z372 68),Z3873,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2020 111),Z6741,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2806,Z7457,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),(R Z4660 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5491,Z1469,Z1469⟩,⟨(R Z2188 u122 122),Z6869,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7701,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z875,(R Z4819 u78 78),Z875,Z875⟩,⟨(R u79 Z1598 79),Z5692,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2357,Z7095,Z2357,Z2357⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R Z4872 u78 78) u120 120),Z964,Z964⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5733,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2396 u78 78),Z7138,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨Z225,Z3719,Z225,Z225⟩,⟨Z1128,Z5203,Z1128,Z1128⟩,⟨(R u117 Z1903 117),Z5850,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,Z7344,Z2673,Z2673⟩⟩,⟨⟨Z436,(R Z4016 u78 78),Z436,Z436⟩,⟨(R Z1338 u122 122),Z5377,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2071,Z6777,Z2071,Z2071⟩,⟨(R u64 Z2873 64),Z7572,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z662,Z4726,Z662,Z662⟩,⟨Z1506,(R Z5555 u120 120),Z1506,Z1506⟩,⟨Z2266,Z6961,Z2266,Z2266⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1736 u50 50),(R Z5764 u120 120),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7194,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R Z302 u15 15),Z3763,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1179,Z5257,Z1179,Z1179⟩,⟨Z1954,Z6121,Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z7399,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4186,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1389 u123 123),Z5402,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2123 121),Z6811,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7644,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4770 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1533,(R Z5583 u120 120),Z1533,Z1533⟩,⟨Z2289,Z7042,Z2289,Z2289⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z5108,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z5793,Z1805,Z1805⟩,⟨(R u111 Z2482 111),Z7259,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨Z1976,Z6719,Z1976,Z1976⟩,⟨(R u53 Z2755 53),Z7434,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4564,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1429,Z5457,Z1429,Z1429⟩,⟨Z2164,Z6835,Z2164,Z2164⟩,⟨(R u57 Z3010 57),Z7667,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4797 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1564,Z5673,Z1564,Z1564⟩,⟨(R u111 Z2334 111),Z7072,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3675,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1104,Z5165,Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z5821,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7302,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z5329,Z1310,Z1310⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z7474,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z609,Z4666,Z609,Z609⟩,⟨Z1473,(R Z5503 u120 120),Z1473,Z1473⟩,⟨(R Z2212 u47 47),Z6889,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7736,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,(R Z4838 u78 78),Z895,Z895⟩,⟨(R u32 Z1608 32),Z5706,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2361,Z7109,Z2361,Z2361⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R (R Z4879 u78 78) u120 120),Z970,Z970⟩,⟨(R u1 Z1663 1),Z5737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7158,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨Z250,Z3726,Z250,Z250⟩,⟨Z1137,Z5211,Z1137,Z1137⟩,⟨(R u117 Z1911 117),(R Z5864 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2700,Z7349,Z2700,Z2700⟩⟩,⟨⟨Z461,(R (R Z4036 u78 78) u120 120),Z461,Z461⟩,⟨Z1344,(R Z5386 u120 120),Z1344,Z1344⟩,⟨(R Z2080 u120 120),Z6782,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z2879 64),Z7593,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z666,(R Z4751 u78 78),Z666,Z666⟩,⟨Z1510,(R Z5562 u120 120),Z1510,Z1510⟩,⟨Z2271,Z6976,Z2271,Z2271⟩,(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3569,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5065,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u114 Z1746 114),(R Z5770 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2465,Z7200,Z2465,Z2465⟩⟩,⟨⟨(R u79 Z309 79),Z3789,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R u32 Z1184 32),Z5261,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1961,Z6325,Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z7411,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,Z4288,Z523,Z523⟩,⟨(R Z1393 u123 123),(R Z5412 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2131,Z6819,Z2131,Z2131⟩,⟨(R u121 Z2944 121),Z7648,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4775 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1548 u96 96),Z5655,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2293,Z7051,Z2293,Z2293⟩,Z3323⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3625,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z5131,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1816,Z5799,Z1816,Z1816⟩,⟨(R u111 Z2489 111),Z7272,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5294 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2001 u47 47),Z6726,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2762 53),Z7444,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4606 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),Z5472,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2173,Z6844,Z2173,Z2173⟩,⟨(R u57 Z3014 57),Z7674,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4804 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1590,(R Z5683 u120 120),Z1590,Z1590⟩,⟨Z2349,Z7076,Z2349,Z2349⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3682,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,(R Z5174 u120 120),Z1110,Z1110⟩,⟨(R u68 Z1857 68),(R Z5832 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z7315,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z5352,Z1315,Z1315⟩,⟨Z2036,Z6757,Z2036,Z2036⟩,⟨(R u53 Z2820 53),Z7484,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z640 79),Z4672,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1481,Z5508,Z1481,Z1481⟩,⟨(R u111 Z2222 111),Z6896,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7782,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u114 Z905 114),(R (R Z4845 u78 78) u120 120),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u32 Z1612 32),(R Z5713 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2365,Z7113,Z2365,Z2365⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z4858 u78 78),Z935,Z935⟩,⟨(R u32 Z1617 32),Z5722,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2379,Z7121,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z206 65),Z3691,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R Z5843 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z7335,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5364,Z1322,Z1322⟩,⟨Z2052,Z6767,Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z7527,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z655,(R Z4716 u120 120),Z655,Z655⟩,⟨Z1499,Z5535,Z1499,Z1499⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4886 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),Z5752,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2438 111),Z7176,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z270,Z3735,Z270,Z270⟩,⟨Z1162,(R Z5231 u120 120),Z1162,Z1162⟩,⟨Z1937,(R Z5870 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2723 53),Z7364,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4126,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,(R Z5393 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z6787,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z7618,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z671,(R Z4759 u78 78),Z671,Z671⟩,⟨(R u32 Z1515 32),Z5569,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2279,Z7004,Z2279,Z2279⟩,(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z5074,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1776,(R Z5783 u120 120),Z1776,Z1776⟩,⟨(R u64 Z2470 64),Z7229,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z323,Z3803,Z323,Z323⟩,⟨Z1209,Z5269,Z1209,Z1209⟩,⟨Z1968,Z6457,Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z7425,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z538 79),Z4362,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 Z1399 32),Z5421,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2152,Z6824,Z2152,Z2152⟩,⟨(R u57 Z2952 57),Z7655,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4781 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R Z2319 u47 47),Z7059,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,Z5147,Z1076,Z1076⟩,⟨(R u4 Z1828 4),(R Z5812 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2506 u128 128),Z7295,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3861,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R Z5308 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2011 111),Z6737,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2787 117),Z7454,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4657 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1446 u96 96),(R Z5484 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2185 u122 122),Z6854,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3072,Z7693,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z851 65),(R Z4812 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1595 79),(R Z5689 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2354,Z7089,Z2354,Z2354⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R Z4866 u78 78),Z956,Z956⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5729,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2386,Z7132,Z2386,Z2386⟩⟩,⟨⟨(R u65 Z214 65),Z3710,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1124,Z5191,Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R Z5847 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7339,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3992 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,Z5372,Z1331,Z1331⟩,⟨Z2060,Z6773,Z2060,Z2060⟩,⟨(R Z2857 u120 120),Z7552,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z659,(R Z4720 u120 120),Z659,Z659⟩,⟨(R u32 Z1503 32),(R Z5547 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2254,Z6941,Z2254,Z2254⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4897 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1717,Z5758,Z1717,Z1717⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7190,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3741,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,Z5250,Z1176,Z1176⟩,⟨Z1948,Z5969,Z1948,Z1948⟩,⟨(R u53 Z2727 53),Z7384,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,(R Z4176 u120 120),Z493,Z493⟩,⟨Z1370,(R Z5399 u120 120),Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),Z7637,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z677,(R Z4767 u78 78),Z677,Z677⟩,⟨Z1519,Z5580,Z1519,Z1519⟩,⟨Z2284,Z7023,Z2284,Z2284⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3593,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),Z5095,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,Z5788,Z1789,Z1789⟩,⟨(R u64 Z2474 64),Z7236,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3809,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5278,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1973,Z6653,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z7429,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4498 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1418,Z5430,Z1418,Z1418⟩,⟨Z2160,Z6830,Z2160,Z2160⟩,⟨(R u57 Z3001 57),Z7662,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4789 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1558 32),Z5669,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2323 111),Z7066,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,Z5156,Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z5818,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7299,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1282,Z5320,Z1282,Z1282⟩,⟨(R u111 Z2021 111),Z6742,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2807 53),Z7462,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4662,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,Z5492,Z1470,Z1470⟩,⟨Z2189,Z6870,Z2189,Z2189⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7703,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z885,(R (R Z4822 u78 78) u120 120),Z885,Z885⟩,⟨(R u79 Z1599 79),(R Z5702 u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2358,Z7101,Z2358,Z2358⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z4875 u78 78),Z966,Z966⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5734 u120 120),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2397 u78 78),Z7139,(R Z2397 u78 78),(R Z2397 u78 78)⟩⟩,⟨⟨Z228,Z3721,Z228,Z228⟩,⟨Z1129,(R Z5204 u120 120),Z1129,Z1129⟩,⟨(R u117 Z1905 117),Z5851,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2690 u50 50),Z7345,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z440,(R Z4024 u78 78),Z440,Z440⟩,⟨(R Z1339 u122 122),Z5379,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2077 u120 120),Z6779,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 Z2876 64),Z7573,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z663,Z4729,Z663,Z663⟩,⟨Z1507,Z5557,Z1507,Z1507⟩,⟨Z2267,Z6967,Z2267,Z2267⟩,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4902 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1738 u50 50),Z5765,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7195,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R Z303 u15 15),Z3784,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1180,Z5258,Z1180,Z1180⟩,⟨Z1955,Z6129,Z1955,Z1955⟩,⟨(R u53 Z2732 53),Z7402,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,(R Z4238 u120 120),Z517,Z517⟩,⟨(R Z1390 u123 123),(R Z5408 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2125 121),Z6812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z7645,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4772 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1535,Z5585,Z1535,Z1535⟩,⟨Z2290,Z7044,Z2290,Z2290⟩,(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z5111 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,Z5795,Z1813,Z1813⟩,⟨(R u111 Z2484 111),Z7260,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5288 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z6720,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z7435,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4582,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1430,(R Z5460 u120 120),Z1430,Z1430⟩,⟨Z2166,Z6839,Z2166,Z2166⟩,⟨(R u57 Z3011 57),Z7668,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4798 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1566,(R Z5676 u120 120),Z1566,Z1566⟩,⟨(R u111 Z2336 111),Z7073,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3677,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,(R Z5168 u120 120),Z1105,Z1105⟩,⟨(R u68 Z1851 68),Z5822,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z7303,Z2613,Z2613⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1311,Z5333,Z1311,Z1311⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z7475,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z621 u15 15),Z4668,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1474,(R Z5504 u120 120),Z1474,Z1474⟩,⟨(R Z2215 u47 47),Z6890,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7737,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4841 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u32 Z1609 32),Z5707,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2362,Z7110,Z2362,Z2362⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4881 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1680,(R Z5747 u120 120),Z1680,Z1680⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7159,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨Z251,Z3727,Z251,Z251⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨(R u117 Z1913 117),(R Z5865 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2701,Z7353,Z2701,Z2701⟩⟩,⟨⟨Z462,(R Z4042 u78 78),Z462,Z462⟩,⟨Z1346,Z5387,Z1346,Z1346⟩,⟨(R Z2081 u120 120),Z6783,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2882,Z7599,Z2882,Z2882⟩⟩,⟨⟨Z667,(R Z4752 u78 78),Z667,Z667⟩,⟨(R u32 Z1511 32),Z5564,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2274,Z6977,Z2274,Z2274⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5066,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u114 Z1750 114),Z5771,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u64 Z2466 64),Z7209,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3791,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1186,Z5263,Z1186,Z1186⟩,⟨Z1963,Z6449,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z7414,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4298 u120 120),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1394,(R Z5413 u120 120),Z1394,Z1394⟩,⟨Z2136,Z6820,Z2136,Z2136⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z7650,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4776 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5656,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2294,Z7053,Z2294,Z2294⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z5137,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨Z2491,Z7278,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2003 u47 47),Z6732,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),Z7447,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4624,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1442 u96 96),Z5474,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2175,Z6849,Z2175,Z2175⟩,⟨(R u57 Z3015 57),Z7676,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4805 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1591 79),Z5684,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2350,Z7077,Z2350,Z2350⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3683,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,Z5175,Z1113,Z1113⟩,⟨(R u68 Z1859 68),(R Z5833 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z7320,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5356,Z1316,Z1316⟩,⟨Z2038,Z6758,Z2038,Z2038⟩,⟨(R u53 Z2821 53),Z7496,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4702,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1495,Z5521,Z1495,Z1495⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7833,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4847 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5716,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2366,Z7114,Z2366,Z2366⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3455,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R Z4860 u78 78),Z938,Z938⟩,⟨(R u32 Z1618 32),Z5724,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2380,Z7122,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z207 65),Z3692,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1120,(R Z5187 u120 120),Z1120,Z1120⟩,⟨Z1865,Z5844,Z1865,Z1865⟩,⟨(R (R Z2660 u113 113) u123 123),Z7336,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,Z5365,Z1325,Z1325⟩,⟨Z2053,Z6768,Z2053,Z2053⟩,⟨(R u117 Z2846 117),Z7534,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z656,(R Z4717 u120 120),Z656,Z656⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨Z2243,Z6934,Z2243,Z2243⟩,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z4887 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),Z5753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7177,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3737,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,Z5234,Z1164,Z1164⟩,⟨Z1939,(R Z5871 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z7365,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z488 u78 78),Z4150,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1363,Z5394,Z1363,Z1363⟩,⟨(R u57 Z2095 57),Z6788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7619,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z672,(R Z4763 u78 78),Z672,Z672⟩,⟨(R u32 Z1516 32),Z5570,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2280,Z7005,Z2280,Z2280⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z5081,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,(R Z5784 u120 120),Z1782,Z1782⟩,⟨(R u64 Z2471 64),Z7231,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u79 Z327 79),Z3805,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1211,(R Z5273 u120 120),Z1211,Z1211⟩,⟨Z1970,Z6497,Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z7426,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,Z4396,Z543,Z543⟩,⟨(R u32 Z1401 32),Z5423,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2154,Z6825,Z2154,Z2154⟩,⟨(R u57 Z2953 57),Z7656,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4782 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1554 32),Z5664,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2320,Z7062,Z2320,Z2320⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,Z5148,Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R Z5813 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7296,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),(R Z5309 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2012 111),Z6738,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2788 117),Z7455,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4658 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5487,Z1447,Z1447⟩,⟨(R Z2186 u122 122),Z6863,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3098,Z7699,Z3098,Z3098⟩⟩,⟨⟨(R Z859 u113 113),(R Z4814 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u79 Z1596 79),Z5690,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2355,Z7090,Z2355,Z2355⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z4867 u78 78),Z958,Z958⟩,⟨(R u32 Z1623 32),Z5730,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2388,Z7133,Z2388,Z2388⟩⟩,⟨⟨(R u65 Z218 65),Z3713,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨(R u53 Z1885 53),(R Z5848 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z7341,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),(R Z3996 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u122 122),Z5373,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2065,Z6774,Z2065,Z2065⟩,⟨Z2869,Z7568,Z2869,Z2869⟩⟩,⟨⟨Z660,Z4722,Z660,Z660⟩,⟨(R u32 Z1504 32),Z5550,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2264,Z6944,Z2264,Z2264⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4898 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1734,Z5760,Z1734,Z1734⟩,⟨(R u111 Z2444 111),Z7191,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3756,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨Z1949,Z5981,Z1949,Z1949⟩,⟨(R u53 Z2728 53),Z7386,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z503,Z4178,Z503,Z503⟩,⟨Z1372,Z5400,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6806,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z7639,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z678,(R Z4768 u78 78),Z678,Z678⟩,⟨Z1520,(R Z5581 u120 120),Z1520,Z1520⟩,⟨Z2285,Z7038,Z2285,Z2285⟩,(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R Z5098 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1790,Z5789,Z1790,Z1790⟩,⟨(R Z2476 u47 47),Z7242,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u4 Z339 4),Z3823,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5281 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1974,Z6714,Z1974,Z1974⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7430,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4506,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,Z5447,Z1423,Z1423⟩,⟨Z2161,Z6832,Z2161,Z2161⟩,⟨(R u57 Z3002 57),Z7663,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4794 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1560 32),Z5670,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2325 111),Z7070,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3671,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1100,(R Z5161 u120 120),Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R Z5819 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7300,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R Z5323 u120 120),Z1288,Z1288⟩,⟨Z2022,Z6743,Z2022,Z2022⟩,⟨(R u53 Z2808 53),Z7468,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z599,Z4664,Z599,Z599⟩,⟨Z1471,Z5493,Z1471,Z1471⟩,⟨Z2198,Z6872,Z2198,Z2198⟩,⟨(R (R Z3104 u122 122) u128 128),Z7719,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4824 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1601 u96 96),(R Z5703 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2359,Z7107,Z2359,Z2359⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R Z4876 u78 78),Z967,Z967⟩,⟨(R u32 Z1627 32),Z5735,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2398 u78 78),Z7140,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z248,Z3722,Z248,Z248⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨(R u117 Z1907 117),Z5852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2692 u50 50),Z7346,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z453,(R Z4032 u78 78),Z453,Z453⟩,⟨(R Z1340 u122 122),Z5381,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2078,Z6780,Z2078,Z2078⟩,⟨(R u64 Z2877 64),Z7574,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z664,Z4730,Z664,Z664⟩,⟨Z1508,Z5558,Z1508,Z1508⟩,⟨Z2268,Z6972,Z2268,Z2268⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4903 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1743,Z5766,Z1743,Z1743⟩,⟨(R u111 Z2448 111),Z7196,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨Z304,Z3786,Z304,Z304⟩,⟨Z1181,Z5259,Z1181,Z1181⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨(R u53 Z2734 53),Z7405,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4240 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1391 u123 123),Z5410,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2126 121),Z6813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7646,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4773 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1544,Z5586,Z1544,Z1544⟩,⟨Z2291,Z7047,Z2291,Z2291⟩,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3619,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z5113,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5797,Z1814,Z1814⟩,⟨(R u111 Z2485 111),Z7261,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5291,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1984,Z6724,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z7438,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4585,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,Z5466,Z1435,Z1435⟩,⟨Z2167,Z6842,Z2167,Z2167⟩,⟨(R u57 Z3012 57),Z7669,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4799 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1568,Z5679,Z1568,Z1568⟩,⟨Z2346,Z7074,Z2346,Z2346⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3679,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1107,Z5171,Z1107,Z1107⟩,⟨(R u68 Z1853 68),(R Z5828 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z7305,Z2623,Z2623⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1313,(R Z5336 u120 120),Z1313,Z1313⟩,⟨Z2033,Z6752,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z7477,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z637 79),Z4669,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1476,(R Z5505 u120 120),Z1476,Z1476⟩,⟨(R u111 Z2216 111),Z6892,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7754,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4842 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5708,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2363,Z7111,Z2363,Z2363⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4882 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),(R Z5748 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2435 111),Z7161,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z257,Z3729,Z257,Z257⟩,⟨Z1146,(R Z5218 u120 120),Z1146,Z1146⟩,⟨Z1919,Z5867,Z1919,Z1919⟩,⟨(R u114 Z2706 114),Z7356,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z464,(R Z4044 u78 78),Z464,Z464⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨(R Z2082 u120 120),Z6784,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2914 57),Z7600,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z668,(R Z4753 u78 78),Z668,Z668⟩,⟨(R u32 Z1512 32),Z5565,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2275,Z6978,Z2275,Z2275⟩,(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5069 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u114 Z1755 114),Z5772,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2467,Z7210,Z2467,Z2467⟩⟩,⟨⟨(R u79 Z316 79),Z3792,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1191 32),(R Z5264 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1964,Z6453,Z1964,Z1964⟩,⟨(R u117 Z2739 117),Z7419,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4306,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1395 32),(R Z5414 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2140,Z6821,Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z7652,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4777 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5659 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2295,Z7056,Z2295,Z2295⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z5140,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),Z5801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,Z7279,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2007,Z6733,Z2007,Z2007⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7448,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4634 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1443 u96 96),(R Z5477 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2177,Z6850,Z2177,Z2177⟩,⟨Z3052,Z7683,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z840 65),(R Z4806 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,Z5685,Z1592,Z1592⟩,⟨Z2351,Z7078,Z2351,Z2351⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3684,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,Z5176,Z1116,Z1116⟩,⟨(R u68 Z1860 68),(R Z5834 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z7332,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z404 1),Z3886,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1317,Z5358,Z1317,Z1317⟩,⟨Z2040,Z6759,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z7502,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4710 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1496,Z5525,Z1496,Z1496⟩,⟨(R u111 Z2226 111),Z6905,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7838,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z911,(R Z4848 u78 78),Z911,Z911⟩,⟨(R u32 Z1614 32),Z5717,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2367,Z7116,Z2367,Z2367⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28621 ok28621)
