import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s10238 : Store4 := (node (node (node (node (node (lf 1138821) (lf 2072813) (lf 9371927873127721943092) (lf 1138821)) (node (lf 12550758563) (lf 3547567) (lf 954875278705459276) (lf 12550758563)) (node (lf 16980091053) (lf 1144016568860000314) (lf 16980091053) (lf 16980091053)) (node (lf 14899888326) (lf 112160790151244) (lf 14899888326) (lf 14899888326))) (node (node (lf 1187975) (lf 1007667) (lf 116555749425206) (lf 1187975)) (node (lf 35737416622125) (lf 3359091) (lf 1135026961187127386) (lf 35737416622125)) (node (lf 12953575613) (lf 1144027563976278094) (lf 12953575613) (lf 12953575613)) (node (lf 16980353237) (lf 1144052854421438588) (lf 16980353237) (lf 16980353237))) (node (node (lf 14161191059) (lf 2072827) (lf 9371864826031473524794) (lf 14161191059)) (node (lf 12148056213) (lf 113260301951054) (lf 7674638245168773726220) (lf 12148056213)) (node (lf 14698504331) (lf 139647037456496) (lf 14698504331) (lf 14698504331)) (node (lf 17114587295) (lf 1144019866924613678) (lf 17114587295) (lf 17114587295))) (node (node (lf 8043618172539877081226) (lf 8523751489) (lf 9371864829330008408128) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 105562042269742) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232104501263) (lf 10604118070) (lf 52232104501263) (lf 52232104501263)) (node (lf 909387) (lf 98963563135028) (lf 909387) (lf 909387)))) (node (node (node (lf 1138823) (lf 16980484269) (lf 9372080995515052818484) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 3391835) (lf 1135019264605732940) (lf 90673421238059478307651596)) (node (lf 69823350956091) (lf 105562042662976) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 1135020366399242318) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1253521) (lf 1728691) (lf 1135026961187029046) (lf 1253521)) (node (lf 11879678096) (lf 3449251) (lf 138546787516518) (lf 11879678096)) (node (lf 14161584323) (lf 1144030862511161428) (lf 14161584323) (lf 14161584323)) (node (lf 2072797) (lf 1144013269854748718) (lf 2072797) (lf 2072797))) (node (node (lf 7822230218758660702340) (lf 114852565098911132447113276) (lf 9298113878533520130106) (lf 7822230218758660702340)) (node (lf 1581237) (lf 139648581017726) (lf 7674728318260832927758) (lf 1581237)) (node (lf 51132727140421) (lf 864785697058848812) (lf 51132727140421) (lf 51132727140421)) (node (lf 140202699514015) (lf 1135020364117164078) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 120958896783508) (lf 3514795) (lf 954868681635692608) (lf 120958896783508)) (node (lf 68723570860077) (lf 864790093427638324) (lf 68723570860077) (lf 68723570860077)) (node (lf 114912791199888) (lf 102265185419322) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941707) (lf 864790092018352180) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1155205) (lf 8523735143) (lf 1144016568389681206) (lf 1155205)) (node (lf 8707709976289488486540) (lf 3539291) (lf 9298113889528636407886) (lf 8707709976289488486540)) (node (lf 69823216705591) (lf 1144019867394883648) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1144030864188883028) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13758734477) (lf 7852433461) (lf 138546787516470) (lf 13758734477)) (node (lf 3959873587) (lf 3473789) (lf 792714904921833492) (lf 3959873587)) (node (lf 113263053914246) (lf 1144034161046044762) (lf 113263053914246) (lf 113263053914246)) (node (lf 1827035) (lf 138546787041326) (lf 1827035) (lf 1827035))) (node (node (lf 711652314142883974) (lf 1139548160517701820) (lf 9371927876426256826426) (lf 711652314142883974)) (node (lf 94905178124558541550665770) (lf 94566925910060) (lf 7674737344151785357360) (lf 94905178124558541550665770)) (node (lf 8117504253868195217548) (lf 10604118062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 843875) (lf 1144030862041055278) (lf 843875) (lf 843875))) (node (node (lf 12148121765) (lf 3457327) (lf 9298140903429819285568) (lf 12148121765)) (node (lf 12953559227) (lf 1144013270459334708) (lf 12953559227) (lf 12953559227)) (node (lf 1728707) (lf 918839887703670848) (lf 1728707) (lf 1728707)) (node (lf 1126030764565676202) (lf 9298077846437966217268) (lf 1126030764565676202) (lf 1126030764565676202)))) (node (node (node (lf 1171591) (lf 7449731119) (lf 112157702848566) (lf 1171591)) (node (lf 34637904994319) (lf 3391851) (lf 1135020364117442638) (lf 34637904994319)) (node (lf 140200686117023) (lf 1144026464464650316) (lf 140200686117023) (lf 140200686117023)) (node (lf 68725718605901) (lf 138549069316198) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 14026940557) (lf 1024123) (lf 864793390553235514) (lf 14026940557)) (node (lf 33538661720085) (lf 3473791) (lf 7674485122781442850828) (lf 33538661720085)) (node (lf 13893214411) (lf 139646903238758) (lf 13893214411) (lf 13893214411)) (node (lf 2089183) (lf 1135009369000722478) (lf 2089183) (lf 2089183))) (node (node (lf 1269787) (lf 140204511707326) (lf 1135009369001164858) (lf 1269787)) (node (lf 9224227824150619963546) (lf 94566926385196) (lf 8191291225207982391364) (lf 9224227824150619963546)) (node (lf 52232238784583) (lf 98966650617908) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 139646433280046) (lf 893027) (lf 893027))) (node (node (lf 3154485291) (lf 3391803) (lf 1144019866924924992) (lf 3154485291)) (node (lf 12953559213) (lf 139646903238710) (lf 12953559213) (lf 12953559213)) (node (lf 48933972254741) (lf 105563720302656) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194605) (lf 9371873829932193398836) (lf 7584194605) (lf 7584194605))))) (node (node (node (node (lf 1204357) (lf 1941709) (lf 1144013269855158324) (lf 1204357)) (node (lf 12550758539) (lf 3375437) (lf 9298113888429124780108) (lf 12550758539)) (node (lf 1564735) (lf 918839886025949248) (lf 1564735) (lf 1564735)) (node (lf 14899888278) (lf 1135019266887614540) (lf 14899888278) (lf 14899888278))) (node (node (lf 1253511) (lf 811091) (lf 1135023662652096566) (lf 1253511)) (node (lf 62125695688749) (lf 3391859) (lf 1135026961187209306) (lf 62125695688749)) (node (lf 106115624304816) (lf 1144027564110495822) (lf 106115624304816) (lf 106115624304816)) (node (lf 1810645) (lf 1144008871808188460) (lf 1810645) (lf 1810645))) (node (node (lf 10403111059) (lf 2089211) (lf 927843785336537146) (lf 10403111059)) (node (lf 846776247694688404) (lf 10604290160) (lf 7674584203072756809742) (lf 846776247694688404)) (node (lf 1679437) (lf 1144052852743716988) (lf 1679437) (lf 1679437)) (node (lf 14967070927) (lf 112157702848558) (lf 14967070927) (lf 14967070927))) (node (node (lf 14832607381) (lf 8389533761) (lf 927847083871420480) (lf 14832607381)) (node (lf 68723839311931) (lf 8926396462) (lf 68723839311931) (lf 68723839311931)) (node (lf 62127843434573) (lf 138549069316150) (lf 62127843434573) (lf 62127843434573)) (node (lf 811051) (lf 1135006070465806388) (lf 811051) (lf 811051)))) (node (node (node (lf 1204359) (lf 8523751535) (lf 864793387331960886) (lf 1204359)) (node (lf 6936768500368374268044) (lf 3440987) (lf 1135019264605814860) (lf 6936768500368374268044)) (node (lf 69823350956087) (lf 105562176880704) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584816600607743361050) (lf 1144027565653999694) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 83572548485252) (lf 16778936498) (lf 1144034160575987766) (lf 83572548485252)) (node (lf 12886352016) (lf 3375485) (lf 139646433362022) (lf 12886352016)) (node (lf 14161600707) (lf 1144030862645379156) (lf 14161600707) (lf 14161600707)) (node (lf 16980353229) (lf 102258474139694) (lf 16980353229) (lf 16980353229))) (node (node (lf 1237015) (lf 139105000063196) (lf 9371900854828492554298) (lf 1237015)) (node (lf 1482905) (lf 139648581034110) (lf 8191237152325639897102) (lf 1482905)) (node (lf 51132458639373) (lf 1135001674701570092) (lf 51132458639373) (lf 51132458639373)) (node (lf 14899970256) (lf 1144027563506122798) (lf 14899970256) (lf 14899970256))) (node (node (lf 120958896734348) (lf 3383707) (lf 9298113881832055013440) (lf 120958896734348)) (node (lf 68723839311917) (lf 98964972896308) (lf 68723839311917) (lf 68723839311917)) (node (lf 6107603027) (lf 102265185501242) (lf 6107603027) (lf 6107603027)) (node (lf 1941675) (lf 9298023803242437673012) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1220741) (lf 7449927759) (lf 105560632983606) (lf 1220741)) (node (lf 8707709974640019669132) (lf 3408231) (lf 9298140911126400680014) (lf 8707709974640019669132)) (node (lf 69823216705583) (lf 1144019867529101376) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 119857371545690) (lf 1810525) (lf 1810525))) (node (node (lf 7527046280383705464964) (lf 8523800679) (lf 139646433361974) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 3506557) (lf 792723701014855716) (lf 12550840499)) (node (lf 5302231115) (lf 1144034161180262490) (lf 5302231115) (lf 5302231115)) (node (lf 17114587355) (lf 139646432886830) (lf 17114587355) (lf 17114587355))) (node (node (lf 10268893333) (lf 2089087) (lf 102262098411578) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 837764097616855084) (lf 8191291214212866113584) (lf 94905178124558541550665754)) (node (lf 8707800064226900869260) (lf 138549069316142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15839297700) (lf 119854284357678) (lf 15839297700) (lf 15839297700))) (node (node (lf 56628540203047) (lf 3408183) (lf 9371927879724791709760) (lf 56628540203047)) (node (lf 12685107381) (lf 105562042269750) (lf 12685107381) (lf 12685107381)) (node (lf 1728659) (lf 927847086958428224) (lf 1728659) (lf 1728659)) (node (lf 1941613) (lf 9371864822732938641460) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1237127) (lf 17114718415) (lf 1135019264605519926) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 3457387) (lf 1135023662652325972) (lf 91277957943850287122169894)) (node (lf 105565935583390) (lf 113258624057422) (lf 105565935583390) (lf 105565935583390)) (node (lf 68725718556749) (lf 139648580960358) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 14027202705) (lf 1040507) (lf 9298023806540972556346) (lf 14027202705)) (node (lf 12685058227) (lf 94568604278828) (lf 6493920523659648335884) (lf 12685058227)) (node (lf 14698520779) (lf 138547391594608) (lf 14698520779) (lf 14698520779)) (node (lf 1826975) (lf 1144016568389681198) (lf 1826975) (lf 1826975))) (node (node (lf 12550660251) (lf 140204511576254) (lf 1144016568390123578) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 1135001673023848492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 44535523106831) (lf 1135006072748081204) (lf 44535523106831) (lf 44535523106831)) (node (lf 892971) (lf 138546787516462) (lf 892971) (lf 892971))) (node (node (lf 3959791659) (lf 3440955) (lf 1135012667536048192) (lf 3959791659)) (node (lf 16980123837) (lf 864793391962521658) (lf 16980123837) (lf 16980123837)) (node (lf 120960574963908) (lf 105563720384576) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389501005) (lf 954862084565925940) (lf 8389501005) (lf 8389501005))))) (node (node (node (node (lf 1335429) (lf 1941677) (lf 1135006070466281524) (lf 1335429)) (node (lf 26941055082509) (lf 3457357) (lf 981896876469731404) (lf 26941055082509)) (node (lf 35738356244535) (lf 927847085280706624) (lf 35738356244535) (lf 35738356244535)) (node (lf 14094483606) (lf 1144026466142371916) (lf 14094483606) (lf 14094483606))) (node (node (lf 1187973) (lf 811059) (lf 1144030862041055286) (lf 1187973)) (node (lf 62126769446959) (lf 3424627) (lf 1144034160576168026) (lf 62126769446959)) (node (lf 13356277955) (lf 116557158940756) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 9371810775139363586092) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013723795) (lf 2056411) (lf 9298086856935755857978) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 10604306544) (lf 7674638246268285353998) (lf 11437512784544503578662)) (node (lf 44535388921869) (lf 1144052852877934716) (lf 44535388921869) (lf 44535388921869)) (node (lf 14967070879) (lf 1135019264605519918) (lf 14967070879) (lf 14967070879))) (node (node (lf 103364428988556) (lf 3416479) (lf 9298086860234290741312) (lf 103364428988556)) (node (lf 33539064504365) (lf 138547391594542) (lf 33539064504365) (lf 33539064504365)) (node (lf 14027448525) (lf 139648580960310) (lf 14027448525) (lf 14027448525)) (node (lf 109412288176133264657432618) (lf 1144013269854765108) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 1597587) (lf 7584211023) (lf 102262098051126) (lf 1597587)) (node (lf 8707709976289488486564) (lf 3473755) (lf 1144026463994773580) (lf 8707709976289488486564)) (node (lf 69823350956079) (lf 1135012668140126272) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956933029675210) (lf 116558836662356) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 10403029131) (lf 8389566549) (lf 138546787434550) (lf 10403029131)) (node (lf 3691421747) (lf 3416479) (lf 1144052852273938534) (lf 3691421747)) (node (lf 1613893) (lf 119855693824090) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 105557411676206) (lf 1826911) (lf 1826911))) (node (node (lf 10671562903) (lf 139105000063164) (lf 981886980865081402) (lf 10671562903)) (node (lf 1581209) (lf 94566925844524) (lf 7674701308757696561188) (lf 1581209)) (node (lf 100344827939109294114947140) (lf 1144008873956327468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1818844) (lf 116555749425198) (lf 1818844) (lf 1818844))) (node (node (lf 105014032031895) (lf 3457325) (lf 9371900858127027437632) (lf 105014032031895)) (node (lf 68723570810925) (lf 1135006071070359604) (lf 68723570810925) (lf 68723570810925)) (node (lf 1745107) (lf 1135009371282964538) (lf 1745107) (lf 1745107)) (node (lf 1958059) (lf 9371810779537410097204) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1351813) (lf 7449927727) (lf 1135012667535654966) (lf 1351813)) (node (lf 8707709976289488437388) (lf 3457383) (lf 1135020364117360718) (lf 8707709976289488437388)) (node (lf 69823216672815) (lf 112159112429644) (lf 69823216672815) (lf 69823216672815)) (node (lf 51133398294605) (lf 1135026963469008986) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 927820697673220230) (lf 8523800631) (lf 1144052852273938486) (lf 927820697673220230)) (node (lf 12550824099) (lf 3383707) (lf 846773493613166640) (lf 12550824099)) (node (lf 6107537483) (lf 8926396518) (lf 6107537483) (lf 6107537483)) (node (lf 14967070879) (lf 864793387331960878) (lf 14967070879) (lf 14967070879))) (node (node (lf 1253527) (lf 115457101795695841518534718) (lf 1135009369001082938) (lf 1253527)) (node (lf 94905178124557991190806554) (lf 864785695381127212) (lf 7674737355146901635140) (lf 94905178124557991190806554)) (node (lf 8707854109071898083468) (lf 139648580960302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13208400242012121219110) (lf 1135026961187029038) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11208507526) (lf 3473719) (lf 105560633294912) (lf 11208507526)) (node (lf 12685107373) (lf 8926396470) (lf 12685107373) (lf 12685107373)) (node (lf 14698569923) (lf 954868684722700352) (lf 14698569923) (lf 14698569923)) (node (lf 8389533805) (lf 927840486801653812) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1368199) (lf 13577312605488510795824) (lf 1144026463994478646) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 3457393) (lf 1144030862041284692) (lf 91277957943849737030778894)) (node (lf 139650863194298) (lf 113258758275150) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832853197) (lf 138549069316208) (lf 14832853197) (lf 14832853197))) (node (node (lf 10134659219) (lf 1007707) (lf 9371810782835944980538) (lf 10134659219)) (node (lf 12148170901) (lf 98966650789940) (lf 7674593209172499939340) (lf 12148170901)) (node (lf 14698537163) (lf 138547525812336) (lf 14698537163) (lf 14698537163)) (node (lf 17114587343) (lf 105560632983598) (lf 17114587343) (lf 17114587343))) (node (node (lf 14698143899) (lf 8523849841) (lf 9372080998813587701818) (lf 14698143899)) (node (lf 1548349) (lf 1144008872278605868) (lf 1548349) (lf 1548349)) (node (lf 52232238784527) (lf 1144013272002838580) (lf 52232238784527) (lf 52232238784527)) (node (lf 909411) (lf 139646433361966) (lf 909411) (lf 909411))) (node (node (lf 3959808043) (lf 3473723) (lf 1144019866925006912) (lf 3959808043)) (node (lf 12685058221) (lf 102263507779642) (lf 12685058221) (lf 12685058221)) (node (lf 120960574963860) (lf 1135012669817847872) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389500973) (lf 9371900851529957670964) (lf 8389500973) (lf 8389500973))))) (node (node (node (node (lf 1597573) (lf 16980484301) (lf 1144013269855240244) (lf 1597573)) (node (lf 33538124849165) (lf 3359067) (lf 9298140910026889052236) (lf 33538124849165)) (node (lf 35738356244527) (lf 105562042581056) (lf 35738356244527) (lf 35738356244527)) (node (lf 14899789974) (lf 113260301779022) (lf 14899789974) (lf 14899789974))) (node (node (lf 1253509) (lf 111830139851395718072385586) (lf 119854284357686) (lf 1253509)) (node (lf 62126769446957) (lf 3473779) (lf 9372081016405773746266) (lf 62126769446957)) (node (lf 13624713411) (lf 1135023663256404052) (lf 13624713411) (lf 13624713411)) (node (lf 1810637) (lf 1144008871808729132) (lf 1810637) (lf 1810637))) (node (node (lf 14161207443) (lf 2056379) (lf 954865383100809274) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 138549069406332) (lf 7305793436785970806798) (lf 11437512784544503578646)) (node (lf 42336231399437) (lf 837764099294576684) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114587295) (lf 1144026463994478638) (lf 17114587295) (lf 17114587295))) (node (node (lf 120956615032972) (lf 3482023) (lf 9371873836529263165504) (lf 120956615032972)) (node (lf 68723570860085) (lf 139646903238702) (lf 68723570860085) (lf 68723570860085)) (node (lf 14027448465) (lf 864793393640243258) (lf 14027448465) (lf 14027448465)) (node (lf 1958125) (lf 9371783757939645825076) (lf 1958125) (lf 1958125)))) (node (node (node (lf 7158066364012550996100) (lf 7584210991) (lf 1135009369000722486) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 3490139) (lf 9372081008709192351820) (lf 8707655931444491223180)) (node (lf 34638576148527) (lf 1135012668274344000) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 1135023664934125652) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1155085) (lf 8389566517) (lf 139646433280054) (lf 1155085)) (node (lf 3959857203) (lf 3441021) (lf 1144052852273938544) (lf 3959857203)) (node (lf 954875284410613892) (lf 1135026961791287386) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69825364451407) (lf 7516635182) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10671546515) (lf 139104999932092) (lf 9298140900131284402234) (lf 10671546515)) (node (lf 12886376600) (lf 810742499852582956) (lf 7231970450385677025328) (lf 12886376600)) (node (lf 100344827939109294114947084) (lf 105563719991342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1818832) (lf 1135023662652096558) (lf 1818832) (lf 1818832))) (node (node (lf 999903581552459926) (lf 3408175) (lf 981890279399964736) (lf 999903581552459926)) (node (lf 106115557187757) (lf 1144013270325116980) (lf 106115557187757) (lf 106115557187757)) (node (lf 1794259) (lf 1144016570537721914) (lf 1794259) (lf 1794259)) (node (lf 1663147) (lf 918833287546896436) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1613957) (lf 8523735119) (lf 1144019866924613686) (lf 1613957)) (node (lf 26941189316623) (lf 3359083) (lf 1144027563506319438) (lf 26941189316623)) (node (lf 106115691405471) (lf 1135019265209892940) (lf 106115691405471) (lf 106115691405471)) (node (lf 68725718605909) (lf 1144034162723766362) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11879456909) (lf 7986798647) (lf 864793389882146874) (lf 11879456909)) (node (lf 12550824083) (lf 3408255) (lf 96763667742768) (lf 12550824083)) (node (lf 6107553867) (lf 138547391594598) (lf 6107553867) (lf 6107553867)) (node (lf 1827023) (lf 102262098051118) (lf 1827023) (lf 1827023))) (node (node (lf 1253525) (lf 140204511707358) (lf 1144016568390041658) (lf 1253525)) (node (lf 9224227824150620029082) (lf 94566926303276) (lf 8191246189211708604484) (lf 9224227824150620029082)) (node (lf 1695823) (lf 864790095105359924) (lf 1695823) (lf 1695823)) (node (lf 108203214782563297027211302) (lf 1144034160575987758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1400875) (lf 3359035) (lf 1135012667535966272) (lf 1400875)) (node (lf 16980091067) (lf 138547391594550) (lf 16980091067) (lf 16980091067)) (node (lf 14698569875) (lf 981890282486972480) (lf 14698569875) (lf 14698569875)) (node (lf 7584194637) (lf 9298086853637220974644) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1630343) (lf 974899) (lf 1144027563506122806) (lf 1630343)) (node (lf 1450033) (lf 3482023) (lf 9372081013107238862932) (lf 1450033)) (node (lf 1581121) (lf 1135020364721520718) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 139648580960368) (lf 1810651) (lf 1810651))) (node (node (lf 12013707411) (lf 1007675) (lf 918836586081779770) (lf 12013707411)) (node (lf 12685058213) (lf 105563720572992) (lf 6936768482219049484300) (lf 12685058213)) (node (lf 14698504387) (lf 139646903238768) (lf 14698504387) (lf 14698504387)) (node (lf 14966972575) (lf 1135012667535654958) (lf 14966972575) (lf 14966972575))) (node (node (lf 14698373275) (lf 8523849793) (lf 918839884616663104) (lf 14698373275)) (node (lf 35738222026805) (lf 1144008872412823596) (lf 35738222026805) (lf 35738222026805)) (node (lf 43435743043599) (lf 105563719991350) (lf 43435743043599) (lf 43435743043599)) (node (lf 1007727) (lf 1144052852273938478) (lf 1007727) (lf 1007727))) (node (node (lf 12550774955) (lf 3522875) (lf 9372081002112122585152) (lf 12550774955)) (node (lf 16980091061) (lf 1135009369605242938) (lf 16980091061) (lf 16980091061)) (node (lf 120960574849172) (lf 1144019869072605248) (lf 120960574849172) (lf 120960574849172)) (node (lf 7315497005) (lf 981883682330198068) (lf 7315497005) (lf 7315497005))))))
set_option maxRecDepth 524288 in
private def p10238 : Prog := (q (q (ReplayFast.packedGroup 6 0x75a01dc03b02d10836106820f0795071e0e383688393072414e424b822a075a0e3c24b038e115c229826104ee10da125c1c708ae114c12e8454838f071c125825682570a74095424b823210dc0e3845304ce092c13184548497093c0f3827104860234125426784ce06ac22a42678232098c21b4045808a01420eac28903a9090609a81e481af045c06b411d836211ba037c1b9049d012e025811d00dd03fe07f827a8403080410c4029805205a2112c1190449085e05882a88283050412041d7832a06bc0eb4211834607320cac217035e09020bac1d102ea0752020c19f0081034603e80d1027f04fc122412f83fe04ba0c4c2950516062205fc23b03a2084405f4137826e06520e2c1ed0121035e07880d6808301740e28040842707441098266847f074410a807304d1078e11f84df03c5075e0eb829e844b071c12b41e383c60a6a06ac16b01a9086600b801503a5035e02d80d680af015c02440f383a2084c09b81e48167016c0794081816602040d041e383c6089406841eb8022004c03341a1816606820cac21903c9062e0b5818a82df067c02f8128812b058c04a413b836204ea06ac16f047e0a2c148829504ea078c06a416f832a05ba0c5c137031504be0ca813503d5049e1028209024e04ba103c0150022022a097c12f041107e61b680e1069507ae141816e8063069c018806a82df05ac09a818a824f049c0f840a7814e05bc1d340a7814e02841ee416f814a0e8a044c1f9011104860598206816b067c05a40e582de048203dc0af01ca01ea06dc24701b502f602b80bc8103091c040414f826a053a0ccc1bf054d030602b80c0829b07ec09a819902990256099814c8117022c0f5809484ab0494097422b85960b2401542278006002c01541818002002401540bd809202f41154093802a0044049415580a2061a09dc16f030104a60d88040824306c409d40bf83ca089a05dc129025e04940c0408d853a095c095812100aa095405f80bb055a074a03dc07b01a1011e0388205011901160238045045505460aa81e902a10306060804882eb05d4113446f82de060a21dc25f08dd096605682ce82ef08b40bb424d81ce0962079c0f304990d4608a835081b7020406d43b9845e07f41dc417783f60912029c05300a1031611b807303aa05dc06243b981da0912167c1d1046e0a52126c0b301ad07be0f7809082fb05b40be420781ea081a104c071031b08140e9410184120404126413b8276063215bc19f03990ab61158129825204ba05ac05f01690a9e0b381ce840f01fc06d41a181e6036a01ac1a10069050615b814102bd063e0c7824482f705b40bd41a581f6069201ac0fb006906f610082708357081c0d581bc831b06740c642a1840206a40de429f826e0622021c04300a105ce0c3818102e6014214ec21b049d0a4e12f84128107086c041428985420a4a0afc13502bd096e1678288829f08f40a741d98472076212cc23f0559095602a80ce82bf08f40af41e5853e0792124c29f0539089e153822681a308fc06840d5847e0352069c23f01a5091611c8248848308ec12a4189847a06220c5c23d0315069612081a4808309140204131803e04c212bc24304b509461218258849f090c12b418d848a063201ac241049d006600c803480670044019404980260122028c01b00a104be00b812e81af091c06b40db848e036a126c24104a1092e120824c837b0904125417184720ee2041c243037a095a040c083010208ac0b88173001d00b60358069005a00ca1dcc23d0476129a095c12b003e061a095c187030604ac09842d38226043c17c42cf85a20b3408782d283ab074410a823703a90a2616b82d1059a0b4c0e88215046e01cc03e828883ab01cc0ea417f8026005c0bf426d853e09b20c8c13703210ad60798013002a138204ec215046e01cc04e42ad80fa1372154c23f00fa043c06840c3816603cc061428983aa0a24068407580ea09f2152c05500550a8e0dd81ce85370ab41518226853304541dc427f881e09fc21a4297815e02c41f1429585520a94113428f851e10ec0888414851f0424085840e851305d413e4285821e10d2140c11104ff044c1d8427981d2039c1674271848209c213ac28104fd05de13a8175853e0a5209fc4e5055502d6123817501b605dc05a80b7027d05d612381ef0102020c0ba41e585360792137c16d030509ae135829703c909a60f2809b05320ab4137426783ca0aac15a829684cb09a41474141855a0a2209fc141027e003a0ebc4e30511070e14f8284834b06940e1415f82d606540c4409d83a209e413e826504ce09bc149829b013a075c0af81e48543136c0f24287812600dc055428383ca0a3414f829a84e30684125414f8312053c14382b50505063e14382b5055501d614f8270803b007403a404182de063a01fc041007e08aa110c01f005502fe09080bf019d087e1128221043e07940ea8299055a0a4a13dc2410402093213bc241035203ec12741db819a00aa0ecc1d904920aac1358277054203440f1822683b307640ed822701a20a94154827a81b3045c06c44e5856a09da271c265056d0366123807f01de0362270c0b30185070e1038250827b09140b781c3027a063226fc2ad04f1137605780d089b70ab414c4191847a05ac0cb818882ef064411480da82eb06440ba8177001d) (q (ReplayFast.packedGroup 6 0xf0a035c183045201aa067c16d0309013602680ce801f038400740f383a20854042409f813e0872077c079043e0572075c46b04c2126a074c30f04c20cf206fc2810171036e25380db08e1021e08980de801f003c085808681c3042404340df82220eba06dc2610945034612e843a817f08c405f40cb873e030e1b0811106d502fe05780df03c500b6024802c8057032c01540b987be0a1422e4095878e025422040b584be11a2055c459022210c204bc23d01e5023604b808c815307a40f740a183ce0712030c2270302018204ec09d04ba098c189409d868a0984187409b824a04c201bc0370151026610281f0812f02bc05883e4812b043c089841c800706dc0014093815a0572047c1670055023620880ad07cd022e087801c811307840ee8188810f003c1d681110769021611e8240810300e40b4405d8052072a02ac19900a9000e0668003054e0172001c18702e60664001407b81ee09ea000c001010101d600080b480d7000406d402d800200b202ec001044100ae000802a80ab00040ed401d815e0072029c1b90255011611e8136804f08b40c7402583fa0a0a00cc20b0419001e0b68006802f090c0464015846602fa009c1f70129004600881f906f9004600880e301d60d1a008c36701d20d22007c10d0321001e00f801b0309001602a80448007000400d82a48003000400a80190006032417d40038032005c104800300020b5416880b1002a004411c827904b5000e00880e900320324000801501120c22000c011002600441318027002a047c000811b00ea0b6403582508003017401381c9002207cc03a823900060004002800700fa038c0838025014a0bd40078335013a085a012c01101c6009408f80ab0032014c047406b823e01aa03ac01101d60284131805d05ea01d419a405d8022098c00a82fc804f0174173807b05ba0284013407b8032009c04f805381fa081a013c011002a017418080e305ce0be403a8338802b0ad400c401384c60b8a008c01900260054061820100320044064830c8023080417f807b0022005401380dd01c2022c16d4027804e080417f82f705ca01d419b402784020b94052833a8033006410c80270032014c09f830280a700641008263027e0c5a00ec22f0039009e0138092803b039c068401980a6006418d8201063e00741318304803b00640298093044a0b0200cc0930402006417282e304c6009c1704019812608040c6801905b20b6c13182d5044a0aea00cc099004a06340548053028605a40008019000e005c03c8131010e026c042801d012e134c0b084d0810b004400a84b909860214262409b83fe04cc07c820102c6052419d8335047208bc0768213048902660dc8092812f024c00a80990146028404282c306120464266401d802200142608097003901ae0f3806a8127017419f80530642024c158824904020d0c0fa82e7041e04fc18c8163031a0b74051821c812705d402e80f904020d0c19f826306220ca404d830101720b7403f80ef040a024a05cc20100ba0d0c1dc80f10171026e02e8201068607d411780e7048a066c09f831880a703e4100805d01060d0c0c682dd01360ee40c9817f0652066c0cb831900a60cc204dc05d01060b9c04d830101f208041a182ab09ca0b4c126409b825e0174041833f02720174173809f0146026c16e413980ba020c0088017028a0c640b281390406054a0a2c12f01e20174041820106860cfc09781f504720b9c10780f90022005c03d809b05ba03b403c84b5099e12fc0a3814b04d60aac1dc407b804a01ea097c05d01060cfc10082890685026e0088015013503e6175820105da0174177826305d2089415e40278106001c0988225004e000c0dc81548173080402e8343032e0a44198408f859a0b4403a82d681130b8416a80a3011101ae0128011002a07b4035408985c20c1c17d82f300eb01f403a408782b613242658159098d01ae055808e80bb080402e806b04c20cea035c05d00d6080419d406b80ba01ac172827705c101ae02e8201061a0094035807b831a02a2035c05d00f60c5c0098011000600040d381eb00d603c407281cd0376018203dc05d041608ec0098011002a03241768175064e02e416d8079014601ec1488065065e016409784b5010e12ca03dc0a300f2017406482ed03ee082c11d80dd01e20bfc089807b04fa09b41248089066e08740e8814503c902e607c8206810f004c0088087017212ea02ec25d00b9026e077808a80bb01740ba832480bb0bd404d819f00ba0b0a148c0130022067c0354279819209e204dc32d01360a4405682ea8523026c175819702d608b414883b9031a0b62148c23b055e0b3c19a409b8192026a02ec05d03d5086609f8314831b005400b818c83e707cc10c428984c60c420bac1a302fd04fe101821881a702bc118819b03f6034a029c011002e014a069c0e7027e034a0aec23702e9056e0ae84d902b6135a0aec16102ba1352141c0e90489042e08583aa833b06ec01e40a7814e067423e415182a2127a13ac43507ca039c2084271891e09a61318460833b0f0405183a482a311b4131849c8137097c12e8308803b007425e400f863a0c6c0074053833a05940a8403d807a014a03ac215021e085c03980750135068602d81a08323044c08a840a826f01f409b418f8322065c0c74267846a) (ReplayFast.packedGroup 6 0x60068001034e068c0e081cf049e079c04182570102014c0278017017601b403280c103a50006006819f0352003c00080150946067c0d484a7089e05c408381a9033e10a40d3848703ee082c1ea8055092604cc08c84a0802b06a40d1800f002a126c0b581a70916000422c84af001a064c21880ab046a075c24c81bf005211ec00c801d08090066058816b003100a60d48015001e064c25780010156068c24d816b086208d40eb8003093100760cc802a803308c405f80d504e6031c02c804a802b06a40d381a3033e05c40078001002a064c00c80eb02d60a3c00e8261082a099c232401d8352003c0008015034e068c006819f02e20064075816b04c2066420a83bf005600ba00cc45d08fe123c21a80b907be01f409a81f7014a08fc256401580320004007819f035205c40d181a70326037c00e816b002a106c1e280c907e208c40498488802b064c0d481a70346003c000801901be00740fb813502d6032401483b107c6103c11880af00fa00542164029819204d40b5823503ae00a4001844507ee01f414b8231002a1252014c003079100762418423079e11240fb8235000612440eb81950446011415c4019801e06a421a81a3093e05ac0cf817107be032400e4001801e067c0d4800d0032036c006800f033e06a40b881a30052126c0b583db0862016c00084050462024c25440298352068c006800f0032067c0b8802901d605ac02d8261082a0efc000802f87d608c404984768053127c1ef816b086a016c000801d881208c404984ac801f067c007801d094a034400e800f033e00342528029034e12140fd8193089a109c1e9808b01920ffa014c19f0032034200ec00f001a067c014801d03ea09740cf819308a210ac1eb808b01921002014c19f0032007612e80f88033068c017400f801a068c0d38193003a00640148037016a0a4c007825f08be07ec0b5823503ae0ef423184390116066401583e8806f116c24e843308fa038c0b5822d020a02c40ec8237095500a600c801d033e06a40b8800d034600a4075825f045a05ac02d83bd082600041f4809308e900a624e822d02d610cc1ee8029080e024c255402980b6000200cc01d033e06a40b8800d034e064c014825d04d201e409a803b006e098c00c81f5087a046423c403b83ea066401b8263087a022c01583ec805309740d481a7003a09c400e807900c606a40d381a3033e003400e802902e2021401b807f035a073c01d8263033e06a40b8807f035a006402d81f508ce0fb40b1805101ea0134035407f80fe057a042c13500b607d40d080b3024201dc08180a7006e08fc131847880c706a40d1800d003a00a40cc802b00c601e6131841680c708b40b5819f035205c401b826307da024c23c4051826a064c05383a500f20ee409282b100c6070c042814d096e05e4258403784c60f02014c25d02a1007600681a3034e064c01b8029045a05ac0178051003a038421f8419046a02c40ec80e701920fba00ec16b005e07ec02a808d010e023c1d7801d01920f82047c22d02d608d405881d903ae039c06483f4811b10341db8443046a092a028c45b091a10cc1ee81fb011603242034029834600bc0d38193093a1084240844703f604440648028806f068c006819f0352069c0c9803703ea00bc028808d04ba0324048408d84ba00bc02a805103ea03240468095011e09d41d9817700fa0ac404b842e811f05c404c822d02d605c40474099845a05ac1d480e702ee0abc12c83d8812b0f2c20f808b07f101460648050812302541e3801d07e5023e045815d08050146116816b02e209741dd808d082205740e34037834600340c981f5005e097422580c9084a0f4404583fc805f091c02d80f101ae045c06c8123045202dc01b80bd00c9003601781a7001900a61e683fb003a111a006c0830372073c029802900a205cc0068130805f06a40cf802f072a00bc0cf839304ba00bc0cf8396805f068c0d48193005e023c07b8091071e05ac1b1836d046a04440eb800307110246086816b045a043c12e8361018608d405881d901ce03241ac408f834e0e140d483a1005e06a40c980f703f60dbc1b280c906ba022c1aa408985160b3c1cd402f805e06a407b407f845a0a2c0b5826307da105c12c8478805f069c0d48193019200bc03f80fd011206bc0478003070d023e044825d0006044a044c16b011e0d841ac8235015a08c4044408f841609741b18353046a04540a0408981120d440a0407f805e068c0d4810d071d00be0d38385032606a40d381a3033e03241c880f1011e000c1cf817106ba01fc123802f035a073c01d80810152028404c402f82be0a34124828b03ee08c40b5809f02c6053c1b2802f04b2024204fc41f04b2125a047c1930352069c0d1819f01920e44078817102360d7404f81cf019a023c01d835507420e7c09a8019069a028c03c8125877203b415884b503c9027e0c981ad02be0994159834d07720e82048c3d9041e081404f8090823707dc0ff83a68233074403e81d4822706bc1c4410f84ba0daa086c25d0719042e12e8392820f098423840f984c611ca07bc0f9020e097407b4109836e001404d8184820f0e741bd825f073d03f61c0825d070503e61d0839f04c60dfa075c0eb04be097423440f784c20df2044c1df0111037e13f80df0531038621f848d0226))) (q (q (ReplayFast.packedGroup 5 0x2600d801f06c2002c1cf823501e200241c9816b003a00ac1a881d6803f0064116836b01920d6407380af06c200440058393073e032c0b5823503b1006600d8018803b06dc00340138026009400f80c9003a02b40628028802700940058013022a00a2000c157000208440bd817d033a026c067400d836e09bc000800c805700ac005838b04ba0e1a017c00100d100b6150817080570a841c4402985420d4a012c2a106c5008e1508394803f0a841cc401d85420d6a00cc2a107390056085839680270a841d04011823a01040cf81b101ca04f4094805d0085003601e817c800b003400880f70486001400a4011837a00360098011001a0ddc00f820904aa04ea008c34f00320d9c1ba82a106fa08b400f801d0692004401282ab09ca085c1af4013803200341bb835706ce004c1bf819f004604441af4023803e0dd4150837d06e2034c02c8128803300340b78376802700341bb81b3056d0036010806f003e0dc4150837d06ea004c00c80dd069e0034102816b03da0de40118071050e011a011c37505420df4116823906ae024c1af4013801a008400f837106ea05ac150837d045a08e400e82b1055e070c011821b06e60de41bd8013025a0824014835680470d3c00680210486007c0158357024e01dc011402b86ea0abc0b5837505420df4116823906f200a612c835e8047007c1b882a106fa07ec011400d8692007c1b8813506ea05ac150837d03f608b411c834f06be0de410a800c80470ac4079837880430a8407b401f800e007c0dc837e803f06ac12980f6803b0df40cd8370803706ec0034015837209ba007c03f00ad001e003800e8017001c00a4001800e0002004c075000f007c00d8187037600240038253005600b41624009800e002c0d481ab0011002e074802904ba0c2a004c02f004200cc011800b001203fc0808049003a019a014c029000d00be0de8007005206f4185800704a60272014c26104be0cf2010c007006a00a401081b504c20b12010c029000e008c010802f00c2097c03d82c6805f06ec01a4029806a06ec15f400780520a8400380330046002c1a28035035a00dc0b2834103ea02740d880c9005e0bc402480dd01da00c416f4037806600d40118021045606fc0108168806b007c00d8186806700a401980350542027201ac03505420cf201ac30b04be0d02019c03305460b12017c02f068900ce014802b054600b2017c32b0646009c199402d80460084115825d058d00ae0118021001603ec0d480ff034a00d4080802c8053007c00d81b9030d007601c80328033066c0bb401782da05ec0e681bb021100560dc800f80020732006c07301dd) (ReplayFast.packedGroup 2 0x1600e801300090076005811f0041005600a80178346091c00b401580b6017c0058397072205ac0cb822d005a016401080c906ca0d740568003005602240c5400d802a008a004c01b003a00ac004800d07190076004801b00020e32004c0090036006600580208013006400481970336006c1c980e50701)) (q (ReplayFast.packedGroup 1 0x14004825d00020dbc12380130032005c0788015001e00ba000c009000a006412e801306ba039c0fa8003000e00ac0d6802700020e42009c0c90031) (ReplayFast.packedGroup 0 0x1b00160004008800c8003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10238 : (runProg 5 (evenMask 217) (s10238,get4 s10238 0) p10238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h91 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u65 := Z2
  have u68 := Z142
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u84 := (R u116 (R u92 (R u68 Z1016 68) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u114 Z2694 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2703 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2706 114) 116) 124)
  have good : Claims4 f s10238 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u117 (R u114 Z2784 114) 117),Z5396,(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z3620,(R Z5668 u120 120),(R u117 Z1067 117)⟩,⟨(R u78 Z1546 78),Z4418,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z4998 u15 15) u120 120),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩⟩,⟨⟨(R u68 Z160 68),(R u57 Z2925 57),(R (R Z5469 u91 91) u120 120),(R u68 Z160 68)⟩,⟨Z1184,Z3833,(R Z5830 u115 115),Z1184⟩,⟨(R u92 Z1633 92),Z4550,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u112 Z2386 112),(R Z5056 u15 15),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z422 65),(R u121 (R u117 Z3136 117) 121),Z5531,(R u65 Z422 65)⟩,⟨(R u92 Z1328 92),(R Z4078 u15 15),Z6823,(R u92 Z1328 92)⟩,⟨(R u117 Z1917 117),(R Z4720 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u112 Z2437 112),(R Z5246 u87 87),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z651,(R u64 Z3273 64),Z5597,Z651⟩,⟨Z1502,(R Z4202 u87 87),Z1502,Z1502⟩,⟨Z1995,(R (R (R Z4962 u15 15) u91 91) u120 120),Z1995,Z1995⟩,⟨(R u53 Z2728 53),(R (R Z5323 u91 91) u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u117 Z2788 117),Z5417,(R u65 Z24 65)⟩,⟨Z1100,Z3735,(R Z5700 u115 115),Z1100⟩,⟨Z1557,(R Z4454 u120 120),Z1557,Z1557⟩,⟨Z2316,(R Z5010 u15 15),Z2316,Z2316⟩⟩,⟨⟨(R u68 Z168 68),(R u121 Z2944 121),(R Z5486 u91 91),(R u68 Z168 68)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z3861,(R (R Z5864 u115 115) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u65 Z1694 65),Z4586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5207 u87 87),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨Z490,Z3183,Z5549,Z490⟩,⟨(R u124 (R u92 Z1433 92) 124),(R Z4118 u15 15),Z7010,(R u124 (R u92 Z1433 92) 124)⟩,⟨Z1935,(R Z4908 u15 15),Z1935,Z1935⟩,⟨Z2447,(R Z5266 u87 87),Z2447,Z2447⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3337,(R Z5613 u120 120),(R (R u78 Z701 78) u80 80)⟩,⟨Z1509,Z4262,Z1509,Z1509⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z4974 u15 15) u115 115),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u117 Z2740 117),(R Z5348 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u53 Z2817 53),(R Z5430 u91 91),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,Z3741,Z5715,Z1126⟩,⟨Z1566,Z4466,Z1566,Z1566⟩,⟨Z2346,(R Z5020 u15 15),Z2346,Z2346⟩⟩,⟨⟨(R u78 Z274 78),(R u57 Z2956 57),(R (R Z5504 u91 91) u120 120),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),Z3877,Z6121,(R u57 Z1248 57)⟩,⟨(R (R Z1814 u100 100) u115 115),Z4646,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R (R Z5220 u87 87) u91 91),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3208 u128 128),Z5565,(R Z540 u91 91)⟩,⟨Z1469,(R Z4130 u91 91),Z7667,Z1469⟩,⟨Z1972,(R (R (R Z4933 u15 15) u87 87) u120 120),Z1972,Z1972⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5276 u87 87),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u114 Z908 114),Z3540,Z5630,(R u114 Z908 114)⟩,⟨(R u78 Z1529 78),Z4312,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z4979 u15 15),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z5361,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u53 Z2822 53),(R (R Z5450 u91 91) u120 120),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,Z3803,(R Z5748 u120 120),Z1137⟩,⟨Z1589,Z4510,Z1589,Z1589⟩,⟨Z2356,(R (R Z5049 u15 15) u115 115),Z2356,Z2356⟩⟩,⟨⟨(R u68 Z373 68),(R u57 (R u53 Z3110 53) 57),(R Z5517 u120 120),(R u68 Z373 68)⟩,⟨Z1305,Z3884,Z6725,Z1305⟩,⟨(R u117 Z1900 117),(R Z4706 u115 115),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z5233 u87 87),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩⟩,⟨⟨Z599,(R (R Z3259 u123 123) u128 128),(R Z5582 u120 120),Z599⟩,⟨Z1497,(R Z4174 u120 120),Z7805,Z1497⟩,⟨Z1982,(R (R Z4948 u15 15) u120 120),Z1982,Z1982⟩,⟨(R u53 Z2722 53),(R (R Z5306 u87 87) u115 115),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u53 Z1027 53),Z3591,(R Z5646 u115 115),(R u53 Z1027 53)⟩,⟨(R u78 Z1540 78),(R Z4366 u91 91),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2151,(R (R Z4986 u15 15) u115 115),Z2151,Z2151⟩,⟨(R u53 Z2757 53),Z5372,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 (R u114 Z2785 114) 117),(R Z5411 u115 115),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z3671,Z5670,(R u117 Z1069 117)⟩,⟨Z1553,Z4422,Z1553,Z1553⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5000 u15 15),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩⟩,⟨⟨(R u68 Z161 68),(R u57 Z2926 57),(R Z5471 u91 91),(R u68 Z161 68)⟩,⟨Z1186,Z3835,(R Z5833 u120 120),Z1186⟩,⟨(R (R Z1656 u80 80) u128 128),Z4552,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5072 u87 87),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 (R u117 Z3142 117) 121),(R Z5538 u120 120),(R u65 Z424 65)⟩,⟨(R Z1339 u122 122),(R (R Z4106 u15 15) u120 120),Z6953,(R Z1339 u122 122)⟩,⟨Z1924,Z4730,Z1924,Z1924⟩,⟨(R u107 Z2438 107),(R (R Z5254 u87 87) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u78 Z697 78),(R u64 Z3279 64),(R Z5604 u120 120),(R u78 Z697 78)⟩,⟨Z1504,(R (R Z4238 u87 87) u120 120),Z1504,Z1504⟩,⟨Z2033,(R (R Z4964 u15 15) u91 91),Z2033,Z2033⟩,⟨(R u53 Z2732 53),(R Z5325 u91 91),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u53 Z2808 53),(R Z5418 u91 91),(R u65 Z25 65)⟩,⟨Z1123,Z3737,(R Z5703 u120 120),Z1123⟩,⟨Z1560,(R Z4456 u120 120),Z1560,Z1560⟩,⟨Z2320,(R Z5011 u15 15),Z2320,Z2320⟩⟩,⟨⟨(R (R (R u68 Z174 68) u84 84) u100 100),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R Z5487 u91 91),(R (R (R u68 Z174 68) u84 84) u100 100)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z3873,(R (R Z5865 u115 115) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u65 Z1700 65),Z4588,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2394 78),(R (R Z5208 u87 87) u91 91),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z493,(R (R Z3205 u122 122) u128 128),Z5550,Z493⟩,⟨(R u124 (R u92 Z1436 92) 124),(R Z4120 u15 15),Z7013,(R u124 (R u92 Z1436 92) 124)⟩,⟨Z1942,(R Z4919 u15 15),Z1942,Z1942⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),(R Z5267 u87 87),(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3341,Z5615,(R (R u78 Z704 78) u80 80)⟩,⟨Z1515,(R Z4298 u120 120),Z1515,Z1515⟩,⟨(R u57 Z2089 57),(R (R Z4975 u15 15) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2741 117),Z5350,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u53 Z2818 53),(R (R Z5439 u91 91) u120 120),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,Z3786,Z5730,Z1127⟩,⟨Z1568,Z4468,Z1568,Z1568⟩,⟨Z2348,(R (R Z5032 u15 15) u120 120),Z2348,Z2348⟩⟩,⟨⟨Z277,(R u57 Z3010 57),(R (R Z5505 u91 91) u120 120),Z277⟩,⟨(R u121 Z1268 121),Z3878,Z6353,(R u121 Z1268 121)⟩,⟨(R u53 Z1874 53),Z4648,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u112 Z2430 112),(R (R Z5221 u87 87) u91 91),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z574 68),Z3211,(R (R Z5577 u115 115) u120 120),(R u68 Z574 68)⟩,⟨Z1470,Z4134,Z7675,Z1470⟩,⟨Z1973,(R (R Z4935 u15 15) u87 87),Z1973,Z1973⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z5288 u87 87) u120 120),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z935,Z3574,Z5631,Z935⟩,⟨(R u78 Z1532 78),(R Z4318 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z4980 u15 15),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2753,Z5362,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u117 Z2846 117),(R Z5452 u91 91),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z3806,(R Z5784 u120 120),Z1151⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z4538 u120 120),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2365,(R (R Z5050 u15 15) u115 115),Z2365,Z2365⟩⟩,⟨⟨(R u68 Z379 68),(R u57 (R u53 Z3116 53) 57),Z5519,(R u68 Z379 68)⟩,⟨(R u92 Z1315 92),(R Z4050 u15 15),Z6736,(R u92 Z1315 92)⟩,⟨(R u117 Z1905 117),(R Z4714 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z5234 u87 87),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z3260 u123 123) u128 128),(R Z5583 u120 120),(R u78 Z628 78)⟩,⟨Z1498,Z4182,Z1498,Z1498⟩,⟨Z1984,(R Z4950 u15 15),Z1984,Z1984⟩,⟨(R u53 Z2725 53),(R (R Z5308 u87 87) u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u53 Z1032 53),Z3593,(R Z5648 u120 120),(R u53 Z1032 53)⟩,⟨(R u78 Z1542 78),Z4370,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z4987 u15 15) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u53 Z2761 53),(R Z5378 u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 (R u114 Z2786 114) 117),(R Z5413 u120 120),(R u65 Z22 65)⟩,⟨Z1088,Z3675,(R Z5683 u120 120),Z1088⟩,⟨Z1554,Z4426,Z1554,Z1554⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5001 u15 15),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩⟩,⟨⟨(R u68 Z164 68),(R u57 Z2927 57),(R Z5472 u91 91),(R u68 Z164 68)⟩,⟨Z1191,Z3837,(R Z5834 u120 120),Z1191⟩,⟨(R u65 Z1689 65),(R Z4574 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2388 112),Z5126,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z427 65),(R u121 (R u117 Z3148 117) 121),Z5540,(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z4108 u15 15) u120 120),Z6976,(R Z1363 u28 28)⟩,⟨Z1928,Z4732,Z1928,Z1928⟩,⟨(R u107 Z2440 107),(R Z5256 u87 87),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3331,Z5606,(R (R u78 Z699 78) u80 80)⟩,⟨Z1505,(R Z4246 u87 87),Z1505,Z1505⟩,⟨(R u112 Z2058 112),(R (R Z4965 u15 15) u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2736 53),(R Z5326 u91 91),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u53 Z2809 53),(R (R Z5427 u91 91) u120 120),(R u65 Z32 65)⟩,⟨Z1124,Z3738,(R Z5704 u120 120),Z1124⟩,⟨Z1562,Z4462,Z1562,Z1562⟩,⟨Z2342,(R (R Z5017 u15 15) u120 120),Z2342,Z2342⟩⟩,⟨⟨(R u65 Z206 65),(R u57 Z2952 57),(R (R Z5501 u91 91) u115 115),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z3875,(R Z5868 u115 115),(R u57 Z1239 57)⟩,⟨Z1712,(R Z4634 u120 120),Z1712,Z1712⟩,⟨Z2401,(R (R Z5209 u87 87) u91 91),Z2401,Z2401⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z3206 u122 122) u128 128),(R Z5562 u120 120),(R u107 Z526 107)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R Z4122 u87 87),Z7533,(R u124 (R u92 Z1439 92) 124)⟩,⟨Z1945,(R Z4920 u15 15),Z1945,Z1945⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R Z5273 u87 87) u120 120),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨Z743,Z3531,Z5616,Z743⟩,⟨Z1518,Z4306,Z1518,Z1518⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z4977 u15 15),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u117 Z2745 117),Z5351,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u53 Z2819 53),(R Z5441 u91 91),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,Z3789,(R Z5745 u115 115),Z1128⟩,⟨Z1571,(R Z4498 u120 120),Z1571,Z1571⟩,⟨Z2353,(R Z5034 u15 15),Z2353,Z2353⟩⟩,⟨⟨(R Z330 u87 87),(R u57 Z3012 57),(R Z5508 u91 91),(R Z330 u87 87)⟩,⟨(R u121 Z1279 121),Z3881,Z6453,(R u121 Z1279 121)⟩,⟨(R u53 Z1879 53),(R (R Z4694 u115 115) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u112 Z2431 112),(R Z5222 u87 87),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z3237,(R Z5579 u115 115),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1473,Z4138,Z7797,Z1473⟩,⟨Z1976,(R (R Z4936 u15 15) u87 87),Z1976,Z1976⟩,⟨(R Z2635 u52 52),(R Z5290 u87 87),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z3577,(R (R Z5643 u115 115) u120 120),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u78 Z1534 78),(R (R Z4354 u91 91) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 Z2126 121),(R Z4981 u15 15),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2755 53),(R Z5369 u120 120),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z2882 u52 52),(R Z5453 u91 91),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,Z3829,(R Z5785 u120 120),Z1155⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z4540 u120 120),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u112 Z2376 112),(R (R Z5052 u15 15) u120 120),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 (R u53 Z3122 53) 57),Z5520,(R u65 Z415 65)⟩,⟨(R u92 Z1317 92),(R Z4058 u15 15),Z6812,(R u92 Z1317 92)⟩,⟨(R u117 Z1911 117),(R Z4716 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u112 Z2435 112),(R (R Z5243 u87 87) u120 120),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u78 Z629 78),(R u64 Z3266 64),Z5586,(R u78 Z629 78)⟩,⟨Z1500,Z4186,Z1500,Z1500⟩,⟨Z1986,(R Z4951 u15 15),Z1986,Z1986⟩,⟨(R u53 Z2726 53),(R (R Z5309 u87 87) u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u53 Z1038 53),Z3594,(R Z5649 u120 120),(R u53 Z1038 53)⟩,⟨(R u78 Z1543 78),(R Z4406 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z4989 u15 15),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u53 Z2762 53),Z5381,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2787 117),(R Z5414 u120 120),(R u65 Z23 65)⟩,⟨Z1093,Z3733,Z5685,Z1093⟩,⟨Z1555,(R Z4450 u115 115),Z1555,Z1555⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5008 u15 15) u120 120),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩⟩,⟨⟨(R u68 Z165 68),(R u57 Z2929 57),(R (R Z5484 u91 91) u120 120),(R u68 Z165 68)⟩,⟨Z1197,Z3839,Z5837,Z1197⟩,⟨(R u65 Z1692 65),Z4582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5189 u120 120),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u65 Z428 65),(R u121 (R u117 Z3149 117) 121),(R Z5547 u120 120),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z4116 u15 15),Z7009,(R Z1364 u28 28)⟩,⟨Z1931,(R Z4907 u15 15),Z1931,Z1931⟩,⟨(R u107 Z2446 107),(R Z5257 u87 87),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3335,Z5607,(R (R u78 Z700 78) u80 80)⟩,⟨Z1507,(R Z4250 u87 87),Z1507,Z1507⟩,⟨(R u112 Z2065 112),(R Z4966 u15 15),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2737 117),Z5339,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u53 Z2810 53),(R Z5429 u91 91),(R u65 Z34 65)⟩,⟨Z1125,Z3739,Z5707,Z1125⟩,⟨Z1564,Z4464,Z1564,Z1564⟩,⟨Z2344,(R Z5019 u15 15),Z2344,Z2344⟩⟩,⟨⟨Z228,(R u57 Z2953 57),(R (R Z5502 u91 91) u115 115),Z228⟩,⟨(R u57 Z1242 57),Z3876,(R Z5871 u120 120),(R u57 Z1242 57)⟩,⟨(R Z1760 u100 100),Z4642,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2415,(R (R (R Z5218 u87 87) u91 91) u120 120),Z2415,Z2415⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z3207 u122 122) u128 128),Z5564,(R u107 Z532 107)⟩,⟨(R u92 (R (R Z1441 u84 84) u91 91) 92),Z4126,Z7644,(R u92 (R (R Z1441 u84 84) u91 91) 92)⟩,⟨Z1948,(R (R Z4924 u15 15) u87 87),Z1948,Z1948⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R Z5275 u87 87),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z3538,(R Z5628 u120 120),(R Z754 u80 80)⟩,⟨Z1528,Z4310,Z1528,Z1528⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z4978 u15 15),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u117 Z2751 117),(R Z5359 u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u53 Z2820 53),(R Z5442 u91 91),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,Z3801,(R Z5746 u115 115),Z1135⟩,⟨Z1582,Z4506,Z1582,Z1582⟩,⟨Z2354,(R Z5035 u15 15),Z2354,Z2354⟩⟩,⟨⟨(R u68 Z372 68),(R u57 Z3014 57),(R Z5516 u115 115),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z3882,(R Z6473 u108 108),(R u121 Z1280 121)⟩,⟨(R u53 Z1885 53),(R Z4702 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z5231 u87 87) u120 120),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R (R Z3258 u123 123) u128 128),(R Z5580 u115 115),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1496,(R Z4170 u115 115),Z7800,Z1496⟩,⟨Z1977,(R Z4939 u15 15),Z1977,Z1977⟩,⟨Z2639,(R Z5291 u87 87),Z2639,Z2639⟩⟩,⟨⟨Z1023,Z3589,(R Z5645 u115 115),Z1023⟩,⟨(R u78 Z1536 78),(R Z4362 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 Z2128 121),(R Z4983 u15 15),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2756 53),Z5371,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u57 Z2922 57),(R Z5463 u91 91),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z3830,Z5788,Z1182⟩,⟨Z1606,Z4546,Z1606,Z1606⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R Z5053 u15 15) u120 120),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u65 Z421 65),(R u57 (R u53 Z3123 53) 57),(R Z5528 u120 120),(R u65 Z421 65)⟩,⟨(R u92 Z1325 92),(R Z4072 u15 15),Z6819,(R u92 Z1325 92)⟩,⟨(R u117 Z1914 117),(R Z4718 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u112 Z2436 112),(R Z5245 u87 87),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u78 Z635 78),(R u64 Z3268 64),(R Z5594 u120 120),(R u78 Z635 78)⟩,⟨Z1501,Z4188,Z1501,Z1501⟩,⟨Z1990,(R (R Z4953 u15 15) u91 91),Z1990,Z1990⟩,⟨(R u53 Z2727 53),(R Z5312 u87 87),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u117 Z1058 117),Z3596,Z5652,(R u117 Z1058 117)⟩,⟨(R u78 Z1545 78),Z4414,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z4990 u15 15),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u53 Z2763 53),(R Z5393 u120 120),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10238 ok10238)
