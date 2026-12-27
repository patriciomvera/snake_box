import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s36317 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7231844330904412749838) (lf 286725)) (node (lf 6715398561535624495238) (lf 1144034161046044762) (lf 8560181053094384680996) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 9371981913024715604014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023323630321834) (lf 1022439170734014478) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 3473791) (lf 6936696429023057936404) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 981880382318559260) (lf 8191345275000580702288) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1022408385884373028) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 819750798753185838) (lf 8191102048734865047574) (lf 10403111059)) (node (lf 103916265447603) (lf 1144034160575987740) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567320846287716428) (lf 1080976068271849548) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8389566525) (lf 1130525567025397852) (lf 8389566525) (lf 8389566525))) (node (node (lf 51131384569869) (lf 102263507501114) (lf 8117459189826991996954) (lf 51131384569869)) (node (lf 68723570860085) (lf 94566053756972) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 9298239996915272777818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 7231916387398939181068) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3277149) (lf 7674638246268285353998) (lf 1204363)) (node (lf 11342766245) (lf 126452897874022) (lf 8191345251910836518950) (lf 11342766245)) (node (lf 6107553867) (lf 8043618184630142189620) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 1022439171136667668) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835723) (lf 102263641554972) (lf 8191147083631627206676) (lf 112711552835723)) (node (lf 11745452175) (lf 98964099989532) (lf 11745452175) (lf 11745452175)) (node (lf 6107586627) (lf 9371981917422762115126) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 1022431475763118118) (lf 2056403) (lf 2056403))) (node (node (lf 5838659603) (lf 95666572296238) (lf 8191201127926667378710) (lf 5838659603)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451407) (lf 9298239989218691383372) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 6493920523659648335884) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1288081172219478030) (lf 1144016568994218042) (lf 6789149504627947126816) (lf 1288081172219478030)) (node (lf 16980091061) (lf 1080958476622889004) (lf 16980091061) (lf 16980091061)) (node (lf 57731273498697) (lf 1135033558257041510) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440943) (lf 8191237151226128269324) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3309929) (lf 8117459183229922230286) (lf 1105927)) (node (lf 3959775243) (lf 1144046255808168048) (lf 8560181059691454447664) (lf 3959775243)) (node (lf 51132727140365) (lf 1135006070466068532) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 1130525562327777302) (lf 7449731119) (lf 7449731119))) (node (node (lf 95667176464518) (lf 138547525812252) (lf 8560226080294565445652) (lf 95667176464518)) (node (lf 11879702673) (lf 981886979388424220) (lf 11879702673) (lf 11879702673)) (node (lf 14832672917) (lf 102262635085882) (lf 14832672917) (lf 14832672917)) (node (lf 2007269) (lf 1022420481854636088) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 1080962875676033076) (lf 6125039693076896153626) (lf 50031738724379)) (node (lf 12282290327) (lf 8855247897879028072492) (lf 12282290327) (lf 12282290327)) (node (lf 1810593) (lf 1144034160575987790) (lf 1810593) (lf 1810593)) (node (lf 3178761) (lf 8117243009348296425484) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 9060401230) (lf 7674692299359418548256) (lf 55528894275619)) (node (lf 1548465) (lf 837765193974366254) (lf 1548465) (lf 1548465)) (node (lf 132506789388457) (lf 1022408384273760268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473719) (lf 7674512145478718750734) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598057) (lf 3408249) (lf 7305586274501646270484) (lf 598057)) (node (lf 90673421238059478307651596) (lf 918828887084204060) (lf 8117504242315940200504) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1135006070466347060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 1130525562596212762) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940559) (lf 981879285827190828) (lf 6789122477532624715798) (lf 14026940559)) (node (lf 12550840499) (lf 125351037091868) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350227) (lf 9298194943326812946490) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577781943) (lf 1044938474623098940) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521691) (lf 981884783385329718) (lf 8560036932408750424090) (lf 51129505521691)) (node (lf 12416622761) (lf 837764096744439852) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 125352379449430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 7231844329804901122060) (lf 3195157) (lf 3195157))) (node (node (lf 6641602578041397330052) (lf 131950455947350) (lf 8560289137286418513952) (lf 6641602578041397330052)) (node (lf 1613893) (lf 981880382318821422) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1022401787338113038) (lf 614443) (lf 614443)) (node (lf 3547567) (lf 5903651735997144842254) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 8191075022739054264334) (lf 286731)) (node (lf 8486322024707295297670) (lf 1080989263820882020) (lf 7674638259462424887334) (lf 8486322024707295297670)) (node (lf 15436669062) (lf 1135002771931463726) (lf 15436669062) (lf 15436669062)) (node (lf 7584194637) (lf 1022401787740766228) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3342721) (lf 8191075026037589147668) (lf 11476885643)) (node (lf 26941189316623) (lf 95665565057052) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 100063611895862) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1022420480512458788) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 918829990555516974) (lf 7674638250666331865110) (lf 14161240211)) (node (lf 99517816152213) (lf 1135032458745249820) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 8855419052257054507084) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 5534662810227242549260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214813711) (lf 981886982408585274) (lf 8560226083593100328986) (lf 2214813711)) (node (lf 33538661785629) (lf 8855419034664868462636) (lf 33538661785629) (lf 33538661785629)) (node (lf 135805324288199) (lf 9372081016405773746266) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 8560081960708442816524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3375461) (lf 6936804512115580141582) (lf 1597587)) (node (lf 11879653541) (lf 1144040758250029158) (lf 7674674293757002055728) (lf 11879653541)) (node (lf 13758980235) (lf 9297996781644673400884) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 1022407285433204758) (lf 16980484269) (lf 16980484269))) (node (node (lf 7527046280383705464964) (lf 119852807454725) (lf 8117396136133673811988) (lf 7527046280383705464964)) (node (lf 1450033) (lf 918834384642424860) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1135007169977974838) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 1022418282294476848) (lf 1728691) (lf 1728691))) (node (node (lf 10134634630) (lf 1144009971924451374) (lf 8191237156723686408214) (lf 10134634630)) (node (lf 11437512781245968597014) (lf 783720898934194220) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6376054863) (lf 9372081008709192351820) (lf 6376054863) (lf 6376054863)) (node (lf 8389599345) (lf 7305577262904345001996) (lf 8389599345) (lf 8389599345))) (node (node (lf 1297054836503805968) (lf 1026932874152804428) (lf 6789194540624220913696) (lf 1297054836503805968)) (node (lf 1532087) (lf 1144008871808794668) (lf 1532087) (lf 1532087)) (node (lf 62129454243881) (lf 1144046255204139120) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 8191291194421656813580) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3457387) (lf 8191291195521168441358) (lf 581639)) (node (lf 11611234443) (lf 138547525812344) (lf 8191345257408394657840) (lf 11611234443)) (node (lf 121510062301387) (lf 9371927873127721943092) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 1022407285701640218) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 783720902088310828) (lf 6125012669280108625942) (lf 2214731791)) (node (lf 132503030833321) (lf 102262634922012) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672326) (lf 102262635151418) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523817079) (lf 1022439173552586808) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107389979) (lf 1135006071204577332) (lf 7231844337501482516506) (lf 6107389979)) (node (lf 9076626847213796245654) (lf 6863008545114027376684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 827491) (lf 1135033558256894030) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 131950321729614) (lf 7305793446681575456800) (lf 88255274378863047984037892)) (node (lf 1450145) (lf 8855274920576303972398) (lf 1450145) (lf 1450145)) (node (lf 131957033582760) (lf 1022420478901846028) (lf 131957033582760) (lf 131957033582760)) (node (lf 3211577) (lf 5682272792713718054926) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3219847) (lf 8559964871516177481748) (lf 1384583)) (node (lf 103915460059277) (lf 1026915279751708700) (lf 8117504244514963456060) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 837769592020877366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 1022413883174158368) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 1035922481221517356) (lf 7674566193072293806102) (lf 11879587985)) (node (lf 12282388627) (lf 138546787237916) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 9372026955618059157562) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121032761) (lf 1022438074846249028) (lf 8121032761) (lf 8121032761))) (node (node (lf 33537051025421) (lf 1080963975053443126) (lf 8191147086930162090010) (lf 33537051025421)) (node (lf 11585104750433446281242) (lf 8043699245025388494892) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 134705812644037) (lf 1135033558256894038) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 8191075021639542636556) (lf 3326229) (lf 3326229))) (node (node (lf 8412526040113757855876) (lf 9060679766) (lf 6936768495413189017636) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 95665565384750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056429) (lf 1022407284896333838) (lf 2056429) (lf 2056429)) (node (lf 3260741) (lf 6789095451536813932558) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8117306060842591354894) (lf 1138821)) (node (lf 3825541159) (lf 125353386246244) (lf 7305739406784581795878) (lf 3825541159)) (node (lf 7047028807) (lf 819754093999734836) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 1022413882368851988) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957921293) (lf 95666437472284) (lf 7674584206371291693076) (lf 24740957921293)) (node (lf 11142328842871013425166) (lf 837768490630152220) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027432081) (lf 9298140897932261146678) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 1022439172210409508) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 981880385338818606) (lf 6936804516513626652694) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1135033558256893980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810637) (lf 8486529206778466173004) (lf 1810637) (lf 1810637)) (node (lf 1139548160517701820) (lf 6789041407241773760524) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6375612431) (lf 1035930177937129530) (lf 6125057710773940551712) (lf 6375612431)) (node (lf 11658617006051033448476) (lf 8486529189186280128556) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9076870068535266394310) (lf 9298240002412830916708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211559) (lf 8117396131735627300876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106501) (lf 3539301) (lf 8191183109130111352846) (lf 106501)) (node (lf 15637815465) (lf 131950456012912) (lf 7231970450385677025328) (lf 15637815465)) (node (lf 1679437) (lf 918833288083767348) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 846759199962005526) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 125353251864604) (lf 8117414150532183326740) (lf 3154255887)) (node (lf 91882494582086001678942224) (lf 1035927976698888220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728709) (lf 8486421110491804434490) (lf 1728709) (lf 1728709)) (node (lf 8121131109) (lf 1022424879364341808) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 918833288956182580) (lf 8560181045397803286550) (lf 2214797335)) (node (lf 12416639143) (lf 9297942734051098345516) (lf 12416639143) (lf 12416639143)) (node (lf 17047478490) (lf 131948912230478) (lf 17047478490) (lf 17047478490)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 8191147090228696973344) (lf 11476967587)) (node (lf 2089143) (lf 810743598491795502) (lf 2089143) (lf 2089143)) (node (lf 62129454227529) (lf 1022395190134030348) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326257) (lf 5534689832924518449166) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3482023) (lf 8560289127390813863950) (lf 1630343)) (node (lf 6862972516324592599178) (lf 139647037456504) (lf 7305757431078695960632) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 9371972909123995729972) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 846761398985261082) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 7231817313704694988822) (lf 3288473613)) (node (lf 16174686377) (lf 112155958018076) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 981886981401952314) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 891816086956720188) (lf 8523800679) (lf 8523800679))) (node (node (lf 119857170497674) (lf 837769595174993974) (lf 8191075029336124031002) (lf 119857170497674)) (node (lf 66524279136281) (lf 8855256905078282829868) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876195) (lf 138546787582030) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 6936669403027247153164) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552483) (lf 138546787237893) (lf 7674737335355692335136) (lf 95119098552483)) (node (lf 12416589985) (lf 918829986730311726) (lf 12416589985) (lf 12416589985)) (node (lf 1007725) (lf 1022438071088152588) (lf 1007725) (lf 1007725)) (node (lf 3359035) (lf 6789077437138304417806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368641507460) (lf 3441021) (lf 6936669407425293664276) (lf 92368641507460)) (node (lf 103915728511117) (lf 1135001672419213340) (lf 8560280145480326545468) (lf 103915728511117)) (node (lf 52232238784527) (lf 8855274924974350483510) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085498367919390896) (lf 1022424878290599968) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 94566926450732) (lf 6125057705276382412822) (lf 1204243)) (node (lf 29140480991253) (lf 131948912230428) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 112155958034508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 1022438074980466758) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 100064484589622) (lf 8191183115727181119514) (lf 33537319477269)) (node (lf 12685107355) (lf 9371864818334892130348) (lf 12685107355) (lf 12685107355)) (node (lf 9003074085041039229092) (lf 138546787582038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522845) (lf 6936714439023520940044) (lf 3522845) (lf 3522845))) (node (node (lf 56628540203047) (lf 1026940570734198874) (lf 6936804524210208047140) (lf 56628540203047)) (node (lf 15369609413) (lf 981880384332185646) (lf 15369609413) (lf 15369609413)) (node (lf 2056431) (lf 846754801915494414) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 7674539167076483022862) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 7305658328797149446158) (lf 1138823)) (node (lf 7046766629) (lf 1144039658738401380) (lf 8117414160427787976742) (lf 7046766629)) (node (lf 1663051) (lf 9297978767246163886132) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1022424877485293588) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 98965106622492) (lf 6789194534027151147028) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 981883680853491740) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 9371972910223507357750) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 846767996055027750) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1080959575597105157) (lf 8191183113528157863958) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1144046255204073500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 8523735135) (lf 8190993956846249820172) (lf 8523735135) (lf 8523735135))) (node (node (lf 6375530511) (lf 102263642062906) (lf 7305649331493499338784) (lf 6375530511)) (node (lf 103916399665325) (lf 9371972904725949218860) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870067985174806694) (lf 9372081021903331885156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 7674692288364302270476) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3457383) (lf 8191201123528620867598) (lf 1155205)) (node (lf 3154485291) (lf 1135039056553410672) (lf 8560136023695180660784) (lf 3154485291)) (node (lf 51132458688525) (lf 98964100202548) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 1022431474689376278) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 131950455947292) (lf 8191246162823429537812) (lf 5301985295)) (node (lf 11879702701) (lf 1144014369366392860) (lf 11879702701) (lf 11879702701)) (node (lf 1810581) (lf 102260353384506) (lf 1810581) (lf 1810581)) (node (lf 7852564533) (lf 1022439173015715888) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 981883683739484212) (lf 8191345243114743496726) (lf 3825475609)) (node (lf 135802102669479) (lf 810742496161595436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827025) (lf 1035947767908483150) (lf 1827025) (lf 1827025)) (node (lf 3482023) (lf 6493929530858903093260) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 112159246712908) (lf 7674674284960909033504) (lf 8338730055520019054755)) (node (lf 17114292399) (lf 8855256906177794457646) (lf 17114292399) (lf 17114292399)) (node (lf 108807751456828358694338600) (lf 1130488178260787212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 6493920524759159963662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3473779) (lf 6493929535256949604372) (lf 335889)) (node (lf 26941055082509) (lf 783720896249823260) (lf 8560136028093227171896) (lf 26941055082509)) (node (lf 130306155323533) (lf 9371981916323250487348) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161841) (lf 1022431474957811738) (lf 7584161841) (lf 7584161841))) (node (node (lf 5436219409) (lf 918828891043889196) (lf 8191048005539336503318) (lf 5436219409)) (node (lf 3691421747) (lf 1135019264605519900) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 1026922977675739194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 990895278759051324) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 100064618463286) (lf 8191093043734633545754) (lf 981886983751221386)) (node (lf 11511308765289616048152) (lf 8043618180232095678508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876069) (lf 119854821228630) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8559982881516640485388) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 139647037456462) (lf 8191291205416773091360) (lf 99517413531813)) (node (lf 13356277955) (lf 8855355985369596788782) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 1044959917515800588) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 7674521152677973508110) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812062219) (lf 3359103) (lf 8559982885914686996500) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 837765192095219740) (lf 8191345268403510935620) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 918834385313693750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 1130524463487221792) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 6494001593950499291158) (lf 10134659219)) (node (lf 33538661720085) (lf 1035947767908483100) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605901) (lf 1144026463994495052) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056411) (lf 1022438075651555408) (lf 2056411) (lf 2056411))) (node (node (lf 51131384602653) (lf 1135007170716205110) (lf 8117414153830718210074) (lf 51131384602653)) (node (lf 9224218816401005428890) (lf 1135001672419491884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 9298185953719744233562) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8191093036038052151308) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553286) (lf 119855693889626) (lf 8117414159328276348964) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 9298185929530488422446) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859755) (lf 1022425976594284558) (lf 1859755) (lf 1859755)) (node (lf 3440975) (lf 6125039686479826386958) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 7305631307199385174030) (lf 548869)) (node (lf 8486285992611741450374) (lf 1144034161180262490) (lf 8191345250811324891172) (lf 8486285992611741450374)) (node (lf 13356253318) (lf 1080959576134516782) (lf 13356253318) (lf 13356253318)) (node (lf 1941613) (lf 1130525561790906382) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3506559) (lf 7305631310497920057364) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 1026916379263352860) (lf 8560280156475442823248) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 1080963973643878454) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 1022413883442593828) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 8560036930209727168534) (lf 12013723795)) (node (lf 101716973740197) (lf 1035953265466703900) (lf 101716973740197) (lf 101716973740197)) (node (lf 1567303803656044572) (lf 112158239801420) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 8389501021) (lf 1044959922884509788) (lf 8389501021) (lf 8389501021))) (node (node (lf 85837127663781805736280084) (lf 102263641718842) (lf 8191246166121964421146) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 1135001672419557420) (lf 33539064438813) (lf 33539064438813)) (node (lf 135805726957799) (lf 9372026973210245202010) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326241) (lf 7674638245168773726220) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3342685) (lf 8117360104038119899150) (lf 1335435)) (node (lf 11879653543) (lf 1135033558861054054) (lf 8560280133385698639910) (lf 11879653543)) (node (lf 5302214667) (lf 8486340042399976734772) (lf 5302214667) (lf 5302214667)) (node (lf 15906676941) (lf 1044959918052671508) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 5234720773) (lf 8560081965106489327636) (lf 112711552868493)) (node (lf 11745419407) (lf 1135006070465789980) (lf 11745419407) (lf 11745419407)) (node (lf 6107586579) (lf 1080963974181027894) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 1022438072832983078) (lf 2056371) (lf 2056371))) (node (node (lf 5838921751) (lf 1135002772535476270) (lf 8560136009401529499670) (lf 5838921751)) (node (lf 11437512781245968695334) (lf 6715398563727063498796) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6376087631) (lf 9372026965513663807564) (lf 6376087631) (lf 6376087631)) (node (lf 8523849849) (lf 6789068428839538032652) (lf 8523849849) (lf 8523849849))) (node (node (lf 1318945) (lf 112159246368844) (lf 7674593220167616217120) (lf 1318945)) (node (lf 16980091053) (lf 9298239971626505338924) (lf 16980091053) (lf 16980091053)) (node (lf 57731273498665) (lf 1144040757646000230) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 8117459182130410602508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3359083) (lf 8191246159524894654478) (lf 122887)) (node (lf 11745468587) (lf 138546787581957) (lf 8117504237917893689392) (lf 11745468587)) (node (lf 51132458639373) (lf 8855419039062914973748) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1044959918186889238) (lf 16175194343) (lf 16175194343))) (node (node (lf 95667109314694) (lf 139646903238684) (lf 8191345242015231868948) (lf 95667109314694)) (node (lf 16174686383) (lf 1026922976333217820) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269451923604) (lf 1135009369000886330) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 1022424879901212728) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959644179) (lf 98964972961844) (lf 6493974574551758274586) (lf 3959644179)) (node (lf 16577388711) (lf 810742498980167724) (lf 16577388711) (lf 16577388711)) (node (lf 14832771233) (lf 1080989262411497550) (lf 14832771233) (lf 14832771233)) (node (lf 3211529) (lf 8191029985643268849676) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 119855827861582) (lf 8117414157129253093408) (lf 29140078370853)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 131957033582820) (lf 1022413881831981068) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 8117234003248553295886) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 7674521155976508391444) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 94563234840604) (lf 8560226100085774745656) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1144013269855305780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 1044959918455324698) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 1026915279751708677) (lf 6936696430122569564182) (lf 10805715085)) (node (lf 12148170915) (lf 126450682937372) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 9371981919621785370682) (lf 122610379350171) (lf 122610379350171)) (node (lf 139654554501302) (lf 1044959920737026108) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 15944730714125) (lf 1026920779524898870) (lf 6936768489915630878746) (lf 15944730714125)) (node (lf 101717040857256) (lf 9297996777246626889772) (lf 101717040857256) (lf 101717040857256)) (node (lf 134706081112293) (lf 1144039658134208598) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227925) (lf 7305631306099873546252) (lf 3227925) (lf 3227925))) (node (node (lf 8412490009117514285188) (lf 8053768197) (lf 6789149506826970382372) (lf 8412490009117514285188)) (node (lf 55530505150531) (lf 1135002771931119662) (lf 55530505150531) (lf 55530505150531)) (node (lf 109412288176133264657432618) (lf 1130488178395004942) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178821) (lf 6051225688587089690638) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 8560009904213916385294) (lf 548875)) (node (lf 1384489) (lf 1080989262411497479) (lf 8191147093527231856678) (lf 1384489)) (node (lf 126457193447558) (lf 1144009971320422446) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584194605) (lf 1022405086275698708) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 138547525812229) (lf 8560009907512451268628) (lf 13624369291)) (node (lf 61026184060943) (lf 1135002771930857500) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716465226540187664) (lf 1135007169977696310) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 679987) (lf 1022424878559035428) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 95666571952174) (lf 8117360108436166410262) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1144039658134208540) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 981896877006602316) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 5682236762817187397644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375612443) (lf 1026922978548154426) (lf 8191345245313766752282) (lf 6375612443)) (node (lf 68723570810925) (lf 981879284820557868) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 9298194966416557129828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 6936804511016068513804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7305739393590442262542) (lf 1597603)) (node (lf 12416524453) (lf 131949449314309) (lf 8117396151526836600880) (lf 12416524453)) (node (lf 14698504387) (lf 9371783757939645825076) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 1022408384944848918) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 119855693643804) (lf 8191183112428646236180) (lf 918828891447050372)) (node (lf 26941189365777) (lf 100060793061404) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698569923) (lf 1144014369366933558) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 846773493613166640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12215050374) (lf 819754097153851444) (lf 7674737329858134196246) (lf 12215050374)) (node (lf 11437512780695877238806) (lf 8043564137036567134252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604055) (lf 119852807929934) (lf 8523604055) (lf 8523604055)) (node (lf 211114689265776) (lf 7674512144379207122956) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 1319057) (lf 1026932871938015239) (lf 6936768493214165762080) (lf 1319057)) (node (lf 1532079) (lf 9372080991117006307372) (lf 1532079) (lf 1532079)) (node (lf 66527500755017) (lf 9372081028500401651824) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 8560226075896518934540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3506539) (lf 8560226076996030562318) (lf 1171591)) (node (lf 12550791339) (lf 139646433427461) (lf 8560280138883256778800) (lf 12550791339)) (node (lf 114912724082829) (lf 8486529193584326639668) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 1022408385213284378) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 6493947550754970746902) (lf 3288473615)) (node (lf 11879686289) (lf 1135009369000722460) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 1135009369000951866) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 1044959920468590648) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 1144013270325116980) (lf 7305631313796454940698) (lf 120409073868947)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 131949449314382) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 131950455947342) (lf 7674728328156437577760) (lf 88255274414891845003001860)) (node (lf 12685090993) (lf 837765196256067630) (lf 12685090993) (lf 12685090993)) (node (lf 131957033566376) (lf 1022424876948422668) (lf 131957033566376) (lf 131957033566376)) (node (lf 3227961) (lf 5903633721598635327502) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187973) (lf 3375485) (lf 5903651739295679725588) (lf 1187973)) (node (lf 103915728511141) (lf 1035922479140667420) (lf 8191291220809935880252) (lf 103915728511141)) (node (lf 44535523139655) (lf 8043618185729653817398) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587536) (lf 1022418281220735008) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027071633) (lf 1035922481355735084) (lf 8117288050842128351254) (lf 14027071633)) (node (lf 12550824099) (lf 139646433083420) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1135009369001230394) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466164280) (lf 1022439174357893188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237069837) (lf 1080963973643681799) (lf 8560081968405024210970) (lf 51129237069837)) (node (lf 11585104750433446215706) (lf 8855355984270085161004) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 134705812644005) (lf 131949449314390) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 8560009903114404757516) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 138547391594582) (lf 7674638258362913259556) (lf 1368103)) (node (lf 13758931139) (lf 1135002771931185198) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 1022408384407977998) (lf 1941707) (lf 1941707)) (node (lf 3293509) (lf 6936669404126758780942) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 8191093037137563779086) (lf 1204357)) (node (lf 7046766631) (lf 1135032459349426276) (lf 7674674288259443916838) (lf 7046766631)) (node (lf 5436416069) (lf 8043600170231632674868) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 1022418280415428628) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 95666571690012) (lf 8117306064141126238228) (lf 42334217805837)) (node (lf 11142328842320922066958) (lf 918833285130780700) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178579089) (lf 9371927874227233570870) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 1044959919126413348) (lf 2007267) (lf 2007267))) (node (node (lf 10182728842672787832836) (lf 1026916381478387758) (lf 7305739397988488773654) (lf 10182728842672787832836)) (node (lf 6936804533563976614036) (lf 1144040757645852700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2072797) (lf 8855464088253328293964) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 6936615359831718608908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1812127759) (lf 1080966174076698682) (lf 6493992592248802672672) (lf 1812127759)) (node (lf 12685107381) (lf 8855464070661142249516) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394278) (lf 9372026978707803340900) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 8191183108030599725068) (lf 3227943) (lf 3227943)))) (node (node (node (lf 172037) (lf 3359079) (lf 8560117990604973473806) (lf 172037)) (node (lf 15637881001) (lf 1135039055815114757) (lf 7674692308155511570480) (lf 15637881001)) (node (lf 44535388921925) (lf 9371864822732938641460) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 1022420479572934678) (lf 7584211023) (lf 7584211023))) (node (node (lf 43433863553039) (lf 126452897726492) (lf 8191201126827155750932) (lf 43433863553039)) (node (lf 11216124826914795126800) (lf 1080963973643681820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728661) (lf 8855355991966666555450) (lf 1728661) (lf 1728661)) (node (lf 8121131061) (lf 1022425978875985968) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410071) (lf 98964972617780) (lf 8117504223624242528278) (lf 3825410071)) (node (lf 12416639127) (lf 9371729710346070769708) (lf 12416639127) (lf 12416639127)) (node (lf 1827037) (lf 8053768270) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 5682272791614206427148) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 1080976068271767559) (lf 8560081971703559094304) (lf 12013838499)) (node (lf 2089135) (lf 9297969756748374245422) (lf 2089135) (lf 2089135)) (node (lf 62129454227497) (lf 1022398488668962828) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 5682263785514463297550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3359091) (lf 5682272796012252938260) (lf 204807)) (node (lf 1417261) (lf 1144052852273938437) (lf 7674692312553558081592) (lf 1417261)) (node (lf 130306155323589) (lf 8855473082258443518004) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 1022420479841370138) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 837764097751072812) (lf 7305604289999667413014) (lf 5435957261)) (node (lf 16174686353) (lf 981896874993221660) (lf 16174686353) (lf 16174686353)) (node (lf 52233044189211) (lf 9298140900131284402234) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800663) (lf 1022425979681292348) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250946194) (lf 837769595309211702) (lf 8560009910810986151962) (lf 119859250946194)) (node (lf 11511025036863824265240) (lf 819749698234925100) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892579) (lf 139646433427534) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 7674539165976971395084) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 138547391594574) (lf 8117459193125526880288) (lf 99517413499043)) (node (lf 103366442483872) (lf 918829987267182638) (lf 103366442483872) (lf 103366442483872)) (node (lf 893003) (lf 1130524462145044492) (lf 893003) (lf 893003)) (node (lf 3391803) (lf 6936651389728249266190) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3473789) (lf 7674539170375017906196) (lf 1138699)) (node (lf 103915460010125) (lf 1144008871808172060) (lf 8560289152679581302844) (lf 103915460010125)) (node (lf 43435743043599) (lf 837769594302578742) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367650955440) (lf 1022425977802244128) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 94567060668460) (lf 6936714444521079078934) (lf 1543675923)) (node (lf 33538930286629) (lf 8053768220) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224362949183415074970) (lf 981896874993238092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 1022439174492110918) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521685) (lf 100063611633671) (lf 8560117997202043240474) (lf 51129505521685)) (node (lf 103916399648923) (lf 94563771990060) (lf 103916399648923) (lf 103916399648923)) (node (lf 8707908163813707907236) (lf 139646433427542) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408159) (lf 7231862344203410636812) (lf 3408159) (lf 3408159))) (node (node (lf 88858040197222780681601030) (lf 1026940570868416602) (lf 7674674287159932289060) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 9298140893534214635566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 1022420479036063758) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 8117261024846317568014) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 7674593210272011567118) (lf 1204359)) (node (lf 3825606697) (lf 1080990363332509798) (lf 8191201136722760400934) (lf 3825606697)) (node (lf 5302231115) (lf 9371765743541136310324) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 1022425976996937748) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017453136196747268) (lf 100064484048924) (lf 6936768486617095995412) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 1026919677798285340) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 8855473083357955145782) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1022420480646676518) (lf 2023635) (lf 2023635))) (node (node (lf 98966046916740) (lf 1080959577006932014) (lf 8560117995003019984918) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 138546787581980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909938767) (lf 1035940072535146572) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 5682263784414951669772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1288081172622163990) (lf 1135009369605242938) (lf 7674584212968361459744) (lf 1288081172622163990)) (node (lf 139100906021045) (lf 8855473077860397006892) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 1080990362460094566) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 8117414146134136815628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3506535) (lf 7305793436785970806798) (lf 1220741)) (node (lf 3959791659) (lf 1144046255204073477) (lf 7674728336952530599984) (lf 3959791659)) (node (lf 51132727140421) (lf 1135006070466002996) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 1022438071759241238) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 8926461980) (lf 8560181044298291658772) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 918836583665713180) (lf 132503030849709) (lf 132503030849709)) (node (lf 2007237) (lf 981886979388588090) (lf 2007237) (lf 2007237)) (node (lf 16980549861) (lf 1130525564072607792) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1026919680013271092) (lf 8560280124589605617686) (lf 1269787)) (node (lf 135802102669463) (lf 810742496698466348) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826977) (lf 1080983764853276750) (lf 1826977) (lf 1826977)) (node (lf 3514795) (lf 6936651388628737638412) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1135019265209892940) (lf 8117396142730743578656) (lf 1351717)) (node (lf 17114259631) (lf 9297978763947629002798) (lf 17114259631) (lf 17114259631)) (node (lf 108807751488355205487591464) (lf 1022405085738827788) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 6789068429939049660430) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598033) (lf 3506547) (lf 6789077440436839301140) (lf 598033)) (node (lf 33538393350157) (lf 810742494416699420) (lf 7674728341350577111096) (lf 33538393350157)) (node (lf 121509793800333) (lf 1080962874669400116) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1022438072027676698) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 94567060324396) (lf 8559982887014198624278) (lf 9731956877)) (node (lf 3959857203) (lf 1144026463994478620) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 9371972912422530613306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 1022438074309378108) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 100064484311094) (lf 6789149501329412243482) (lf 18143888236565)) (node (lf 12416639157) (lf 8412553061706957799468) (lf 12416639157) (lf 12416639157)) (node (lf 57731139018789) (lf 1135026961187029078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 6493974566855176880140) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 125353251864662) (lf 8560226086891635212320) (lf 125905692598437)) (node (lf 13624729795) (lf 918829989548884014) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1022398488803180558) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 8117243010447808053262) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 6051252713483388846100) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 918829986595848220) (lf 8117504250012521594950) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 8043699250522946633782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 1022439171941974048) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1144008872412823596) (lf 6789149499130388987926) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1080983764853276700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398229021) (lf 981896874993303628) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056379) (lf 1022439175163199568) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 1144014369836744758) (lf 8191201130125690634266) (lf 33537050976269)) (node (lf 1548349) (lf 981879282807259180) (lf 1548349) (lf 1548349)) (node (lf 57731273252903) (lf 9371972930014716657754) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522847) (lf 8117315066942334484492) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 119855828107354) (lf 8191201135623248773156) (lf 127005875314855)) (node (lf 56630687899719) (lf 9371972905825460846638) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056395) (lf 1022431474152505358) (lf 2056395) (lf 2056395)) (node (lf 3457359) (lf 6493974567954688507918) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 7674566188674247294990) (lf 155655)) (node (lf 8486322021408760414342) (lf 1035953267547095140) (lf 6789194543922755797030) (lf 8486322021408760414342)) (node (lf 126457193447558) (lf 9298239972726016966702) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584194661) (lf 1044959917650018318) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3539327) (lf 7674566191972782178324) (lf 11476787339)) (node (lf 1433647) (lf 1035923578652311580) (lf 8560289163674697580624) (lf 1433647)) (node (lf 62127843434569) (lf 1144014369366589494) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 1022418281489170468) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 837765197262700590) (lf 6789194535126662774806) (lf 14161207443)) (node (lf 101716973740181) (lf 1080989262411497500) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567320846287601692) (lf 1135019264605601868) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 8389500989) (lf 1044959923018727518) (lf 8389500989) (lf 8389500989))) (node (node (lf 85837127663781805736280076) (lf 102263641784378) (lf 8117504225823265783834) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 1144008871808516140) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777095) (lf 1135026961187274842) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 8117360102938608271372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8191147080333092323342) (lf 1597579)) (node (lf 12416524455) (lf 1135033558995271782) (lf 6936804530807277813808) (lf 12416524455)) (node (lf 13758980291) (lf 8855274923874838855732) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1022401787874983958) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 9060335644) (lf 6936804515414115024916) (lf 774698310208405636)) (node (lf 16040452239) (lf 1144013269854748700) (lf 16040452239) (lf 16040452239)) (node (lf 1794259) (lf 9298239977124063477814) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 1044926379995193382) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 1135002772669693998) (lf 7305793441184017317910) (lf 84023517546404981246148614)) (node (lf 11437512781245968695318) (lf 6862972516317008347180) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8523604059) (lf 1135019264605880396) (lf 8523604059) (lf 8523604059)) (node (lf 8523849841) (lf 6936642381429482881036) (lf 8523849841) (lf 8523849841))) (node (node (lf 2214830105) (lf 981896877879017548) (lf 8117315077937450762272) (lf 2214830105)) (node (lf 139100905971885) (lf 9372026947921477763116) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 9372081023002843512934) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 8560181039900245147660) (lf 3506479) (lf 3506479)))) (node (node (node (lf 188423) (lf 3391851) (lf 8560181040999756775438) (lf 188423)) (node (lf 11611234467) (lf 138547391594616) (lf 8191291214212866113584) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 981883682867068980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 1022405086678351898) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 139646432673799) (lf 8560280123490093989908) (lf 1187857)) (node (lf 132503030849681) (lf 1035930175722176540) (lf 132503030849681) (lf 132503030849681)) (node (lf 47834326425623) (lf 1035930175722405946) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007221) (lf 1022431476971077688) (lf 2007221) (lf 2007221))) (node (node (lf 6107127827) (lf 98965107179572) (lf 6789122479731647971354) (lf 6107127827)) (node (lf 16577388695) (lf 9297969755648862617644) (lf 16577388695) (lf 16577388695)) (node (lf 1712289) (lf 1135032458745249870) (lf 1712289) (lf 1712289)) (node (lf 3227913) (lf 8559964867118130970636) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 125353251864654) (lf 8191201133424225517600) (lf 55528894341157)) (node (lf 1515697) (lf 8412553062806469427246) (lf 1515697) (lf 1515697)) (node (lf 1080992019110461608) (lf 1022418279878557708) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 8191020979543525720078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1106053) (lf 3449251) (lf 8117243013746342936596) (lf 1106053)) (node (lf 97318390292621) (lf 94563771711516) (lf 8191345261806441168952) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9372080995515052818484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 1022407286104293408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 1026915281966759980) (lf 7231844335302459260950) (lf 11879456909)) (node (lf 12148170899) (lf 131948912164892) (lf 12148170899) (lf 12148170899)) (node (lf 121510733439131) (lf 1080966173204283450) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147449) (lf 1022425980218163268) (lf 8121147449) (lf 8121147449))) (node (node (lf 33537051025429) (lf 1035927978913873974) (lf 7674638252865355120666) (lf 33537051025429)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 130307766132933) (lf 1080990361923141718) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 7674566187574735667212) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 8926462038) (lf 6936723459416915230756) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 981880382318886958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 1022405085873045518) (lf 1958125) (lf 1958125)) (node (lf 3195205) (lf 6125012664882062114830) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 6125057700878335901710) (lf 286739)) (node (lf 2751782949) (lf 1080989263955099748) (lf 8560081975002093977638) (lf 2751782949)) (node (lf 4899528773) (lf 9372080992216517935150) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1022407285298987028) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 94566925828124) (lf 6493992585651732906004) (lf 7453250302387237781643)) (node (lf 11142328842871013457958) (lf 1144009971319816220) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396716465226405969936) (lf 1144014369366655030) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111830139851395718072385586) (lf 1022431475628900388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 95666572017710) (lf 8191147084731138834454) (lf 1220629)) (node (lf 103916265447573) (lf 1080990361923141660) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853197) (lf 9298140910026889052236) (lf 14832853197) (lf 14832853197)) (node (lf 1139548161054703804) (lf 5903597691702104670220) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214780943) (lf 1026922978682372154) (lf 8560280126788628873242) (lf 2214780943)) (node (lf 68723570810909) (lf 9298140892434703007788) (lf 68723570810909) (lf 68723570810909)) (node (lf 135805726941383) (lf 9371981942711529554020) (lf 135805726941383) (lf 135805726941383)) (node (lf 3326245) (lf 7231952416195958210572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7674674275065304383502) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 131950321795184) (lf 8191183127821809025072) (lf 15637749925)) (node (lf 14698504331) (lf 918833285802065972) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 792716004433461270) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 119852807454727) (lf 8560117993903508357140) (lf 918828891648401540)) (node (lf 62125695688749) (lf 100061329932316) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 9372080996614564446262) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 1022420481317765168) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 819754097288069172) (lf 8117459187627968741398) (lf 100065692762246)) (node (lf 12416639155) (lf 8412499018511429255212) (lf 12416639155) (lf 12416639155)) (node (lf 8523604047) (lf 125351037157454) (lf 8523604047) (lf 8523604047)) (node (lf 211114689233008) (lf 8117234002149041668108) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 2617548835) (lf 1026932874287022156) (lf 7674638256163890004000) (lf 2617548835)) (node (lf 2089147) (lf 6862999539014284247086) (lf 2089147) (lf 2089147)) (node (lf 66527500754985) (lf 1144052852273938552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 8191345237617185357836) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3539307) (lf 8191345238716696985614) (lf 1237127)) (node (lf 12550758563) (lf 139646903238776) (lf 8560289146082511536176) (lf 12550758563)) (node (lf 112713566560397) (lf 8855464075059188760628) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1022413882771505178) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 819749699107340332) (lf 6789095455934860443670) (lf 5435957263)) (node (lf 16174686381) (lf 1144016568389681180) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248573974) (lf 8486484160886587736122) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 882808887701962812) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868939) (lf 1144013269854748679) (lf 7674566195271317061658) (lf 120409073868939)) (node (lf 66524279136309) (lf 8043600165833586163756) (lf 66524279136309) (lf 66524279136309)) (node (lf 811075) (lf 1135039055815114830) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 8926462030) (lf 8117450185926272122912) (lf 88255274414894044026257412)) (node (lf 12685090977) (lf 9297996778346138517550) (lf 12685090977) (lf 12685090977)) (node (lf 909421) (lf 1022425976460066828) (lf 909421) (lf 909421)) (node (lf 3277113) (lf 6124994650483552600078) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3391869) (lf 6493947549655459119124) (lf 1384581)) (node (lf 97318390243469) (lf 1080958476085461020) (lf 8560226102284798001212) (lf 97318390243469)) (node (lf 52232238784583) (lf 8412553067204515938358) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085498367919587504) (lf 846764697520144416) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027202705) (lf 1080958477495304236) (lf 8191075027137100775446) (lf 14027202705)) (node (lf 12550824083) (lf 119852807929884) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 1144016568390189114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1024123) (lf 1044959921273897028) (lf 1024123) (lf 1024123))) (node (node (lf 51131384569883) (lf 1080963975187660854) (lf 6936804518712649908250) (lf 51131384569883)) (node (lf 94905178115550791936065562) (lf 918828890037256236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108474179749) (lf 1135039055815114838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 6493992581253686394892) (lf 3277079) (lf 3277079))) (node (node (lf 30239724199971) (lf 138547525812310) (lf 8117360116132747804708) (lf 30239724199971)) (node (lf 125907840311491) (lf 8486484154289517969454) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 1022413881966198798) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 7231817309306648477710) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6789149494732342476814) (lf 1335429)) (node (lf 3288670245) (lf 1135032459483644004) (lf 8117396146029278461990) (lf 3288670245)) (node (lf 7047028805) (lf 8855256909476329340980) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 846758100450377748) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 98964972404764) (lf 6789149498030877360148) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 98961281417244) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948497) (lf 8486529194683838267446) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 1022413883576811558) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 1035923580733145134) (lf 7674674279463350894614) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 131949449314332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 1026932873280389196) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 7674485122781442850828) (lf 2089087) (lf 2089087))) (node (node (lf 6375563287) (lf 1080966174210916410) (lf 6789140497428692369440) (lf 6375563287)) (node (lf 12685107373) (lf 1026915281094344748) (lf 12685107373) (lf 12685107373)) (node (lf 8781695141208057757862) (lf 1135032458745413732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 8560117989505461846028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3408231) (lf 7674692289463813898254) (lf 303109)) (node (lf 8560118009301034123428) (lf 1135039056419192944) (lf 8117414165925346115632) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 1035926877187457076) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1022424877619511318) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 131950321729564) (lf 8560136008302017871892) (lf 5301723147)) (node (lf 11216124826914795094032) (lf 100063611633692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810629) (lf 918836586618650682) (lf 1810629) (lf 1810629)) (node (lf 8389566565) (lf 1022431476434206768) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 98965106835508) (lf 8191291199919214952470) (lf 2214797333)) (node (lf 16577405111) (lf 6862999537914772619308) (lf 16577405111) (lf 16577405111)) (node (lf 14967087313) (lf 138546787303502) (lf 14967087313) (lf 14967087313)) (node (lf 3293443) (lf 5903633720499123699724) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 1080976069815566412) (lf 6936804522011184791584) (lf 11476983971)) (node (lf 12550856879) (lf 9371756733043346669614) (lf 12550856879) (lf 12550856879)) (node (lf 66527500738633) (lf 1022399588180606988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391797) (lf 5903624714399380570126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 204805) (lf 3391859) (lf 5903633724897170210836) (lf 204805)) (node (lf 26941055131661) (lf 1144052852743716988) (lf 8117414170323392626744) (lf 26941055131661)) (node (lf 114912724033677) (lf 1035926878395613236) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194609) (lf 1022424877887946778) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288604689) (lf 918828890909671468) (lf 7674539171474529533974) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 1080976068271767580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033349713947) (lf 9371927876426256826426) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800631) (lf 936852083230507068) (lf 8523800631) (lf 8523800631))) (node (node (lf 119859250946186) (lf 918834388467810358) (lf 6936714446720102334490) (lf 119859250946186)) (node (lf 94300641405253634983526424) (lf 9297978762848117375020) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1859779) (lf 1144052852273938510) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 8117261023746805940236) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565667) (lf 138546787237895) (lf 8560181050895361425440) (lf 125905692565667)) (node (lf 4765294659) (lf 8043699246124900122670) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 1022439170599796748) (lf 892971) (lf 892971)) (node (lf 3440955) (lf 7231799294908138962958) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 8117261028144852451348) (lf 1006739467)) (node (lf 130303739076749) (lf 810743593928343580) (lf 8191291225207982391364) (lf 130303739076749)) (node (lf 52232104501263) (lf 9297996782744185028662) (lf 52232104501263) (lf 52232104501263)) (node (lf 1085497268139327664) (lf 1022431475360464928) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111379) (lf 1135001673023848492) (lf 8117306065240637866006) (lf 1812111379)) (node (lf 33538930286613) (lf 138546787303452) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 1080976068271784012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 1044959921408114758) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 100064618807350) (lf 7305757414586021543962) (lf 33537319477261)) (node (lf 12550824091) (lf 1026915279751987244) (lf 12550824091) (lf 12550824091)) (node (lf 9003056068993060733092) (lf 1144052852273938518) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440927) (lf 7674584201973245181964) (lf 3440927) (lf 3440927))) (node (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 8117396144929766834212) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371927869829187059758) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 882783598934523918) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 8191048001141289992206) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 8117315068041846112270) (lf 1335431)) (node (lf 7046832169) (lf 1080990363466727526) (lf 8560136018197622521894) (lf 7046832169)) (node (lf 6107537483) (lf 837768491972378676) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 1022431474555158548) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017453136398098436) (lf 100064618266652) (lf 7674638249566820237332) (lf 81000834017453136398098436)) (node (lf 11879702671) (lf 1035926877187244060) (lf 11879702671) (lf 11879702671)) (node (lf 5839151171) (lf 1035927977907241014) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 1022424878693253158) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1080959577141149742) (lf 7674692293861860409366) (lf 1237015)) (node (lf 9002857885867424645268) (lf 139646433427484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451415) (lf 9298194953222417596492) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783967) (lf 5903624713299868942348) (lf 17114783967) (lf 17114783967))) (node (node (lf 1288081172622163982) (lf 1135009369739460666) (lf 8191093047033168429088) (lf 1288081172622163982)) (node (lf 139100906021037) (lf 9298194935630231552044) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243941) (lf 9298240003512342544486) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 8191201122429109239820) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3539303) (lf 8117450176030667472910) (lf 1351813)) (node (lf 3959808043) (lf 1144046255673950320) (lf 8117450194722365145136) (lf 3959808043)) (node (lf 44535388872717) (lf 1080962874132316212) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1130524462816133142) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 9060679708) (lf 8117504222524730900500) (lf 783705509597364358)) (node (lf 11879702697) (lf 102259816349724) (lf 11879702697) (lf 11879702697)) (node (lf 1613973) (lf 1035930175722340410) (lf 1613973) (lf 1613973)) (node (lf 2072821) (lf 1044959919931719728) (lf 2072821) (lf 2072821))) (node (node (lf 3959660571) (lf 1035926879268028468) (lf 8560289131788860375062) (lf 3959660571)) (node (lf 12282388631) (lf 8043591158634331406380) (lf 12282388631) (lf 12282388631)) (node (lf 14966988961) (lf 119854821228622) (lf 14966988961) (lf 14966988961)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 1144026464464650316) (lf 8191183119025716002848) (lf 29140078338083)) (node (lf 139650460467374) (lf 7527109347266800336942) (lf 139650460467374) (lf 139650460467374)) (node (lf 132506789404901) (lf 1130491476795719692) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 7231790287708884205582) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335897) (lf 3539315) (lf 6936651393026784149524) (lf 335897)) (node (lf 33538124849165) (lf 819749693805658140) (lf 8117450199120411656248) (lf 33538124849165)) (node (lf 130305886822541) (lf 9298239976024551850036) (lf 130305886822541) (lf 130305886822541)) (node (lf 7583965233) (lf 1130524463084568602) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715087) (lf 94567060389932) (lf 6125039690877872898070) (lf 10805715087)) (node (lf 3959873587) (lf 5772001308) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 8855473085556978401338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 999902478013808700) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 100064618528822) (lf 8117315074638915878938) (lf 18143888236557)) (node (lf 101717107974313) (lf 8486340038001930223660) (lf 101717107974313) (lf 101717107974313)) (node (lf 107598678076773038304280644) (lf 1144034160575987798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 6789122472035066576908) (lf 3293455) (lf 3293455))) (node (node (lf 125906229469349) (lf 126452897726550) (lf 8191345248612301635616) (lf 125906229469349)) (node (lf 14161600707) (lf 9298077843139431333934) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 675618016075104270) (lf 811083) (lf 811083)) (node (lf 3309885) (lf 8191029986742780477454) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10403029131) (lf 3408255) (lf 6493974571253223391252) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 95662746484764) (lf 8191345269503022563398) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 8855355989767643299894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958515) (lf 1130525562998865952) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 810743599364210734) (lf 7674593214670058078230) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 119854821228572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 1026932871938097228) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1044959922079203408) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 1144014369970962486) (lf 8560136011600552755226) (lf 51129237020685)) (node (lf 33539064504365) (lf 1026915279752052780) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 8855473103149164445786) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 6789194529629104635916) (lf 3211553) (lf 3211553))) (node (node (lf 127005875298467) (lf 1135026961791287386) (lf 7674728330355460833316) (lf 127005875298467)) (node (lf 56630687948871) (lf 8855473078959908634670) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 1022438071222370318) (lf 2056363) (lf 2056363)) (node (lf 3490127) (lf 6789122473134578204686) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155659) (lf 3342673) (lf 8117288046444081840142) (lf 155659)) (node (lf 8486322024707362447494) (lf 1035953267681312868) (lf 6936768496512700645414) (lf 8486322024707362447494)) (node (lf 126457193447558) (lf 9372026949020989390894) (lf 126457193447558) (lf 126457193447558)) (node (lf 8389533805) (lf 1022399588717477908) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3244417) (lf 8117288049742616723476) (lf 13624270987)) (node (lf 26941189349415) (lf 1080959575597105180) (lf 8560289170271767347292) (lf 26941189349415)) (node (lf 12396576851988690042896) (lf 1080963973643943990) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 846766896543399972) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 6936768487716607623190) (lf 12013756563)) (node (lf 103915996995733) (lf 125352379449372) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810651) (lf 1144026463994560588) (lf 1810651) (lf 1810651)) (node (lf 8389369917) (lf 5460875833932270125068) (lf 8389369917) (lf 8389369917))) (node (node (lf 2214813719) (lf 981886982274367546) (lf 8191291202118238208026) (lf 2214813719)) (node (lf 68723570860061) (lf 8412697176895033917484) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777063) (lf 1144034160576233562) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 8191147079233580695564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560081961807954444302) (lf 1335443)) (node (lf 15637749927) (lf 1144040758115811430) (lf 7305739412282139934768) (lf 15637749927)) (node (lf 14698520779) (lf 837768494790950964) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 1022405086409916438) (lf 16980484301) (lf 16980484301))) (node (node (lf 918813498284261508) (lf 9060401180) (lf 7674674278363839266836) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 837769590141796380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 9372026953419035902006) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 1044959919260631078) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1144009971790233646) (lf 8117450180428713984022) (lf 100065692762246)) (node (lf 93696104703966975552176150) (lf 783720898397323308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364418639) (lf 1144026463994839116) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523817073) (lf 7231790286609372577804) (lf 8523817073) (lf 8523817073))) (node (node (lf 2214830097) (lf 981896878013235276) (lf 8560036935707285307424) (lf 2214830097)) (node (lf 1135011022429913260) (lf 1135001672419835948) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454243913) (lf 1135039055815180400) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 8117504218126684389388) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3441003) (lf 8117504219226196017166) (lf 319495)) (node (lf 12550774955) (lf 138546787581959) (lf 8560226095687728234544) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 9298140896832749518900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 1130491477735243802) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 139647037456412) (lf 5903651740395191353366) (lf 1140973581)) (node (lf 11879686313) (lf 1080966172666970140) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 1080966172667199546) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 1022438074040942648) (lf 2023543) (lf 2023543))) (node (node (lf 3959644171) (lf 1135006071070359604) (lf 6936696432321592819738) (lf 3959644171)) (node (lf 135801968320663) (lf 9371756731943835041836) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060556337312) (lf 1144039658134208590) (lf 122060556337312) (lf 122060556337312)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 126452897726542) (lf 8560136014899087638560) (lf 88253503491431971867082756)) (node (lf 1515681) (lf 8486340039101441851438) (lf 1515681) (lf 1515681)) (node (lf 128108541542568) (lf 846753702403866636) (lf 128108541542568) (lf 128108541542568)) (node (lf 3178809) (lf 8559955861018387841038) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3187075) (lf 8191029990041315360788) (lf 1187975)) (node (lf 95119232770189) (lf 981879282806915100) (lf 7674728343549600366652) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 837769591484006454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 1022408385615937568) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1026915279751708679) (lf 7305631311597431685142) (lf 14026940557)) (node (lf 12282388643) (lf 8053702684) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 9298239979323086733370) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121131065) (lf 1022431477776384068) (lf 8121131065) (lf 8121131065))) (node (node (lf 51129237069845) (lf 1080963973643681797) (lf 8117360110635189665818) (lf 51129237069845)) (node (lf 11585104750433446281258) (lf 918828887755554860) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 130307766132901) (lf 126451891093590) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 8117288045344570212364) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113556504708) (lf 8053768199) (lf 6789194542823244169252) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1080959575597432878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 1130491476929937422) (lf 1941731) (lf 1941731)) (node (lf 3227973) (lf 6493947546356924235790) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 7674584203072756809742) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 125353252028516) (lf 6936804525309719674918) (lf 3288670247)) (node (lf 5436416071) (lf 6863008549512073887796) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 1022408384810631188) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 94567060045852) (lf 6936714443421567451156) (lf 1155085)) (node (lf 11142328842871013457934) (lf 819754091852234780) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16174948557) (lf 8855419040162426601526) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 1022438072698765348) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 981880385204600878) (lf 8560081966206000955414) (lf 29139004497941)) (node (lf 101716973625493) (lf 126451891093532) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 9371927886321861476428) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 6493893502061884063756) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6375612439) (lf 1035930177802911802) (lf 8560289133987883630618) (lf 6375612439)) (node (lf 68723570745373) (lf 9371927868729675431980) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 1080989262948466788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 7674674273965792755724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457381) (lf 8117396132835138928654) (lf 1089541)) (node (lf 12416589993) (lf 131949449314311) (lf 8560118009296671146032) (lf 12416589993)) (node (lf 981896882577490058) (lf 8855355988668131672116) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211047) (lf 1022418280549646358) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 119855827861532) (lf 7674692292762348781588) (lf 1171471)) (node (lf 11215841098488869093392) (lf 981884780365135900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810643) (lf 918836584336949306) (lf 1810643) (lf 1810643)) (node (lf 8389599349) (lf 1130506872374657072) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 837768495663366196) (lf 8191246163922941165590) (lf 1677910037)) (node (lf 101717107957911) (lf 783720901215895596) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587355) (lf 126450683002958) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 8117360113933724549152) (lf 11208532131)) (node (lf 1499311) (lf 810743595673223214) (lf 1499311) (lf 1499311)) (node (lf 66528037642341) (lf 138001326563388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 8560280119092047478796) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3285391) (lf 8560280120191559106574) (lf 1368199)) (node (lf 12550758539) (lf 139646433427463) (lf 7231970454783723536440) (lf 12550758539)) (node (lf 121509793849485) (lf 1026919679140855860) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144046262788341934) (lf 1022418280818081818) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214731789) (lf 819749699241558060) (lf 6936669408524805292054) (lf 2214731789)) (node (lf 132503030833297) (lf 112155421147164) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 8855419042361449857082) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 1022424880169648188) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 1144013270459334708) (lf 8117288053041151606810) (lf 102264984453258)) (node (lf 66524279136297) (lf 8412535047308448284716) (lf 66524279136297) (lf 66524279136297)) (node (lf 811043) (lf 1144046255204073550) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 6789095450437302304780) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044227608580) (lf 9060679758) (lf 8191237162221244547104) (lf 88255274414894044227608580)) (node (lf 12685025441) (lf 9371783754641110941742) (lf 12685025441) (lf 12685025441)) (node (lf 893027) (lf 1022431474018287628) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 6493929531958414721038) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3416479) (lf 6789095454835348815892) (lf 1384593)) (node (lf 130304007577765) (lf 94566053412892) (lf 8191345264005464424508) (lf 130304007577765)) (node (lf 44535523106831) (lf 8486340043499488362550) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 1022420480244023328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 1080958476085460999) (lf 8560009908611962896406) (lf 7674638256168252850316)) (node (lf 1482805) (lf 126450683002908) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 9372080998813587701818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 1022431477910601798) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 100063611633669) (lf 8117396139432208695322) (lf 18143888187405)) (node (lf 11585104749883086422042) (lf 9298077842039919706156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074085041039229124) (lf 1144046255204073558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 6789140486433576091660) (lf 3490077) (lf 3490077))) (node (node (lf 56628003266595) (lf 139647037456470) (lf 8191147092427720228900) (lf 56628003266595)) (node (lf 15369543875) (lf 8855419035764380090414) (lf 15369543875) (lf 15369543875)) (node (lf 1958115) (lf 1022418280012775438) (lf 1958115) (lf 1958115)) (node (lf 3260743) (lf 7305604285601620901902) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 6936723447322287325198) (lf 1597573)) (node (lf 3825541157) (lf 1144039658604183652) (lf 8560118003799113007142) (lf 3825541157)) (node (lf 7047094345) (lf 819754096281436212) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1022420479438716948) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 98959536390151) (lf 8117315071340380995604) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 98961818288156) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955422757008) (lf 8855464076158700388406) (lf 131955422757008) (lf 131955422757008)) (node (lf 2007219) (lf 1022418281623388198) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931263069331460) (lf 1035923580867362862) (lf 8117396137233185439766) (lf 10182836931263069331460)) (node (lf 9002857885867424759956) (lf 1135039055815114780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353229) (lf 9371972922318135263308) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 8117206980551277395980) (lf 8523800687) (lf 8523800687))) (node (node (lf 6375563279) (lf 102263507845178) (lf 6936714450018637217824) (lf 6375563279)) (node (lf 16980091067) (lf 9298185928430976794668) (lf 16980091067) (lf 16980091067)) (node (lf 9076843046387410583718) (lf 1144039658134372452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 7231970430594467725324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3424615) (lf 8117414147233648443406) (lf 565253)) (node (lf 1400875) (lf 1135039055815114759) (lf 8191201142220318539824) (lf 1400875)) (node (lf 42336231399437) (lf 1080962874132250676) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1022425977131155478) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863536651) (lf 131948911755271) (lf 8117459186528457113620) (lf 43433863536651)) (node (lf 11216124826914660876304) (lf 1135007169977434140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2007261) (lf 9371864826031473524794) (lf 2007261) (lf 2007261)) (node (lf 8389566517) (lf 1022438073504071728) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 98964972683316) (lf 8560226081394077073430) (lf 3825410069)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967087265) (lf 139646433149006) (lf 14967087265) (lf 14967087265)) (node (lf 3416479) (lf 6124994649384040972300) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 112159112495180) (lf 7305739403486046912544) (lf 12013854883)) (node (lf 17114292407) (lf 6863008546213539004462) (lf 17114292407) (lf 17114292407)) (node (lf 108807456308923179341512744) (lf 1022401787203895308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 6051198666989325418510) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3424627) (lf 6051207677487115059220) (lf 204817)) (node (lf 33538393350181) (lf 1144052852877934716) (lf 8191201146618365050936) (lf 33538393350181)) (node (lf 121510062301325) (lf 9298194940028278063156) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161873) (lf 1022425977399590938) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436088337) (lf 918828887084204039) (lf 8117261029244364079126) (lf 5436088337)) (node (lf 1466419) (lf 112158239719452) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 8855464078357723643962) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 1022431477239513148) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983751221386) (lf 918834388602028086) (lf 8117306067439661121562) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 9371765739143089799212) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859747) (lf 1080983764853276758) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 8191048000041778364428) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436579) (lf 138547525812302) (lf 8117504229121800667168) (lf 125906229436579)) (node (lf 5570601027) (lf 8486421103894734667822) (lf 5570601027) (lf 5570601027)) (node (lf 909411) (lf 1130525561656688652) (lf 909411) (lf 909411)) (node (lf 3473723) (lf 7305586271203111387150) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1812045835) (lf 3539325) (lf 8191048004439824875540) (lf 1812045835)) (node (lf 130304812884109) (lf 819750793317302300) (lf 8560226106682844512324) (lf 130304812884109)) (node (lf 61028197523471) (lf 9371783759039157452854) (lf 61028197523471) (lf 61028197523471)) (node (lf 974965) (lf 1022438072430329888) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 1135001673158066220) (lf 8191093041535610290198) (lf 1812127763)) (node (lf 31339638464533) (lf 139646433148956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1135019264605536332) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 1044943973456347206) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521677) (lf 1135007170581987382) (lf 7674692296060883664922) (lf 51129505521677)) (node (lf 12550758555) (lf 1080958476085739564) (lf 12550758555) (lf 12550758555)) (node (lf 9003074083391570215076) (lf 8855464095949909688410) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473695) (lf 8117306059743079727116) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120682653817520134) (lf 1080983766262743130) (lf 7674692301558441803812) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 8855464071760653877294) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859787) (lf 1022424877082640398) (lf 1859787) (lf 1859787)) (node (lf 3408207) (lf 8559982882616152113166) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 6936768483318561112078) (lf 1597575)) (node (lf 7046897705) (lf 126452763656294) (lf 8560226090190170095654) (lf 7046897705)) (node (lf 5302214723) (lf 837768492509249588) (lf 5302214723) (lf 5302214723)) (node (lf 16175177901) (lf 1022438071625023508) (lf 16175177901) (lf 16175177901))) (node (node (lf 95117487743115) (lf 102263507337244) (lf 8117360107336654782484) (lf 95117487743115)) (node (lf 131403519221903) (lf 1080962874132037660) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 9298194941127789690934) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 1022425978204897318) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 95666438078510) (lf 8117414151631694954518) (lf 5838675991)) (node (lf 1499191) (lf 1144052852273938460) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 1080976068808933452) (lf 6376087639) (lf 6376087639)) (node (lf 17114718431) (lf 6051198665889813790732) (lf 17114718431) (lf 17114718431))) (node (node (lf 1288081172622131214) (lf 1144016568860000314) (lf 6494001599448057430048) (lf 1288081172622131214)) (node (lf 12685058221) (lf 9371981911925203976236) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755045) (lf 9372026979807314968678) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 8560136003903971360780) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3211625) (lf 8191237152325639897102) (lf 1613957)) (node (lf 3959775267) (lf 1144046255204073479) (lf 8560172052492199690288) (lf 3959775267)) (node (lf 59929625501773) (lf 98964100268084) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735087) (lf 1022439171270885398) (lf 8523735087) (lf 8523735087))) (node (node (lf 79174434898054) (lf 138547391594524) (lf 8191291198819703324692) (lf 79174434898054)) (node (lf 132503030849705) (lf 102260353220636) (lf 132503030849705) (lf 132503030849705)) (node (lf 2007189) (lf 1080966172667134010) (lf 2007189) (lf 2007189)) (node (lf 16980549813) (lf 846777891659677752) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107144219) (lf 1080962875541815348) (lf 6051252716781923729434) (lf 6107144219)) (node (lf 100617327796375) (lf 8486313016404165951532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810641) (lf 1135026961187029070) (lf 1810641) (lf 1810641)) (node (lf 3383707) (lf 7674521151578461880332) (lf 3383707) (lf 3383707))) (node (node (lf 55528357404707) (lf 1144026464598868044) (lf 7231970441589584003104) (lf 55528357404707)) (node (lf 1548473) (lf 837765193437495342) (lf 1548473) (lf 1548473)) (node (lf 132506789404841) (lf 1022407284762116108) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 7305577264003856629774) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598041) (lf 3252619) (lf 7231799298206673846292) (lf 598041)) (node (lf 90673421238059478307651620) (lf 837764092583575580) (lf 8191246182614638837816) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 9372026952319524274228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 1022439171539320858) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456911) (lf 981879285692973100) (lf 6493974572352735019030) (lf 11879456911)) (node (lf 12282405043) (lf 119852807864348) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825607806998102042) (lf 1035930176930496570) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783927) (lf 1022439173821022268) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537319477275) (lf 981884783251111990) (lf 8191102050933888303130) (lf 33537319477275)) (node (lf 12416639145) (lf 8855274919476792344620) (lf 12416639145) (lf 12416639145)) (node (lf 107598678076773038304280612) (lf 1080989262411497558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 6936696424625011425292) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 131950321729622) (lf 8560280130087163756576) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 9371864819434403758126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1022399588314824718) (lf 811051) (lf 811051)) (node (lf 3350935) (lf 8559964868217642598414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3441023) (lf 6789122476433113088020) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 95663283355676) (lf 8560289158177139441734) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 9298077847537477845046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007735) (lf 1044959918857977888) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 819750798618968110) (lf 8117315072439892623382) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1135026961187029020) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718491165) (lf 1035940071327055948) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389566557) (lf 1022439175968505948) (lf 8389566557) (lf 8389566557))) (node (node (lf 51131384569877) (lf 918836587625283642) (lf 8117450182627737239578) (lf 51131384569877)) (node (lf 33539064504349) (lf 1080958476085805100) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 1080983765390327898) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 6936768482219049484300) (lf 3244321) (lf 3244321))) (node (node (lf 127005875364007) (lf 1135026961925505114) (lf 8191237164420267802660) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 9298194936729743179822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 1130524462279262222) (lf 1663147) (lf 1663147)) (node (lf 3211601) (lf 6936696425724523053070) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p36317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108431984df1032206c428882710921f642f1868906d94d0e11d85e90bca1c841d883b30dba305c5d88c5526a607c431d87d70f464d0a9b9c6030bd617a430e86191862313c35a870909ee13e462284a50a5e13b299dd36b10f621ac11d83850de6180c2f585e90e4a316c30e86191862313c2a486b50e1213dc27c8c45094a13cc61c813b0c7a106c1b585e326761f5a9b5c3850fa24dac63192ad15414dae11d935326cb0ec460b5355a57e21aa9a9c2dd269f1bcc1b353418a964d0299bc0df017d4a8e2fb86a509e521b6091832a908b0ff42be47378e6e4d4a39dc61b0e191cde39b8aa1102a4cdc377873b188a04fc1cb8c6109fa4d9239dcc39017230fc9b58c61269e220c39d8779266e0dec31f86ef072a141c5a182390c2a0dc49aa886d108a4dec37d83a9182e048c0d081610e1219e42f1841925454d569bd819f02464d529b5c397266d4d3e31f86ef26f64daa99bc63f0dde4dec9a793370ef21cec441936b8e361b4c61f5337987e4dec61c933726a94d969bd939f09b54d3e37d934f09ee4dcc630871126e631849b28c450c7e4dec31386290c4230c45a18c4f083a4daa9b9d365188a4db49a7d365188a4dec9a793728e6f1cdc43e9382a6e71bec9b98c610e221c3c2f6869706f14dce9b28c450c7e1bbc9bd872518b64e745a182390c2a4e0c43e873726e64e7e2108c38a6e720544229372a73b4dec37d89451286091c30f82cd06f24e0c13d82eb05da21f439b8815273a30c420e84d7093630fa9cec48f26be117c33a822d0ada07929b2c9451286141c945528d884e129428684f2a5171bec9458379251a0bac17693648e8f1d1c031528b8df617fc126824f25154e6e3bf87cb90be1f2a9ccc4fb15414e5e11685c8a72b211443787f68f9f20943e753938936132a39fc73f0f2d4de630e866aa69f4e0c43e8737102a4d3c27b86f109b610749bc53918c8e19c29c7c8490bc54e363228720a717142c387869509d94e261fe9042a7070eb49c18c62a6c31bec35482eb05da4d8427a53878e6e21b2125c24b0c014e161f8845ea6ff4dfc406481390f6204a9c1d37b07560ea45d88c170c7e4b1a98ec063263a0d62096c1010259129e25384a900594dee9bd9381875a318a9bfc86510fd4df61b183d28b03152c2c0537b8a5a30e29bcc51118614dde11382210ae14d4630d9350a6eb154c2ab8202a6e7135c34385e290871cfc42185e2a6e3178c146884510de1e7a9b7c7090bc621ac43d8842a6db13f4550536b8c22152437783ab07522ec460b8239252e4b1a9b4c73b10354d9e4378814a6cb10b49b053638116052c9b0c42b00594d7e214842500594ae695c8814a6bb00a40a8535b8b3a15fa9acd34710fd4d5e2aa855700591fd642887f4a6ab0ea460b53058c564c129a9c3ab17614d4637d86bd072e1c329a7c13f15414d362a8862526091e9e1ca91d08e73152c3e987d70e6e1ce43cf883510920a4c2c084730bc51cf639e87a6a69715fc9a4c7a1268f219441b5345847a0a329a1c239055a0a3294ad2950bc54d061fe8580a67f20e4428880ea67b178c40c933b90a2212299cc2cd04f54cde09d80b90246068299ac23d05ba0dba999c72518c54cc635e850f0e154cbe28986bd0e151fce26b8447102621ec3f9532d8cba195c926532b8936108426f5329902621ec43547a390a21e8a993c6ef047a0a4c38d93258f4621444405323809e080432592daa64300e407e811aa63f0d5c031931d8f9a1d1e4278746a6370f64202431d807a08840d781e486270c4c34b831ca633013c11182990401029601c8271014903fe434877c81fb03fc07e86aaa62f00ec16f82e9023507fe37081fea62b14f43385313807601c2988c5530b1e1802987c1af03c54c3611685c6a6171b1418b43db80a20f6c20153098aa215541f951d18446088413d51c9a392103c20691caa393474420991c8a60f39cc2078e74a60b1bec1238600a5e7090c9795303809e0894038530184360d4a97fc14f02a20ddc97ec4eb0c014bee07d811aa5f3090c31592f7884e180297ac8690f514bce32582a6a5e3014403851db8cb219748ed52ef80724b9a976c109094a0542975c5530dee1b7435552e984e64b7a973c0fb061e046a972d2df014e4b8e315827aa5c30dc40a752df8072029296ec8690f0d4b6e110804f035e081296cc29925af013c1118206a5ab0dbc0d092d38fa621bc3b952d18dda174c26d8369102619f4967c73f10d61c222e9c6ed0fa21f6439f873b10d6206c26c84db0cf6174c38452cd81720672965c36d0d161372964c6f50c421aec38652c78dde1b5438d52c58b9e1c24435873f0fa2214c1b385df0d19173e2e785d50d1a0d9c961c85710ca1f52960c6ef255a4a8438d52bf90f61f4295ec6f92577129427652b98e6e21f2944d28909e94a7630b929ca533152435c861125314ade37a86290d7a0e8c38652b585c20c6a959c5510add4ac60dd82a904bd4abe37c842709e54ab6377813d070608ec1b552ab82920dba954c12303354a9e0ef92a58aa20fc42bb52a3894a13ca950c87d253f21bc3e9529d8126098a94dc2db06cd4a660e28560a52f178c43e929590de2112949c2dd06d94a46378814906d521e643d8878a51f1cec441528d89e61aa41bc528b89e64a2625584ad005907fe2a9864b03fe1662205c3db0815) (ReplayFast.packedGroup 6 0x172439185a9220624644b78973824635924b7cea50c764ff441b88650f42048c4b78d6f05260eb411e8cc692df06340d591a69233048c5f345a98e461abc37685a903e20a241438d651b3e048c0d5911b21de3f7c1e9834d075a036c1bd8c5319ba3d141cf935317362c343e8861502ee4b3a2d4c20f008e031448c8be7056a048c3d5911b226e217c1a8874500c6103c20491308b4f1ca4103812b00e203146b48c9d12de25cc904923f0b4e16a432b9229243e442291fcd69245e491c906910f042204cc98f840f0826490498d923ea41304ac6b486592411487e099931ea41304ac392865d195644dc0d583ad23b6061c0c7918918324a126b4cd6917d6195c9049229064244226b4cbbb0cb219749318321226d315e05e8085010e180260cc52f02a52ffe27181529777196490f4857840e172409580711776215ca0c8bff193e169488781ab236606340c3902722d6020c0614bff97d616946b481230cae44225f5d20d245e0c848874bbb9b3a30146528da71ada07c409191030dd243ea42bc12b10ae30246b88ca91b4207c409186592205215e0958beb1776327c64582ad16aa06ac1e9837b072a31d41cf86f30b4a1b5c2a5863518321acc9e1929b0fae1f5442888651072215c2be868d0cba131489b4beb97d62ffc6b482ad02462e74a0d834d18ae0e7c0d583d2a837197488a4beb8b4a487c0f88beb0246197489b521f8cba487aa0ccc091ae232a46d09417824607c487c528f83e2440a903c4070aaa0f7435547fda40e489419091068e371bbc31e847b0e364a3c3fe541581c2504e04380bea823012c02782a6a81f1bc43798cd2a64b18fc29680b9258e4c94149540d8a5a14ac69a425f8c22071412f540b8c761b4438d52878aae17e40f2827ca4074a1c901855b24f150260ad816f1ea9501e25286aaa80b50140b981771e5d5016861816f1f5942fe034801d03c942e685f8fc508de42e28a4d00121ca064c8a45403a29e43ac0c99006a803006400d8150a7ff152c9fec63b0db207c42bf53fb859a0a0a39fc73f0fa14fe69a4828ca7ef0e3444653f5859a091c13e51e5a7da41c23dfc7d510ca1efc19250f3a3e243cc19091e48f3721443cd53f3807200fc2478468a657058c7224933a28641f40b18f5a80cb24f449780130022019400b852f1272056420389371266052405c83fd1fdd4a6e11e929a93e70aa414649db8a3201ac036852f13e6276c4e2814926554fc6321866ca7df126c28e84d88ff721443fd53eda7d63d7c0b19146a7d7056c0b78f5086cf1bcc11e8366905f0bec3dcc82f10a21ee29f4c039007a0aec121827ca7cf0ea44cd53e5905a21943cc53e38bea19c29dcc7a30fad4d2e432849927714b0e961868c852318ec36c81f126960a429f0c1c51d114f7e1068ea6a7974f2c03153dd807200f433685f504f94f6e3218592a7b30f1433653d78dde1c6a9eac647058619b29e9c83710ca1fe29e8c851105d4f3e42f874500c54e9624592f5a74a018a14cc2990405215643788550d191d8643487608e9f1d3c97a82b6a79b2d1c1c08b64a7974ed43a153c98efe06a29e3c4c708ea27029e2c7cb0f5503fe07f874ea7870b6c16e8c18a78321fc9dfc8650f7d4ef635c93bb90ca4ee642b868c8f6b21f417d886f0f691d664338758a76f4d0c3eb533f8dae132499f857ca76b21a43a7539da76a14749ce53b59ab6149c69f53b381d201c29d8c49500e14ebe0758070a75b0e0458453ab8cd20f4a4f9c9f313e201c29d4d29f0f794e9e031848d274b1d1442f8800a7470f2c3364a19942e286403853a181c201c29cfc1eb0691206e37c86fb02a50556369851d0936136440d88270fb2220c1b585db0e35054e0aa802102a54e762908d3485a70b4c1688070a70708ec1c2836aa7030dac99984dea67708540e353338fb61f8440e486d8db621b2998c6f926614cbe37a932e901b219440645e98bd2309c39bc7372701212641387fc8bd34ccc6308629168608ec3108c4f0a92189c618861b18b61bcc30185e90bca4cec9ce8c630e421b7436f8c55182e18bc16e9383188a10742f1884910a21f5c955539da66631843138c31273a10749c18c44a73b4ccc630861b18b618c43148b430476188462785490c4e30c437986030bc6212442887d710324e0c622939d07062a829ced2cb15414e660768070a5971bcc0a084fb25954e0e9998c6126764dce2f585e92577142c95d533ba66631843148b430476188462785490c4e30c430d8c5b0de6180c28c933b18c618c461f8c390da6106c94b871aa6774dcc9998c610c4e30c49cc933aa6f71f843ed533ba66631843138c31083a14643148b430476188462785490c36316c37986032676318c318937aa6774ccc63086271862107428c8629168608ec3108c4f0a92186c62d86f30c064cec9bdc5e31092214440c814909b54cee31a9382a6671bcc99d8b430c3e18ac62d8c31266614643928c6326f614bc6228c3902921074319848309b6206442887fb08f602e49c1c3b317614dee27c93738a5e3112999d33b1686187c62d933326762d0c3128c4f0a92187c62d85e90bca1c8436386dd0dbe30fc62a8c170c5e0b741d98bb1024607c4195935b26d71f049a1c85110714cee379838526d621ec435933b18c64dcc62d823b0c064d0c28c852f188a30e461f81490936)) (q (ReplayFast.packedGroup 6 0x72601a81c8839700d40e541c7806a071a1f3c03707cd0f9601b83e487d300dc1f440998062026204dc031013502560188094812f00c404b409d80620272092c0450249045601981148177010c05d41f5808e07d20fbc04703ed07ce02381f2822f00cc08b41cf806a073a0fcc04703f1044e019811290671bcc9494401809210021ffc04907fd15fe2a5857e905721bc415482790f6211a404c87b1065200e43d88088f7721ec3dd400f909e003a3f4c84f0fd11e2642787888ea7213c3a947ad909e1eb23f7c84f10051f9e42787ee8fc3217c3f3479390be1e4a3b1c85f0ec51f163f087c48f3b1f843ce477b8fc21dea3b8c7e10ee1204641388108ef3209c3bc476f904e1dba428c851271d20b643288628f6f21943db482390ca20b23efc7df10451fb63ef87ec900f1f7c40348418fbe22223f8c7df0fe1209641288408fbb20943ee47af904a1eba3cac8250f291e2e412878a8e6321a4398481f90d2207a3f2c8690fc90a1e43382868f1f219c3c7468d90ba1a32426c85b0d19212e42c868c908f214c34645e3909a178a3a5c84b0bc51d2642385e280c71d2c03147438e92018a3a0c74300c51cce3a08062801f1ccc00747358e6a003a398c731001d1f6e3ed87e1110a4f5a4b9c62f0a964d6a4b7c52502920da434586ef06d6178434285db27ae25ae43e881590de205426f436f8de60dba1b4c6f306d10db6379836c8e131bb438444db8de2136a26fc6f109bd135e37884d689b31bc426c44dd8de213722afc5490abd15862a4856092cf012ca09491980964cda443c55327b51cee30e93f28deb1bd439d48578dee4e3241cc2212645029607280a4906f014498d412d809a04b23e8c221261d1efe01d92fa8403013c1004203809e080a102c04f040908260278208880b0144202440380a2100a204c0510811102e028840a8e431bdc3904207809e081a0f1c03d03c513c637c84f089df1be427744f58df213d2276c6f909d913ce37c84f28f0f1be495d470f8dea1c3a055c0390155029e01c80a68373155c0dc43df8aaa0f7a08dc03b0235030e02580c28b33154c2cc4129809a04a2095c04d0255030602580c0817b012c05e40bf809602fa054c039015102b601c80ac824f013409345718aa215c22bac5510ae9165e2a985968b2b154c2ca45938aa6164a2c8c5530b21078601e81e083d300f40f441e5807a07920f3c03d03cd0fce01f83f286f31bec1bc45738aa215ca2bbc5510aed1c4e37a87128e231bd4388470d8dea1c32385c6f50e151d1602594148e5f1bb4a07472d8df24a32372c03d217d16b630f93e88b571be495145a9809e4dd22b7c03f2611076e65281db0c062ee464d863b0a961bb4643856f1946167c64b848b0c46189463e8b510472320c05c8529083611fc9ca85e28b4f05242e992908adf101c64d8c870dae2ee431d854b091615f441b88650ff2169c037856f0b92102492045a79936321c2458bb90c76102464180c10a5202e423f8421208614bc647456f80de16a2245c3fd1905101e653872319450aae1d6815283b7076c65289691946122c0378bb9193618ec2a58c870e46329c2048c83018202e429483fd20864cfc297849b191d0a1e397800e83df03645cd41dd9772321c64d84091906030405c83fd2055076e0ed89690256122c64d8ca30b3e325c2a885ad0b36321c4b589670dd21b040ee93770e5907762a886c10ade4ddc1f7921321f6101c06c811f1ad248420edc1eb0b36328c3968bb91936167c64b8969091608d40ed8b51055632940ee8c1507160a1c144806f0b561abc0f7857b042604ac37487230b4e329c37285510d8215bc1e183ef080e4942372cc87194a25ac4b383d3075a1e1c63845a79fa2444c05e8025080d122e2e488570b4e1bb4103812b00e2122c3df8745245e2fac88787230dca326c6438bb9194e18ec0d591b307a60dec1d68c71047a20e23dfcd9b1946300ca0b8d6a8e8b04ac10385c90e5a1ba49029105123207c44b9472d9936167c64b85510dd248142bd8f45244d122e062812b040e16a410e87bf145e28ac6cd8ca3180635ac0f8812321fa43ec20b848b03564372245c13900c61d1442f88870f56200439682b7091608e499247bf8b5204ac10385c90f7e2ee464d859f192e15442d5863b190e25ac4b386af043a031437686e90e46329c0d583d3075a0dec638823d12de15ec0f791310f0f0dec376811f00c61d0c3a2886910be1e1c3bf87ab056e094c30a8bfd030e06a41b587d1074e21ec177879710d6072c13181770e112ff620491b692df08f487d91a1031a061c4b747bf8b5204ac10385c90f7d2fde400848c8f7f1b3c37686e90e463a943df891997fa24642cf857b1c5e2fdc898d1131e8b1b0420383d90add1efe0f882871aca367c09181ab07a60dec1d68cdd05ba1efc9a94ea5a1f624640918d6f1aca06ac1e983ad0c7646841bd8cc7031a061c11e896f86d61f4e9dc82928b5304ac10385c90b52366c6518c031ad6048c94745a98256081c2e485a91772326c31d86cb190e25ac4b380c50dda1c8c65381ab07a60eb41bd8c71047a1f4c107896f1072446c89b8139081244c46b4c3fd173520e62a5818706d61f5c4288839108a320a5cdc40f274925be6438c9b0812320c1fe91d48fa7152c881857f234e20d40c3886f0fa60daa2d4c12b040e) (q (ReplayFast.packedGroup 6 0x152c36c93baa7f70e3462f4ef78c823bda953c6c1254d4fd615493eea7e708ec1c29352a7df02e4320828ea7d70b74436484d909a132a9f4c5ff04fd4f6e09186db27254f0e21080b90c8211ea9d2c2dd06d14e562e98368a71f4e3c62e837f19cd4e3e1c6838718494e361128206a7174e2c1c6838917454e2e62e838f16814e269e282b6a70b04f41b4538385c20c5a9c0c37102a54dfe3b08740a6eb077c3128576a51b0e6c38950bf85b60db27a2c23b06d5325e17086aa8e0b0214061448b80fe4b7a203c1d304f5076e24581db0e0a101a63ec4272519101e2038c968917076c382935b194e3d140ed870526b6329c9ba8ca50916145c63e841d0a261c3c1cb90bf18e21f64559814926d24dde27d84da8917122c647537583b61c14203d35b080d4dce3b78184a6df1e1c2f59330a6b71b7432487209d4b4dfc2654c83884e188c1f8853908bd1c166418705194e18f428c8ea519454cfe0d981e0992f1af465247058a5e1c12643c3d908051c166418519191e321c298849b192e1af43824c978a62323c643849b1906146464b87058e0a3292426c8111099325e0ed8531191e321c24d86f1190e328c36685190a661c2c3108c970a921ac45dc83f5080613241ee880b25d60b5c42a4bb98c921b742cc8591044e172a382c4210de20ecc1d68bb918e2190411e81491c5e137c3828819103a21449bd868910dd3a963648ea4a677212423f5337a66625ba98fc5130e1d4826113820090b7482442d531b871a1c2295dc3e50fda018a93fc6210d761c2a904d36911064f5a889c0830179326e07c812683b7321c9048c9b19461b2c98f81db26364aec6528c87264e328c64d8c8308120ff4889927ea577326c98d8c871906102431c83fd2576323c28384a5076613bc5dc92e10172410a943c41b250d4ca611985c4a64f08cc2e453238842126c41a883b26ce212440884df08fe064c267531b9936321c36b851919464c6c98fcca70c6e3a963918ca50a264cbc35e8ea4a637321c28c8c9b0a5e323c641849b0c720ff498d8ca51946321c8898beaa637326c6438c8307fa18e42978c8f0a324aea987c4c92613203440b52bb990e126c65186d709922fac40592bb26ce4a4c63e4ea58e1e2acc31483971d494bee3d78742a5db48fc26d47db8fb625ba972c2db06d14b8604180c2a5ab03f408d52cb8e861ebc15a525f8a2a151a85fc37b072e42fa889d2ab222548fe9948708a17f25bc63844d78c464e12160c083017d076e0ed82c1190e0ecc653852b1946326c31b86cb27ae22049a18c871936152c641840907fa2114374925e8917142c9b9870a8583076c64d854b0a32328c36584d7194a0b042978c87194e320c31b93d7110221f49a19367108a167c2458c968583076c65184d7194a326c3658519191e48fc653863727ae21f49b38c8709360b0464d86370c4e42fa91fcca30a32326c6418639265e188464b859f247d135e39192ca858331f420e84d709f62aca15ec2c1057a01c2245c6c10c42122c38552cf8a1a4af2965c3b3194d4b1616d836ea577166c2cf8c97244f188c36083f12565076e91381daa53708f494d52ab8c424cba94dc3870e124d541b548698d7a1c3a0edc1db2546326c5dc8481190621a465380b9194618ec94d8c8708124e22951c0e101814a6e365852f190e323c1fe849b242611f228bc6270a2e1c2a949c49b09f24a3e20e84d690d321a444087fb0c7602e423e83fd190d4a3628484eca513141c27652878dda08f41c3936ea4c708a40f4525184621712923c42109ad40ae16582c700e13d162968c82891713dc99885171566323c63e813f083a136a219c7430f5e0ada0eec59b0ab9076e0ed8ca303ba489c24592272056329464d8c870dae2ee431d8ca70dde21a444084331e89489e9048c86a057076c6519227091607763748c871772326c4b68409190607741fe80b901be40aa245cc9b177218ec91f848aa48308f41b7523f990e326c2978c83191e0ff424d8bea8917076c90f848b081249fa245cc870916326a913c723194d487e11885c8a4271fe440684c8a423037c0604ef7847221420edcc87241225b40ed8ca319362ee431d92110c06188431386290b86325c63e8b510b3e08e46438c9b0a96102464183fd108a106c77b91d4a42325b40ed8ca3193648442cd859f192e1aec95984b50e1548464b681db19362ee431d8c830172326c64383fd0a96211441d884908fe10849988c8ea41314a464151d5a52a20d2898c5330e41444e2cf8c968867328c9e88c9b0c76152c30186210c4e18a42e18c9718fa2d44358859f04721574428843508661074941850f191d42fe643852b19361b5c7a2c6bd0e1a0e5c1d18ab31d4b31c49608b508e73190439c41ef809207ba5cdc0491735276e37989da9c5f1bcc9c047f38de21fca6b4c6f325a9315e37692c4982b012c62b4bfd8aa24a1a5f5c54b267d28be20e92ca82ab1bcc0aa4a2b8df24a222e8c03925c9173e2e885ce8523152c14848458dae2112444c6f9271521ee31f932690df1bcc95548698dde502a433c173281121960b893ea90c71bcc94d485f8c3e4fea42ec61f27e90a66027829890b71bbc9f748598de64e0a429c03526751e9e12387a6909f01f4970484780fa4bb21b5c6f306d515762a4855c822300cc088457d8a9615f20e6c0350399) (ReplayFast.packedGroup 6 0x20c9ab5519aada5462ac8c5f92b21565e026804f28f15656abd8e851d820be47095593819237eaac8c28128ea09faabbc65b1ce930d62bd8c349a37167468d4c4b8aa2154c6258c4f0b4a3132ab9d5731dda104c77e53dfaaee4f7c749558f85f2519aac6c7472b171d94089556981b655a2ac4ce5302ba3722ac3cec102ea3712ac2c03d00720a02abfc5f90d4e15442ab869304fe09eca8d957eab07033cac0c077012951d62a8855728e955fe18b81e4aafb04cc2195559aab23152abdd57b1c2e0bcc706557b85ea0bdc74455799d360bd470755778432084c7405575806e00d47455573882e10547735571819e035c6e754858ec25212ab7c033006e3862ab3d5671b9205bc70b556782e2559aab6c01900ce029aab5c30f2a4955a603d80bcaacf05d46d942b18cb60ac2ab2d5651d7a083c7535565843a084c74a55639ce2056c72a55618ca24ca2aafc8510fae0db2aaec2891c09556e32d8eb6aa973bfc0b08e5eaa6f15442a9953683070da40c1876f0fb154dea9b954b160716942d78b02aab3167462d555781f2046aa92c5510aae5492aaacec51d8610f46e255539c9e392417b8e08aaa30354219554f8092011471b554d8042046aaa5c5510aa65526586859f1609551e2f084dcaa8b15442ab822d03c9550e24d84d8859f0b3c3385541aa1a15baa9fc06b00de039c0768bfcaa7b20943a148998aa6155420242b185120ac2449c895113201c2448c891112601c2228c45107e554ee16482330cd9546e01d951aaa733a4c71182f71d9554de2a885532a6b2c1c58a859d161d54ce43e929f06d154c67818e7f02c205cc73187bf1c4554be39887a8aa5b54b46e8816f1c3d54b60b981771b65547678181612a394bee97d82aeaa573bf432e8ebcaa5301c4117822b04f9549e3c78732aa4b08ac0f255239cd6399417b8e0aaa430aec336551f88de07baa8ece631e0605cc0bb8e231bb2546e07d951980fa4d5aa8bc6930e15545640e937b06d1503e361940eaa2718949595511844a0812a87c1af03c1543635e8516aa17039496f550983ca0c741168592aa0f16649048590aa0b15dc11692b2aa07540c3965155a2aa3dc40b1908eaa07143417086a90d2e0fac3df84c2aa033e748fd8259246d53fe07280ed08c553f606e9112a9f7199c3308600a9f3109c28484f0a6c31aa49b0424d8bfe09341278a2aa9ef126c26f4a89875a29665468a5915122a2aa7ac12322712a263918a88a82b4a4c27c9414a9e70e5c37a467585a619ce33a85e50ce521162a58844a9e3195c23c536189ea10b49b054ef89d24a2a9e4d3cf279153b6312827ea9d70f842ae52a58d824a92a74c6c303be539e1cf8314a63f03441578095276a1ea252cc6bd14b22a1c541c61b265d29d62de86430cd5296698f851714f6182454494d906f64cbc314862114b22a0c2d7839714f208ec1d08a7505b607142af8829257e4d3aa72c1c510964f442af54e390861e5aa70c8511095537e297872083d308b40f454dd85b2209aa6cc6ad29b22a0c35a86b9151629d428994db87421c3aa6cd4d925562a2aa6cc6af1511535e16f86aaa9ab08ec9a746278c4e50daa69c23b14b153462cd9226a99f06bc10052a78c564a9aa66c69d0629532e0ef862504f553261f884c2a81f1894a0754c785ee071aa62c1272987041408186aaa983053c1d580bc88d317942f9846288c311a42f58460a97f0bac1268378a97b0444a5dc3530f9e1d9aa4fc40d07aa044ca4f83e4a97315ec0fa54b78b0a1012a5ac589080952ce0b7809ca96305bc08954af81ea056c08954ad8b8e52b42bb54938c3a524aa56c5c9295718642e354a98a7e19c2a53c6230c3a5262a52c6c30aed528e1ea83e4a9430124022912e85631d0c3d782b0a59f109c967549f8fda1da2a4ec411279d526e2f585ff04f51c4e31486bf0e25116622584590c01526611985ca80af06b402b80590f2a1f3c3c581f706aa167c0e55497896212ec3555495a686212aa49c56507e5524608386aaa91f03cc089548d83660792a45c309023552262b581e4a90f15b42e554858222001c04a548386760cbc3555481a8a6044aa3fc07d014d51f619081ad03ed51ee03d80db017d51e63538699069151de03f80e7014d51d611481e4a8e708ac0f15471807e01c2a37c0cb019246b2a36c0d7019a3fea0fcc20f03f151ae199812aa8d308f41475467835a071aa32c26d03c5518e71182f91d25518611e92cd25a60daaa2fc1f12649517623784cea8b7038c056545981ba0302a2bc07d02a1515631f93d6a7fb0b649fe54538ea61d92a28c1010251513e16c8324a89b08e49f7544b82460c92a24c23d2521511e314870ca88b18a4a21c3a30e1951060e286b90abd50fe2f0836ea87b0d6ca1dc2df26151a1634293d6a8730e0443154378d7e0e843865435847a21baa19c5d50e1150c6121827ea85f071417d542d8842190423f541385ba504a3e2c1f110d91a363e2868ca85702e420d829328531cf42f154278f561f2c1ac5425870e05049ca5423870e2c62a10c6c32565502635b86152811507e36c86cf1b35507611e93eea8370b741c3938482ab05040aa531b8d6e4c6aa0cc5d312dd505e31e92c6a82b184c91f5413903a4da49bd888310de176c963540f83be15c2a05c6d903e24ffc9b5d36b064550261c58708a7fb)))) (q (q (ReplayFast.packedGroup 6 0x4acab2bc60b04c1595631c83fd26461602b29c811099d59469a18580ac9f10742f1885126f62064517564d80fa02aab25c2cd2c93187c3385647847a0b740f88323051a59163d187c0a99b1a3ca664407848a101ab21d2e1018602141bc564185ba052424d92c3274958fe30686b50abd58f6216802cac7707f40dc44ab895610ac2765305884e4c12b1cc49100e150a6210942927dd58de30f9635848e09eab11d62b297d4fe60f893f92c45557e379955eac6708e412f56318c1e15240e282390712210c3cb929ca6d707c49b5962f8b3e4ffab16c2430c3e18020ffc40303fd57c631f852d017257c49eb562b8046009c0a852ed883a13e497648898e2217ac44456298dde18fc11e88510fae20641b7868b09b9538e156823929c60982b13c09307123dc2b12c79d10ed588e2ce93fea70b0b6c1bf9384a9ab0b6c1be94d4abf31ae43eb87d527a21edc2af86e905f550ae320942aab5704d4ad555b1881a56c2abfc5e72afd000e0248002a97b04dca5e53238a464c8a903c051240d1fce20e87f2a9df14acafc52a98a564aa2a56c2332959138627094ee99071444641542589fa50923edc5250fb52ff62f38bfcac430b74a6a54e78c92539ab04c1372c114ebe02693ae9a830d6c6a055a3826e568a04cc0cd013157be21595eeab1f0834ac7551980725462acec0df2b3954ee30f953aa96304d4a5854b9842652e2a63c217298d504e2929412ab9b08b4ae65611845a5842a44c22d291157a621495e8860708ac1815487845a521aad2c23306c5519e1069466aa7f179ca9f55918bce5642ac1c15d2b05211631c884494eb186453a546584525192a37c0cd28dd51b606c946ca82f14b4a0b429984460a6299ac6f326694b9e01d92e694f32a2453c54cf80f656929bac221299d1b0e3619374907306bc41c47d1807a1f42a73c6dd2a0d40c60c6818f20610b9617294e6a8630aeca1853c38a464f0aa74c2df06b653a2b0fc6e10b3158761178070ac3708c42e5561981ce02b2b0bc6c10ae950860f0942103c55856027802d03fa049ab09c0e1058158462b681e4ac1f059c089560d81ca57aab05c0df2225582617b811681ff03fc0d4560781ce115ca3f48218ea62082b02cbb90b85580e2f285f504f5580601f80e708aa01c400f83f2abff06a415b87ad0f0157f611893988113022c0448600abf703b4118866905a9571e07395c6a9cf0b8c0164a2b9456052c01653a985ba0cac9d4934e992f1bec64b4d5d8bc2176c3fd934308f2195c2be4297852e305606f8c14888b106c2224d4185be539a69bcd411a6e148c6ae4d418a52147c6a0428f8c6a0a3a33fc6810cfe178aafcd2a90ef6221496355e7abce117aafbc4ad09d957c6af8819cabeb037416055f3820a514427955f18ef2220aaf7c025005212ac0a784f2abdb038caf5c07d25bd51c630e82310cd251c422f55e981420236124808cabcf18ac96f8460abcb0ff42cf8beaa91f04bca4755e38666049aaf0c6190ae1577e2cf8358a9230424a4855dd888205f4aecc0752bb1576e2e192a58c464a92aecc0c7012d099e1338600abaf116405355d5806e104c3a355d387aa10341f247f18fe2018aae8c021017d0a0e07080be84f309e42f68282ab9f0b9498555cd8ada171aadcc1e12a260792918c0e3014d15ae362856aa03f038c96f4eaf80ee025a609c23300e1304625284f2867b0cf41a286aa801730448d58eaf2b7248dc29c8533203e002c6098f7e801748cc91a8f7f02ee035c91884130016458a609d5b9246e14e49198533246a30448d5817701ae3abc25e909b1826572e3b091638efa06a280fd5cd22c6572c80f55cd982246aca289107031a407ea3d901eab9730440c491aaab733044adc91aaab9301ec06d80a6ab8f115405355c581f204a2609c113295e03cc609432d866a0cb435555c1a8fe03ec03e92cf02a156fe11692f0ab73062c0c78c1280174ed43f2800a9d5f30448d58ead1d5e04d409c81312136489488384b3097e03e4adf4c13a20e51448b14c11878e151429d92370a8206acae291072b92571c60895b72b720544ae64c11a44a570488395cb045a089c8f487fd032a458c0a980fb075a426c18982f71822306c28e8c12ab8f48dc25284ed12ce571aae5d107032a458c0a880832b8d572691b83a9075e5724ae581532b9b06548b155cb894a13bc276808b029d572691b8021017a571e0cc901eab8b48dc094812b28a200841d79163017a065c80f55c3894a13baae0d233247219cc32b86e91ad6147c6bf55bfa906049a005c44302ee0f940058096ab7b01f42e855bb80925272adcc013003601c2adbc011003201c2a42d3b5290956d62218096ab67530c09455b180920f5495d430386060792ad7c2330b8d52be09a94aeab5b01fc0408600ab5700cc0d4877d0efe1d849e78005022556a62b683f28a0b1c1c282550f8442543aac6c0332b194eb656193ad1535026603a843d01310b3e30f82ceab4f144c43455a581b64b7a389c03901c601c214fc3a50e250a5e14b829f0c01568e07a82f7022156862c5840a8ad715ac18e559f808e1f9e3a187cf06a50416082812887ff08340d681ca80071f9c3a3800307fd567614d8203004602f2432c8651e36057c79254438c521a4ca215589ab1205d40af8db6ab3709ec14080e5014d52ce06794b2ab33) (ReplayFast.packedGroup 6 0x173c1d08727150659c4a86851324fe5e745c48a6d16d60504998579d8e4e5884b8b87d91aee2c1468993692f3705046a15671953e310ca868141185e4cc6b538d4389f659c23c3c3a307421e1c343979d0e4e0dec36782dd0a1649fc9988d432f365c7c536579b8c7a142c93f872706f60b74379823b2c425e643eb950d2d12344a998c6f3168230dca86823b2c4218f461796890fad1e1ebce837b05ba1b3cb72887d0742142c998927f0bd61e1c39386cf1a865e7a3c3c63d27ae14643c34d438e4e0b745bb979b1a855e7e61e9791186d5e7630d9330af375884bccc1c50c2257e2bcbd3a52c4205045c657958c7a14849eb57938e4e35b46a697918c7a149c9eb578f9a8a5c346a4576f96f25dbc67b578d86ca0e9abc5d40d17c64f5abc4d71f18755e1eb25866d2f0b16fc9d8576f84765dbcb9f5783ae3e2de2bc0d71f19ed2f8e31f8be2aeff5da41de577daee20f4abbdc5092eb15de612182a6aeef17ac2f9866ca6e74dcc3ec57758e4e3172bb9c37f17655dc6037836284c308ec57a82611a095dbe39f968eaedb18749c842618c2e024cb9f83830e7e0982bb5c59b0dd52f8e31e8be2aed3090cb4f861f0c8e4e449ea827b282208b49d85767a6320f4abb2c48f0ce55d8e3218594ae770b7432382c32ec62e3430f824304fe34fca3d9417054e21fc0f5973aaec753549bd9761910a5d7ea0b8d3ea92b152ca4a93feaebb4d0c9ff575b86960f4abacc48f0a8d5d5e1e9975585860ef2a26c2ad289953b612394eca89f0d34a275657847a0e0c04982ad269e1cfcb2b575382824cd2ba8d2bf10c55d06ba0870aae9f16f42c856b185ba0dba9c9c2dd0de20524b9296b127255d3630f866cae974d549a75749870a4fcc9aad3550e115c36321970cae8f1edc17d5745817211f2b95c54b2e555d0e01f803908cd551e15c9546ae831a54276573f87065882a9dc22b2c0654eab9ec1f10faa5cee9df8322ae73009c0a75651aca2203ab9bd5c904f95cd636781f127fe5cce3748322ae634cd49db93feae5f1864335545f8472517ab96d47b2c261192b86c6192e195cae0f8942aaa8f090ca655393aa8e0dba984c1230a3e04fc9c9930909b15ca6379823b2d13106cb445349a6920a4ab93c227040d4b0e2f085dd258621bab92c2dd02925a9a9f2c605055a510412fd3e504bd5c8e03e9230ae430714a2087b905fd5c7e31e813d0a5a54cea9993d6a7230b0c9c8571d8112053a388c6290e215c6e3089716ae3357e41b6571785b60df4a6a81c52bf1539636486ef0a9216bca7257158d7e1c3ab89c61b0e215c4695f8828ad5f052437994352d4e1f54b5784deae1f206415487fb0ce212049e1570d8b7a19b2b63c4212d8d5c2e2fa827eae13120423d57078c3e09f2b82c3ed07bd58f6255963d09d95c0e30f827ea89305242e99448ae031814428559d84465672b7fc0dd017d5bf611182d4adf71a4c2a887d106295be618e82a6adef51ec15343a58d7e18a41d2870cadeb02acb26808109e55bce0dd82faade34a7cb689294addf00f401d831aaddb06ec18a53718a9618ec0f89370adcb1bcc94f96e4add71b8444352b9a572491ab74c6c90c621f6a125c647049558b6323962cad67152c21096b2adcf1a4c3865461827a5182b72d6d110a95b8e2de866ead270224b4956e182f63d1aa6ec6cf29b95b7e3248590adbb00fc01e8576adb7123c30e85092db3109c23256d78a9618e42108850a5634ac42b856d5ab5a02aab69c5f70d555b462ef8689269d5b3e0a4813d1601517609186db28ba0682b66c1631ecd512e16c86db28955b2e20d8850ad93064c82652878c26190494356c78c822142b62c04f00a21662b61c613083a111ab60c1af0405549ea9381f4ad7f20043f083e6ad7b120c59c56538dae152c210851b07fa594c3a547358f2a1cd2222c48308895aee9a393fead7310b421582e5005a074c18a56b7885e1802b5ac54b0c722142b59c63910853e3e0ae88649f1b3e3c21d8f8cad631f5426e96af8bba4eeab56c5cb0b255aae32486dd0b255aa69dc93eead4f1bcc40b881d27764dec2ef836ead4b126463e532387fa4c8c42256a3a3c2402c0cc90eead4305242108e2ead3f00f401c8278ad3b04f40a48afead3714bca7c5699a53e0daab4bc0250052053ab4ac02902b15a4ea488158a4c3498421e8f90a5ef187497b5691a35e408c0c6910aad1f024c30b8260ad1b42c47cd816f23855a2e8d89143032a437ab44c61710a14006800819921c95a1e7ff90e303324712af1c1012bc55a160bd817d238507be23681eead07401c875819923b946f68de912103223f4a8dec18f031a40e2818d031237a43840cc8ffca06340c488c81911fa15a068a291bd032a4382b3fd055211206647da567d9ed23c340cc8f34acf705948a25679848e0b841cc8378acef108426f536183223f3a126c24d26c20de2b3acda71b22167c6ce445d8b5e3682226c44d08ba1802b39d16f237605747c85671883a1372b37d5ad014d0a06acd807d050159a607280acaccf17942f9845eaccb5994b3381732cd159b681b91c3031a447a9aec02526b959ae4038486acd3599c0b39142accf41b40b0907caccb46bc84f815b22cd598e07395eaacc316946c6565f811601f4232565d9b0e354c28d8d72acb7024ca7156598c961b8a959d5050b92)) (q (ReplayFast.packedGroup 6 0x6fc99a976915150bee16e823b10dd0b960ee97850e46173443e929f05ca123c30e872d272204ec99a8a8a85cb1b3cbc2872303ba06fc1b285070b9a21fc9df888115d218f4252871505ba0c7c56c82fb14e20b942798af50276175a17dc63d118222fcb9485490a962c24588970d14ea0b449d842618282107427d85252826136a0eec1dd04c20e0cbc28723037e1b3c17d848f0c3a14449c88be30c5a21f494f87b5059a592c33985f30c86580cae6845e8f6b2e34ba98b308c5b4e749eb42fb83ba09841bf83832f0a1c8c0df86cf05ba0bec316888110fa4d9c3da861f189a27540a0836f0bc2149426f84db093613ec68249d58376187c9e886f31a7e311c686863d03be106c6bc85490d62183c2af88510b3608f49ea8bf28f6b2de45c68b6f084214840a093768c5b0b74baf814106de176c29293d685f70774130837f07065e1439181bf0d9e1f5c9bd93d1110a5e3495482cd0c3e31340dd81df2ec25e5467b8d450d62183c2af859b0b3e19b43218d4883bb09841c197850e4606fc36782dd0a0e0bec213848f0c3a1cb422f939102760f841f8978b110221fc43e93d1277e4a7c316836f266a0b342ea8bf90ce61ac40ee42fb84c20e0cbc28723037e1c543678365063e0bec43f93bf0c5a1b9e166977e8c5b1c5416e8365063e2de45c1863d027a175ea77812303460c941a5975685f71be417d851927ae5e2c31b863d1a922de42a982e52c590bee252850709da0b945bc979117050986bc28723037e1b3c13082fb15fe2ba431e87da85f7141c25285cd10fa4a7c9d29621027629c439682e509e50986391978504c25e7436782dd0bad0986bc287230d9e0b74a9997850e4606fc36782dd04c20bec43e929f069f04f49d242fb894a141c37c978305ca13b428c93d72f1618dc31e962d0aa63522172c61f059a17fc2f9842d2ce209fa130c4a50a0e5e1439181bf0d9e0b7418f82532c424dec44282610bd613cc276964d0a324f5cbc0812d0c7a024c1a78f3a84c358849bd88850faa4efcbc287230d9e0b74316832513aa588411d86cf0a0e1294a06879706ca57bc17d97850e4606fc27685f304c20aa417297a106c2274c4eb93b10ce10986b10937b110a094cbb7979104c118b6b10937b110a08ec3678507094a50343cb83652bde0becbc28723037e1c5418f834b05ca14649eb978b2eae18b4161931485cb129428386c509da10b4bd08cf713a6275c94e82e52dd90beebc28723037e1b3c16e86e715460d3435982fb168229c430f87b5091e5e5c9c8886315151ed630f8c4d13a206ec3da42fbaf0a1c8c3738aa30d660d340df86cf05ba5bcc28384a50b9a503443e87b3253e0becb1081bb14e25cee30f8c4c8dcf06fc39197850d9e5e241a686e70d665e5c9d2886302825cec5f957978faa4dec44297988dcf5bcc28386e6ade75e1439186cf05ba54ce247861d27221cb49678be302761464a9946e78d9e06fc39197852f121acc1a682dd094a2d04373940d0c3e31343d996f2a81b21e495f93a526a604ec2ed84ef0a324f5a5a0c6cf0e465e1416e962116824dec442940d27ad5e2616e9788989b0b3413c960318995e3e35e86f4af0b06fcad3576d848609ea626c27b28ee592a444c50b111106febcf81bf189917669bd88850fb24da424d851d27ae176426f4719824643620dfc7230e321b3c16e81bf0bae0decb10839f2f2e29c22ebc6f30bad549e247976ca5532e34bca8b7893a32ba4bca8afe8baf4dec44287d50e464e742eb93d70d6218dc31e92a917c506fe391871906f61b3c16e81bf2c420dec1cf86e7af0629c20dfd37b110a1f549df87230e320dec36782dd073e1734bc181bf0dce2742954c2c32f1d06fe3ea93bf0e461b3c16e81bf13a3274419249d58a324f5c31e834e93a31c64bd0834f824634d20dfc7190e464dec44285cd06a20d3c37481be8b9b505c57441bfa6f622143ec87790faa20349df87d727a21c6436782dd2f0a14649eb978b0b9a18fc31b863d058635244ea89d11a6a5c3409e8123255221b46a284cd034e157c0df855d081a549abc2c39f0a0e0d94af784a5259e13bc276808b0bd617cc2fb84a50df21b1438c837b0e2a0c7cbd089d313ae5dbc17282a90d5619c433697850dc55e869bd8885282d3136626979f8e321c8c393837b0d9e0b7458b93318e461c9cb8f8d4c989b1c8c38c837b189a4cc4bcf887d253e5e72bcfd3310e461c641bd86cf2f1a1accbcc87d52f3b5a749d2579985ba1bcc2ebd39d27ae175c31e93bb1a7e126c69a578d98765e54623533186f612942839331274a04ecae184f30be614e4b2553318c3e0b34391871906f61b3c16e87d526f61edc9df888526620d3435982fb064606ec0f5978d0a324f5cbc5862d04864e44153827d091e5722bc6c507094a187c16692cf2b8613b404585ff0be609f4b38d64b092a029a998d7891545313638c978c96831c8c31b863d17c630ec6a482c32f325c346a247878b4a211238cc72707421c6435686b10d66144c93f870b0c36313238cc3a30f0e4cc434383a10e4e0dec5418b412a1a144c997927f0c061c645c4849b16fd1c6639386f304765884b8b87d91aee2c146899369028213ec20e87192c9d2d063798a9f1682310ca86932f028208ecb108c2f0c061f6427d841d2c9e4da438cc71909b54cc6367837b05ba) (q (ReplayFast.packedGroup 6 0x2112bdcc68b09b15ede24d814909bd5ec6bd884deaf03148c0a484212f021f5c40c97b2af6b052421092cd0ee64d9c94f97b389be1a2c92057b1903a1dec0d057af870a29cabd6c6432a0d5e4e2a49792a863187ca1857ab847204f41c1836aaf53142421397a308ce1244af557a7827a0db2bd2c61d091e5e8e213850908bd0996132950aaf430e4c1de579f8bfe117aa7fc3db29fd5e7629d900689432c4c2508a72993f327c4c7579987562a2264fc1bf193d5e5e65281bf19cd5e4e3088ef6af2308f4342539b827206a49cd8352af0f190c30f969f2f0d5e361c18b548b6b106c2da578b85525072bc4c12d02463f4a90cd235206e0a2490c578589ea14dc279578384724a52bc0c23d2d8d566e30f82cd073e566ab53d6a709bd4b4627e838725a15dfe2e38672aedf187cb0186708d0b1bbc31e841b10a21f5c4408685269d5db63c487ccaca35944267575f8756339437793d710fe4eec16e83af19455ab609f8b14aa7b0ecc601545d8b3a2112426c6f305ba048c36d884ca867048c6b453238dae4c8a943c4ff250d4abe076849699c7147c9494ce1a53e4e1ca19836a8b2316642c8950703f6172a66fc22d0b9533769ba81d92d5933363328600998b4a2c29b824c997b1914a6f424b8c3a092a658c509255d31be3938d9090b7147442d4c23ae4a137a5e3c5a50b3a36522ddd53d0b752d7609180b91fb52b16041814e93230b34b81498faebe3384bb78ac5131e2f1c28c975f19c214bc6628ccd02a632f466f849b027e13f492386af0e52205c40e973f19ba20343bd8cb1076214442478c6f28ba46124c7cbc72ebe33844c7899106f60e341c78c2316ba5db46718cdf0e523374322861f059a4c54acd576faeda338abb0c6c107e21184a829638978f5dbc671975f19c25dfcbc083b1198a31bc091812b22725d846668cbd2ede338cbbf9781094a570c66284ed0be6537c36f8c6f025a048c1d98bc725c202e47ee5781997a14a4662577f8a0e3334bbf852319795dfe2838ccd0a2232c420e8ac5027e13dcbb78ce309b6206440b881d0ff620343bd8cbd07620ecc6628c6f178e126ca2e93c2aedf5d7c670976d8e46337abb0c4fd15895d7e2898a83265e5434314975f26de333466e8cc50a3e126c5ae8cb1158a024c666815309f604fc3f98f550cba59a48b3575f8a324cbc3148b5d2a1a32c45418cdd2ebe338cb4d8cc5199a32f424d8483158a1fce27d87f2aebf1c54997851324fe54342f586bd0d7e14c4badc4a52bde13cc3df87b48fe7185c04987f2a513129494457578046009c0ab4295844606d414a8200aea71fec23f5749807e012c06f961c8e2309c4b06439d873a1c42b8acf5d02fa41fa1cdc39b2e2947568ea93fe849f02acb26824f06f15d1e1c4882eae8318ec3a452478936146c92357378c8e090c15d9736a7974f2cac15737ae6e0a9ab9fc51b28294ac630c970d0b7a4ac2a09c61d28255cf6079958caa77107442842c9859254eab7dc6a72df55ace37896b284971bec125568582de5a1297bc6f925ed275630c89d4aa8f0e7caa356f38da65e42b1dc2e72c75510630894408c37186ca1b430383660c0aacfc0352b3d4cc61b09330addb0ae4bb656e380de172a417c6112882071441756df8c3a19b2b6ec59f1b254d569aa834ea80b50148ee908902fa3da2b65c2dd2e7a2f8ab4dc52f0a1659c438597410d1e17cca6f56718a5e17942f59621a9be1a6c276559b87a619c41b093b0aa6718e43a455218be613b2a6dc8490fb1534e11e94d2a8e31b74b6f543f8cb23aaaa09c48f0ce15036213969b0a121914247861d2cbe1194338964b2a15177e40b881d27764dec2ef836ca693187433594710ce11a363468324a66308b418952f98c2a5d2295cc52f18f94aa62478d798c8a592a6a4c22907a51afe35f94da86df0b740c3836e8c431884b6e4d45859a0e7c641c6c303be532cb01885f0492571cb254c4d8b7a15ca5fcc73f25392fce0f893492c5d2f8e16e83669683177426f43d987b20fca316d29f26ce18b2519c61f0c8e5482325c6f90aa6192c97c49d58c865b8a4e8c17120c91ed61f984c28c5b50fc26f45cd8c265b2a2dac5490c1e0b92251c3e10ac11286321964a888f320c96743e5962229c4166970c85f717cc23342e58de618fc11e885084c31ac416e834d038a53541be97470fa90906379823b0c16214211fd7950a424ae20eec2330ce506febc287230e4e06fc36782dd06ca077458b8a33146e0b946c0814104c2348417d93a52e7e0dbc99a938f174608dc2ea85db0bc2090411f8c05057218aca65827b1b2206ec358852528264f5c26f8881094612849e882870abe15843f185b507c90bee39187270d9e4dec44297951a990b9639397850e46077458b81bf0d9e0b749988d4d070618f45d19793110221fc43e888327a21fd49df880d253e1de4172872d1ada04ec99a8c0529de048c15c81a32eb60c92172c7272f0a1c8c58b82dd0d9e4cc41c18ba31a9a18f41b2938f0a0e06fc690841b05ca14646b6813d29de048c1b7817902ea175422381a108de1332172c6c5094a28d451c84ed2b8617ac2ff842d0276566c1b781bb03a6077c2ea963d1b2203ec358856107c2130a0eec7232f0a07741728aff0d9e274443e929f05f65a742e645d78d62183c2af45cdaf0a07743918a71059a) (ReplayFast.packedGroup 6 0x566611481e2aaef126cb29555d9cfe55dc734553d9d1e156c77453cb9ce2372c72a80cf026a4f2aa7ac0072961508e28f9414a7cb53449f283a919d215446c985531b3e179c349870d1b560e6c2cf94231dc553462a985510b854f962a985510b860efc9f25407820256629f2d3e5280e0ebc2d454078aa2364c2a98d9f075e0ea41e08c0719d20e6c2cf8ebd24fa501c9708e62a80f04f458c53e586f64f942a88d930aa6367c34c86a700de0ebc1d483c1180e33a431d823d07361b2c2cf8e7f1d7a501c1a4927d017a50ce0108128a80f07ac1a0857f1c8620d40c39698a7cb0f0c1cd83a919d215446c985531b3e179c349859f0b863b8c38694231b5549f6aae8ea6a4070bd417b91f88a1b08e49f244938a1a1cb4213861d08be119c24995ea97d7318c628859f18b1265658e8b0b0b3e2c4a4c6cb1d0e522c7a4c4cc650e52318a4c2c7230e4a0e6a4c1c02b03fa10124bfc8bf0712251a482c38b071e224a0acc153029e1294011963c803f260c4828159003a007c0348985132a144c541950d26de4cbc93f89890c5226341f985cb12fe078c90149958a4e146c4d0969b1311254e940904d08de49f2482c99d02b226643918729134226544c1804f009a215ca0c86df131e26144a983b3120a07c42948123220105660ac89890a5e26844cc8723133a2a0ca03415993060564299851912ff2664028804f00d2261424d897f133a49fc541932f131a172c2f295e50b2a263a4bfc49b09f225fc39189a12832263c1fe86392bca2faca68898ca833192436e96c482b305644c1423f893608fa0acc5390a6650cc29d8051009e006c00c804b29ea4104bce81871fe6056429789a1130a048c1fe8953131e587ca0c8998a9eb06348e9846f23ad50ce028804b009a44b4899846f1fb5506632194078e4e26529bbc6152f054dce01e95be904305f404b88210a053d1611282009b533efc41b8fbc91130e5c4444da7939627240164ce599ca366e6cd852b0a5a34c26cdcd6f0a52353a6bfc0931a4535ae28395c29a970ae413e4ce5875a32fc2948cc699474d5c37c86c5280d316e2f992889807515495092409743029c056861f2b592c5619081f6945b17fc2f697428bb70e0c04993730bb51c5e10d95508d0721b4b2282928cff0b74a1945db87063d121cdcb15073635fc33f8ce50292176c62d8cb10a4a28c46d3838709fa506233fcd6b2fc9176e6b58ca3180619fc6d385db0752339233fcb15265e18a45d08a2d081633922edc2db19620e6c6bf852507024e544b787d926f61c0c9b4867f0bb617843ed868309bd19fe4428cb1073635fc33f97951a9519fe658839b1afe1c5c33f84211a9535ae1cd8d7f196214946a59417084221f49b38d6b09365ab426f4d8f883a4dda658cd4b196235aa68fc7a3052532c61cd8d7f0a4610846588ce51b520ec465181490936137c40e937b266a54f2658c3ad1b51300e1cd97e096bb18ecbe445d98da61762518c3a12b4d28b6a868d1f04760e0c1cd8d7f02820b6c1b687d70f36144c94e927f038a363a33ec23b07061bc4bcd86170d0e593a205c3972b4d0e7630a838f0e110e6e2838b150cfa369c2058da929ea352c31e8d6b0da61464b79887d253e2d74672839d29ea19f46d3840b1b5214646b586d31a9618f458a96f310fa4a7c5ae8ce50736316c5188a2d17420e241cb97ef25152d7696093851b3519f62058da929ea14646b586d31a9618f45ae8ce5252a21f494f8b15027a0e1c1b497e32da21a2c33e975f18052d76252840b1b5253d46a58b152fe25f9c43e9387196213ac0a697f31a3e18acb968b5d029a04ec6a5863d1ad60ea465197ed02f253ba5aecd6b07520eac651812d16ba300abf9cd6b1a9613fc1d483ab194604b460180c316b932c6b3c8cb118b65f0468f57f1962a28c45168ba1071e5fc435a86b71b1e316c2238d1f09fe5fcc1c9928aafe72e8458a8d1f012659341c98f9aafe3102c6d48ba10c2a352c6b58b15071e5bcc43e93870e1213fc68f872d2fdf0534bf6cd4b1ad60dc41d483ab194604b460180c32fd7048cbf4c0b91fa55f9ea0b97e58752328aa7ad5c3081636a49b78da72fca2c549678d1f09fe04ec6b586d31a9618f4a7a8ce5070e4a54b8f887d0cfa3382a7ac14b075235ac651812729e95f962968d4a9b37366c5d057e3847a49041b582db070e0e0c5d08da71b370a7c62d440bafc6352c2f9852f29be4d6c34d86df1ad6366c20584ef19460ff40968529024644babf1c52f25115f86b568d7eacef126cb3b57df894a13d2beec2db0d6e5d2abedc6d30a564f5abecc12327514d0636b9340ada71be4b6984f4afaf1b449eb57d58db25b2a85fc37f028242fab80c52309b54ee62a49700a52308f49f793b925215f4e201859898af1a1c33c86810d12315abe8c23d06d55f3e2a985510b8d5f3624d96aeaf9704ec396428d8c6a4ffc0f88659051921d61c2861504761f6443a84fd02821c2433e836c87b70f6c2cc57c997c607c49dc828caf8f1b149ba8201044a0c52be2c22d03c55f0e814818d22214d0631c9340af8313fc309931aaf7f01f401654f1874621a294ac52d27ad1d2631c83fd0a961d2494a93470fee53c44224cdf8d8a00f401d83188b27337c2c957bd87623292af2c6392bc94b8e123839925c55e063799780a6f319149bc57bb8b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x155c0f88d8d2fe20dc41c983950786316458981e7173e07147418e651c920a240ae8de9299e36fabf8c553129a0a14bf2882b0bf21a9c2f386930e1a0f4c1bc8da529fa2c4cbf88ead051237cabf8c82b0d4e154c349838d071e31645cf831503b255faac3d56b050a20ac4a685f90d4e154cbf897e503e20f041e483791626561cbfa97f2ab0f3b0473581712b0e546c70957f58aa62c4c35385f906f220ac4a6869306420d3462c93831936546c7198e2702ea36d2bf8c5530aae2534104882b0bf21a9c74b97f107820f2474d83791cce582c6f5818d163a38ac0b88c9b1c1d5fc637493cd1d4d5d0e35385f906f220ac3498aa52706231ca8d557985de1efcabc56019c660c8474d556b929a0a141de541f870e2c4a749d3cd1dc520ae1e2882a90c349f4539482b877e594cbfa8ee30d26179c386834b129a17bc2fc85510aa619b475e974306c23a4c13d81bb2ad6364c6d5839b0d6a58fc4158861194e507c375556b8bce17e413d956b04fe0d8435285510d2654ac29f960109853a4e2a8855703c63a4c12b97f117495d0eb2997f51d7a0efc771894d2a223a9c34985e70e1a17e42a885532a4a3a4c13d82572e862e7c5ab83ab03e22ccabfbc6d90c76591abfac3c50bce594c2f7866d2b7d5fce6d18cab03e2302abf8cba90e522eaabf7c16f1bb15fb64c68b18afcf167477156ddafce39caadfd5bf0aa2154c1cd96dd1b3d11462a8855508a15f9e733857b1cfd54462a985572a215f964be8a2903e224a228bc51701595f8e2f3932eafc349f45d58a73070e2d9293ed27d19de0e3c566527d870a0e0c58f494d929a2a0c93e57c98a16054abd5c79d04c55d7ea20971129a95b0eadb92dea8c75d7c5524d639ac64f660b7815d1c114f3611897cea74715442ab9598a673372c2208ee6929b2534b29894d27b249f499c93cd06b64e8ca318ee2a79b25349ec927d2d860d6c9d18ee307524f32b61c94d24fa17e42f3835b059a4e8ca92827aa673253493e9339274717bc2f393a2a67325349ec927d0bf21a9c2a88ee32d86549474987bf06f24ce4ba1d3cd2e8631929e6d7ab27994ce62fc85e726715eae1c5838518555b0e1ad894ca8c75494a318c64aca715442a995aeab2f16b447c553f9b7639a412c8e64a657089c1014e4d9c92393412c8db69ac74cac705494d929a0f244a697c924fa17bc35286a70aa2179c2aa8693078619c433683152ca6555c2a194130f6925364a697c924fa1a9c34996c31ac5374675b8e8f04b237426b1cd6304a625341d483a6a9d7154c2ab95969ac72534be493d90d26358ca9f927d0d4e1a4ca758b472d870c641e0972d2b8a594aa75d27d0d26350416683a91856154462886b50c1a2a941bd927d0d4a1a4c1d7972d176a594c11e813d2aae0dac94d87d709ee4f44a7584c2aa7f31946a08baa9ac75f2493e85ef0bf2179c17783a91ac633bc5d582cd04fa2c7c1d7964b181a54fc09e848f2ad23554a3f80b91bc1565e16882c30405358e93e85ef2b2e592c6b183af179e2a3493e938526f6123c43b97c117bd54c62f785e70ce1358e2fc85e72f9249f4166827d011e4f642a884811ac6336c566860d2a6213dc22b931b196e21cc3fa96c30a0e3352a98c551159a0bbc93e86a50aaa1a4ca9896532aae123c3da4d63a4fa0b349ec85510aa650e411e87d727a24d0cbd58d479b1a351c4228d62af571adc177894d06f64f6493e85ef0d4a179c349860d0aba5f741f084f70cda594caab84c2ab2f0bbc1d3894dab2e49f41e982cd129a23e4169494da4fa0f4c16193e507525f244a695c52b29253634997c90d4e0c549ec927d063e15446328c51129a30ac5da86150d6a0e147718e891cde3b04334821702723b5c1a980d70f9a4e6caea97ab2e221572be4d27d0aa2155cbe48229059a078ab80c4212e015f2693e972d045a5f3abcec39f07a55e0e10d80d5056d5a6622a83f28b7715ec2dd53d98b3649f42f785e70cda1544b4c8a1727b25e7493e5699a7b249f42a996992f065e76acb82d2af07166c93e972d8bde179c3365699944e167c52653d98b3649f42f785e727b151e61c593e0a7cb154c2ab829928f149f69f295bf0bce4cbcb4c94d124fa0bbc9f283a919de5cb41e183c12a562c7c29f9530ae5b5a64a68927d1dc60dfc58f527da9a249f41e0972d288649f41d08b4727ca3af415683af17695cb693e969927ca31941cf8bab2f065a6458f8a552e5a565c3538693079e09ac73f83190972547293ed72d2b2e5a6435386932dce29546328317062a5e740ec927d059601c293ed6990bf22954b9695970d321a9c2f385530aae3af413f83af040630341a4927d01f201ec9ab579d8d265cb435383152d324f942a885571756078c1149783875e3af41568c0cadcf179cb73572dad324f942a885e70aa61a4c1ad85c32b7e5cb4632870d28862d1ca928e930d260f2ca958ebd04b2376428b9618ae5b0efcb96575f94e60714585572d8aa615442e193e52b7e0d6ca928e932d32179c349972d0e1a5d0e6cc81c517555cb62fc85e7078a09eab62c72919d95ab601a821727915a669f285510aa6170cadf87290aa615542028ef51b4635cc1fe8d52acc30e7c0f15653a8f20ebcb22555baab63c0ab22c2270b5156fe2a995bf0b5e57962ce8da2ab7f15442a996611b2d09ae2a8855704d6) (ReplayFast.packedGroup 6 0x128c64c944307420e5c5ab8c1b2e3631da4b9c4a30782253434985e70e1a32b42a98ca10aa2326441586a70aae32ac2cf8e9310820b341688b5703c60e2c18a8c1a908325346558729194d128e25183c1173d19562a985570446081228bc117009210449bf44a38bf217bc25194110a2e2e7c4a685e70aa6155c32a82a707560f0c42082051b923814036866d1cfe06240c88e631e0a5fb45ff951c8cab2e7c28b84a30caa25cc5fe83ab07862fec4b985f90bde128ca088517173e20ac4a686a70aa21a4c1d394cf0632326c5da8bf518022b345858a732d9e1ad497c84f70b55300609e8b652a7e061c0ae8db497f72e7c25185170caa25cc5fe85f90bce2fea5fec37b0aa206ec1d583c310822ff41cf8c2b18a22a94b1f9711069d2ff62f785510bce155c0f397c5062219b473f94cf1c465fbcbf649738caa128c28b8b9f06f6154c6d28c650db20eac1cf8cef163e2eac16e823b269e1f5c9a18973299e2ff409e8e4d1b6e0f0c1888d6297fb2e7c28b84a30aa6369436c837b0caa31941d58cef05ba0e7c5d5823b269e1f5c9a18bfd12e715446cc85531b4a25342f785f90bce0a9c0f58dc90cda25cc6d54bfd8a2e19546328b9f09460e7c2fc85ef282220ac35385510aae1a4c5da831903c601bc1604b339c4e064c6f246558caa128c28b894d0bde17e459982a71b920eacb968cef2d8a33a2599cb9f0a2e128c599865505de04ec1bd85f90aa2179c1d5884119de336c56683a70d6e183409f8cd50b5613dc384887327a2157c0dd8bfba8f609f2599c2ef0bf217bc251941110562534599955717ea0a9c6e487bf1082398a5facbb505463a025dac03b0aae155404180fb00592cce2518b33105625342f785f90aa60a9c96d8dc9108254e2599c5f90bde128ca088517173e20ac4a68b330aa6049c5da803d25b64d5c0418e80976b554c1b88ac4966751ec17785510aae004c01080bf00de07945fe955306e20e9a3d8c6070c1a364a32ac4a3173e19541b282ef0a2e25341d38b332fd919569c284a305de0d9428b8b9f074e25341778b3310820d9441585510aa619542e187b102a604f47314b338bde179c33694132a8a3724b9b46558aa2154c2e18ecb1d7a1954546c34d07351ec63d888410aa636943eb93431aaa21146ba47b1a6f621dc3eb934327a220ac4a685510aa61adc98d84f70b5621043d88d469083179c2cd93d52b7d1ec62fc85ef2822179c2af81bb1a96546ca3d95391b920a9a251cb9f129a128c1ca83bc8e5708ecba544a3894638ac41585510f622ed43958e85069a302a3d8cb9f129a5e82251ce2b1666145c606855117f6183435a8b9f06f6179c2ab81bb03ce0e4c5e78a8d05ba08ecba5934f09ee13f427f87d717ea2f7c9e885ab09465ea228bcb9f0742145a395cbfb038a2cca28bc51710562e7c1e18e6b0aa2510c2ab81e7078238ac2a9872b0b8656fc765472b90563a14754821501aa1bf432882b50f62210439545178bce1a4c3858b9f072e2e7c28b82d9069a0dec1e083c30aae510c2a881e7129a17bc2fc83bd1b1a166c6e482a7299e2ea42a8953f1802336c56686b90c220714b90816f1b7d30062a8975f161604f46004dc98aa6155c11382049b1b15442f393d519da365c5d495bf2ebd145e5cf94431c5625342f785f90aa6155c3498bb507823634a6782a7040a01bc28b4d8d98562a9409e9443168e155c2a881e718035f247264b9f8d26179c7158b9f18021c34415894d0d4e1a4c74a8e331b1a326c18b4d8d9b1a2ed474d8ead1d82032c0688df328f63722760c82b1d8236345da8e951c663a6c756821b1da61eac4c482b49da720ac760894d1936385c09b8763022a03c40934e9b8aa2314416194d12fce317a74acd8d10563b044a686a70aa2154c2ab869306423a6c10292db044e0c545f58ee29b1b20ac4a685530aae0bbc6c68e9b04120a8c96d8df32b2a326c71981930f7e394a6c6c82b1d8225341908e33024e0bbc4158ec10aa6155407c957b2a8a3b8c2bd84051da530066008e2b2dce36341d58e839c923194615838715493926724838d06fe33ba724cb1f07022b326c6cc0d176a0e345464c019c5620ac3538693062a300434985e71b1a3924741838707061c345d54e839d062ccc1c78a3118193a0e34985e707562d94386927c9c93392456683ab151939266c697af0d26179c3868b1e9b1b25342a9869310561a9c18a92db062e337c2f785f90bce155c2aa944303b2363413f957f06f23924153807b023200b2740ce4b1c4a0c847274e49981a2f3c1c38a8c9b1b510c15c82cd181a31666038729181530064a6855325b617bc2fc85510aae01a4025892903c60ae41534b9f8aa65b9c6d28e2b180220ac4a686a70d2639247608e81173e0c5cb7d8c9b2c012e7e2a98b9f0aa236342ab81e727c23162740c553129a17bc2fc85e7057209ec13f92db2ded39262a983ab283e263a715c5530aae25341428209105617bc2fc86a70bce1a4cab595871c923a54715870d1d360f4c1bc8e811d0609fc071947f0a8a504c2a08ea11d4619743838daa9d0757b46e0818102f63a8c25c8e0e9d031a9c2fc83791d363a544158e970bce3a0413f95792e853a06af68a7304b63702715c94d0aa2155c1b88393072a0f0c72581e71d02518c733815b1c1e326c0c38e2a9c93561cab585510aa6)) (q (ReplayFast.packedGroup 6 0x4343528693039e586422b84c2839f0d64745826b1caa03d40fc8ec3026e0f2c08887670f9e1d943c487330aa6094c0e794671d3a2a741e78b9f1dd90f3e0fc8ec3026e577a1acc26b1caa03d40fc8ec3026e0f2c08887670f9e1cccaa28eed0dd20d621e6c07701a202521e5c26b1caa07e47618733026e043401985510aa6155c2aa82f705ea3a2c7678c852a8a079c1398eb11dda094c6e580d12b020f343a8426b83f23b0c086826b05de0bdc7458c852a8a0f2a135c1f9021a1a9c34983d11b961684745831904d63b3cac8825d14b509ae0fc810d0d4e1a4c2d0831907a209ac73883cf1d16372c2fc85e71d6209f412c8a5a8b4309ac73883d11b9631440fc8ec30e6604dc01985510aa6155c653954503ce0c7477682531d3a52140238741153a168454d4ca783f21a9c0868693062e09ac637c3c31ce1314606883c91d610f4608686a50d260f42135c26b0192584c6fb4c019dd6063c71a47338aa2154c105821f04363bb475886690b8909ae0fc8ec3026e09ac0d443d1ac0e130a135c1f91d8604dc08685510aa61dfc3e5826b1d163214758821b07a20bbc1ac86e9261a3bb21e8c1f91d8604346428eb1043604dc01985530aaa551477683cdab761f1a135c77d0ec258220fcd65303f20f1c738826b07973bb42f785e70cda54da185c21d2b7507e60fc873304d70f2c135816f02e6372cb038ee883f30f2c0fc87610aa2155c1858dcb007201f4a3287111d163b3c17c83d11ce204d408880f101e64d5c0268e34861707e49da8c51061637dc03a809504a64e8c6008e8a861731441e681f906163a2c1e88e71026a5214600c25d180131460678732879b0bbca928e8b05f230021e5c3cb1ce207e49da8e55079a372c0b18c5107a23ac2628c0d118a256021e5ce55079a372c0fc93b5026a560c66d8c5107963b3a1e6ce55194e0f4475883cd18de336e07a81f90ec2059408882ef05f2549474543cd84d6039c01c81f925ba04bc71a9303275e3a741158e8b079a3b3c12b958e87970f2c7584ca79ce23954a3d81891bed1dae0c58eea84d707e496e803304d63a7402383fb078a3ac410783c71ce204d46538285051237dcab48cdb078e09ac74e83c51d62083c023876b0066372c62893ca99b70f14758826b1d3a00cc02381f925ba0fec10783c71ce204d465382891bee0a149704ca79dce19743b592ca9927110404e4c7782ce05f472a947f1b9531be1e68ece98a315442ab825304b251cc7454c0187963b3a185c04b045e07e49da85510aae00f4a9281e328ca0c2c17782531b963b3c0bd94852b0204bc72a94071c690fee77385510aae036406680d31d6237dc6e58c0128ca31447678e8b04a6563a0fcc1f904d70cc4a8841f99d3a07e471a812f04d600cc0238c6f0e820f141fd8eb098df154c2aa96531dda10443e3c4051dc91dae2a885530ed507e60fc83c51d6107e60fc83fb81aa1f1a0fcce9d041e07e402387a900660fec637874087f715442a98c9307f63bb2637c1350f8f0f1c73841f983f23a7402380330aa2154c14283c51d62083c1448df7024e008405e80c501ba038473881350e821daead7957287f7558415a41f9866607e2135c5510aae0164106820f1d163ac413594650f8e372a0fcc31f1d3a011c3c8876b00661a64353869f0aa61a4c71a812f01e604941e28eb1041e31bc0628c77240e1d046fb8ee505120fec0fc4c6f98de0f1c6fb818d1ce131de34c86a70d3e154c34980c501c2481c66d874098df0f1c73881870582395260dc04704261d023e3cecf02f61df40d4873387a239c2074ce19063e195474e86a70aa61a4c1a580e9190a07c4745831905ee2a72074c211008e15442ab8ca70076351c6378c1b1b1a365473880e918ee1ccc1aa87c70f9a1e3c0f98001035a1d1c745822928ca372c0638df700964e826cacc6f1b1a306c6a38211008e15442ab83570f8e1f343c781f3000206b43a38e8b019e51946e54d8d8272352e1e48e7098df329c18f8321193638d2399cee706961a9c2a885570d261ccc1778c6f01a603346e58df728ca300418a4c8d881e3232653cca71a8f324c9e68eec99b73b9c2078ee4994f0d2c64283c91ce2329c70c8e8b05ee04dcab78211008e1d1c3e68c1b06b1329e06480cf1bee372c650c29d00f6031405e4c998b3e3bb2649c411191b22647724c858d4e1a4c135831728e932063e383528e670844a3a8e8b035a07cc3c787c70e6639c463b8c811c3204dc1a94c81a8ea3a2c3998e7118ee08440d681f30f1e1f1caab8e350266306c1aa47339dce035c09c8e8b035a55d4108804703e61e3c39993cd2ae531de17794751d160bcc1e78ece98374f3460d4c6f9dce084402383550f8e1f343c781f3000206b43a38e8b081e00f411492f11dc9314603d950a98371ba47764c0180f602925fec0c901aa37b25fac5ef0bce53ac5fa96450cd92fee4c28c6f1b292fd62f393d5173f089cbe74b338b3e16741cd49738cb20e6a4a6c18d1bc12106599882b830e06246ef44a392e625342a884a3193220ac2f785f90d4e179c3498b9f0e1a32b4420866d2f9e08b413d831516ae51e460d4b9f929a128c6558bf510822e7c6564bf5929a128c65585ef0bce25cc338837b129a15442518c990d6217dc3528b9f195a123ca548539190232142768c932e7e32325cfc94d0aa2) (q (ReplayFast.packedGroup 6 0x10c4451855315c61544570848710024f3c25e8e09026e393c57396530b3e398a269cacf015a13e4a218ae8898f038caf6947f28862ba427b88a50bde17dc9a48ae70e522b92244c0cd008615442a985551c8a131c0fc8e2715c22b8c452951b0b42382c078812f07e610c4a47958d0eca082c2d187ef1cfe122432885c4898f03346dd80750882025cb3587568983089c1534145828a13dc35285f7027613cc1fd97e315d10fee27c8ade828b13dc35285f7027613cc20785f90d4e05141bd8379157a052456f4145819a121c0cb87ff103e20043b184bd0a0605141fd8e6f0a763b7a1fdc3c31c160efc08981371cd509ae33885c2800702bc00285f70d4a000c1358e4507f6029473a84b51cee13cc0b681671cde382c22d8e7308de04f409f884119760e4caab445b8aa620da1fdce451b76358c0b584c11ced09ae001853b04d50f462f785510bce154c9e693150b850ac61588cf709fa33ca158c4fb09fe34fa135c005097a001413582b1032e382472d817f0786394a1e5c985273909ae72f84bd1c42059c25a8efe839f17bc2a885e70aa6170c9e68670814b15442aa9698800700142a981cf014a000c1e8807d2b8e20dc1e5869907a207e42a980050bde01f4ae3883704d6038c05395ed28860fec22884c708b61c8425144c79c4205fc1e18ede88b71a942fb84ed0bde4e7428e89c326922612228ceff1de2131c71d43fb8bee1a942768d2b1a6a13f477f81991c750f4600285f70aa2179c2aa82b107e6151423243cb801a0d5677d846f1de50ac625a8004800702940e780051cf6382c0928e75019a11c425a800284d715442aa845b07e5000e2a988371ce6382c0928e7b1cee05f40bf8dbb1cde1c440fc8e27098e154c41b93071ce6000c70541f9809a04042d041258aa2155422883f31cee115409240a58a720292092c17d1b75029629d81cf008600142fb85510bce15547058e75019a12d444c945107e639dc9838e731c4e10c4232965f02fe11bc09780f31cde029473481151002121a08ac0330aa2155c3b193cf022a082c10a82ef03ca3992001c5531a5e154469680f3025e15541f984311a66000c2cf87650eda39fc08a81252ca60d3473540039cea15442a987ef0006122410585c72ab9073e25e8004801b11c423a8eee800b1a642f785f70d4a179c0028e19039e3ba40068df703f2395407d826b1dd613b41588e710a8a4cbc773845f0e4211c4a8c84a326724e7467984fd159d0ac60068df704d60644775426b83f239540068df70a765144738818d1c6907e60068df703f214ec0c48e7083f33bac00681971bed00361358e3503f23bac29d800d1ce107e615881cf0bce17dc0fc845f0096001470c8bb51caa3ba40b583ca8563073c774804b000a38645da8e5509a6179c2fb81f908be1a9427995c926722b4a135c0052b8a38620fcc04b000a38645da8e550a8a14e43b58e70839f001425c8e18838f263c66483fd198100360028e19030e063472a800d1bed03a62f39516801b012c5da4005801a00140e38e7102e23b3c0b98ee92ac603a46e58371109e2ffc0808c00838f15040748dcb01c6003400285f70d4a179c774817f02ce31dc7678e5508be0dc429e84ed02a503a6006800502de05ec73883c31d9d00360fc8ec3021a086c10b8eb1190a3a2a002c1cf1dce07e47618137000a38d407980e91b96071c0888765001a1e2406c83fb1d623a749f28654838f07e476185510aae0bbc17b82f51d163b3c13981e681d3001471a80f3008a073c77381f91d8604dc08680330aa2155c069800d02220bbc17b8e8b190a55140f38eb11dda55cc129865b086500360228ee703f23b0c09b80330aa615543b28747081e1f1a002c1cf1dce07e47618137021a00cc35385530d260134646826b0f9a1d941e880051bee010c3a092dd05623a2c18c82f72b46044472a80f1001a071c0e585a11b9609647588a9d01d20d549e68c988b43155c2aa80392f7d0ac60e78ee707a200cc64681f91d8604dc0028df700861d049da826b0eca013408685ef0bf215442f385570aaa00f46428eb105620bbc08880f1000e03d40168e5500fa372c04a82532f8a1f44776866f1d3a0a9c32d8289150d0ac60fc810d190a3ac40218ec3026e00cc2a88557063a55140f38e9d1dda094c1584005839e3b9c1e8826b0eca323402681f91d8604dc01985510aae168475880051d1600f4a038e5501ea044417782f5063a55140f38ecf1d3a3bb412982731836372c9da83cc800b09ac3b285a11d62073c77383d1191a01340fc8ec3026e00cc17b95a302223954002800d280e1d0401c92dd1b9609640e345a183f23b0c0868c851d16568c72a8457853a582a1e8c0d901ae352c758426b839e3b9c3c4826b01b203341fd8eb11bee3a741e7c223053616a2135c033039e3b9c64681f91d8604dc1358746879757246e5426b808e3a7400281f91d861544135831d1d160bdc44b426b821a1a9c2a9869305de0c64a5e831f25b5073e0fc81cf021a1a9c349831718de09ac72a80f503f23b0c0e782ef021a1a9c3498319026e04443b0877d190a3ac41acc0d50351073e1358e5501ea07e476187330796073c73894bd063e061c0c48e351bee038405f8021024d073e1e483591d1609ac72a80f503f23b0c09b83cb02221d943a98eb1039e372c12c83cc839f) (ReplayFast.packedGroup 6 0x376c026804100a257647038e1b0ea204c4a4e4007800a179c25a84bd0ade17dc02b84650b46000c3538693000e033c0648dd91b625d2464283191b8a36fc17b848f0011001e3a68007000604d407f4007800a015c2a9810b000e116c0858007000600142f384b50ade17dc02b84650e9a10c404d95d9000a154c10c88372c26395a10cc8991bf1042e00285e7096a15bc2fb805708ca168c3a684310006376404d95d91cc6584c70240078092000c09a80330bce001425a856f0bee015c23280ed0e9a10c401f8411021613043a0958d0ec2001c08b809705de36d4a3a804d1b7e5874b048dc48217179c00284b50ade17dc02b846501da00fc10f82190426042c6e293031b81042e00285e7096a15bc2fb805708ca168c3a6843100065764a59825327464f7c1e78de88137033ca5794530e65015e04d871101ca155c2a89465000a029425e8003007e1a94353874701ae02ec70e8e8d1cb2012c03d83cf2e9252bc9ab8ea11d8a1d9c08582f700e208c477e8057063e04aa3a3c09b0e22001425e80030eb23824a3d87468eb303943ae809b0e2203942ab855128ca00140528003007e1d64b0e876b0312155c2a89465000a12f4072803f2c3a026c3889553014a396435386930632154c44c80710462088c7258e571cc611bc61a476b800604d46f78de11bf637a410b88991bf2012420786688eb3000c0268759105625323acc0031bbe0624712409b81ca155c2a89465000a02943a684bd000600fc35386930636026c3ac97492c3a02ec02680510ed61e2471b8ddf1c5238cc23782f912691e2600181350edb572ca47476b80061d8e6fd818d1c711d66002800301ca02943ac80bb0ebb01ec3adc29d01791d66002809b0e9a000c09a85570aa2519425e95950ea7572c08b409b800a12f42ab855128ca026c07280a50e9a000c01f8e1d01ae1d4c02688992c3a01c470d8e1304160124207875782724f223a9c003000a12f40528e1d01ae155c2a894651c1a1d34703875327ca56547098655042e383c190939a8ea7000c00284bd2e9206346ed474d800a12d425e80032a5a0894388874d1c3e05e470b474d800a12d4001817302e23b6a112c005096a12f411280028e8f06246ed473382ba3aba263c115098e553a334c15b01ea563222dc8371b990f4622d8004840b0cc4102423581ae06a2112c2251cb6056c70f422582c205cc70442099df205cc70e412581aa033c6e141158092011c74f40bb81ae564a04dc033006a3832006c209046900262a98c4b001a2ccc2d78c528007000c00280bb1bca012c08a80a501c20894004809b1cfe00fc2f785f90bce12f4a948e6b190a1ba4734866d12e5026e73f85ef0aa2179c2ab81e3274608ac734866d1cd619641e84009822a089473f80e1014a1a9c3498e65097a382c09280092a7e5d24735952306321ba45504009897a382c2a8855507e610c46dd803f0cd21d943a98789013a026c06880091cd2531cba48e6a8cd3382c02585f90bce154cb048e6b113254a498196dd14d516861199312844b02942d182251b7639a406885510aaa0fcc21884bd2ca6382c7358125026e02743a88763022e0bbcaa29522844b15442ab82532f8a54fa08ac1cf022a39d4025803f0bde17dc2f385570aaa39fc3358657097a12d4705856f08ca036c03d802d01e2089473497491cd60f46374839a844b10c473a8e7f082e154c06c848d10021d8c089813700e239ac44c82252dba2c3208ace75009600fc2fb85e70aae15540e78e7f082e195c25e84b51c1615bc73b846502ce05fc218807b1c8a39bc01694070e2203c47138e69025e0364022811517ed0d5632b952a817700142a280bb2a8212d42b785ef0bee179c33584650a764a24a3d81458d3217bc39084a30796380205dc545039d00362a995591895000e00280030176051400285450aa620dc00683550aa216842f385ef07a219aa2d4c20f04b60a2498f45a18b8654dc269cefd08de3bd20a2c553106e39cc23784751cea14e473d40bb8006001405d814508b639ca0a2c545000a154c41b8551000a05142a985c7015e17bc2fc8231044e3acc74f82a7051229f20a2c45b1dea17bc2a885e70aa6134a05dc003000a17bc2a885e70aa605142d080bb0a8a3bf4269cae309a62b82260c12f2e7902ee05d80c70196130405285a31b8502ee2a8855507e610c405d87512bb21514260c0af1b9e22943898231044e130475a82891d4102ee05785a9279a02ec03a8545098102ee05793cd0b5215442aa83f3086202ec3ae875b0f5e4ed404b84c1014a370c3348651056a2fd41078dc08cd31d8c2a885530b8a4ca41168dc51b7e582425e8db2898317bc2fc8dcf114a29f426087128b530a14b2285451d420a249e68eb48b4715442a985a28b4315442a985551cea02941f98dbb086200c403a80c7012e1d443a6875901760a142d096451cce0a2473485a38cd249422d0c763008639fc20884bd1c16523c713946b1cd604dc10f93ce898f0cdca884145828a131c00284b51ced131e0a28003000a12d429d8add0bee1a942768adf0a3e3bfa244c3850e1105162078003000a051426384888a07307461d83851671131e27b85f7090200142a885e70aaa131c23283f289a716743358ae4898f001427b85f70902103c06680430d4a038c26384f315be134c45287130416)))) (q (q (ReplayFast.packedGroup 6 0x5b348a742198c3208621eacf252102057483843d189361b3c37986af27261c1cb2043cf8c1a1854472430b92be24e41a689f8856725dc4a3834d14890a6e0498f6e84bf1ca452a420384062952112d44106fa097a10cc7291479081604988c284071ca452641f98d7618820dac2df06b6337a092c52b0a5a2702085c5250a5a270a042c047008652848808fdd010a04941018f43040a06d430e86230fa207e487b913d0432443412c88ef11ce042c2ad913508a644a210cc0df2df906d604294a1043218640da8225226a011c8808205010a086430c87d121ee080c7a1843d11ae26ac12c855b221a199489e4225808e44041028085043218643e890f704063d0ca5086670cc60f64886913d225209642ad88e68433010c7ee8219044a44f4085829a844b089410282031e86049404280431fba011c88082270aca159c89490f7087a235c12c910d01be0b5214dc20504063d0c47789b3012622da112c205008e4404a5087d103f243dc89e810b1416156c0da4205810a189430f862b00863f74a5083d92252081410cd1350413038424b4205a942011c88080850c3e18940fc913d0c56080c7a1810b087a26ca101c125008655a47ee41f9844e162c2e241b587b244a2042c0431fba011c88082a300863f7404280e1226a036c7a180df221a01bc0239101294207e4100820726ea06d42c7858b21ee09f489e866f04b2042c47741f980863f74042806f008e4404a508e4103f2260c1019311010e030a0fcc0430e0a3f72042d4a100863f74720804722020494042410b8216196c8864085817a0094042808726221012092c0431fba011c15191008217010c7ee8047220252847208e3f02161944023910100863f7414d822301be0b543158657092e44d2085c29b2b3a163c60a40ff85120aba05dc65b082e4b2a052c06f2a9a4b7a04dd35b0811025e25984bf0d55016e0df8ab680b31b64a4a400980121af4565400980121b0456140578e522b1a004c6ed00122b343628a910d5a1524564804115820ec45538abf05b20d34367812309361a32020c6950d1e141c297952129bd002656486bd0e462b2a003c39f023500160678007000a03246d89571053a4a8a003c007000a328405d40078192001c44c8df9000600142d18e050aae1544a328de90ab600e406285530082377c0048deb0af6281cb0e93e51bde0c8464a40418006032400388991bf20f5400285a31c0a155c2a894651bd2156c01c805b018a0134b0e80711bde088c6f5857b00821fac1f44041835a016c02c87950f1620940fb83ff069a16e2004c04f0caa58749f2400780f60014062875a800b0494a3d8bfc8007000c00481350066001c00284b5097a15bc2188041014a0494a96809707a2026c3be877f00ae370c1858dcc8137000c00284bd096a0104052952d000e049400481350351025e0018005097a12d402080a52a5a001c0928009026a026c04b91630006001425e84b52a5a001c0928009026a15bc218876100ae045c6e282ef05ee55146df40978006001425e84b500820294a968007024a002409a856f0862025a04dc003000a12f425a8041014a54b40038125001204d42b784312ca6025e6ec916300af4ed43b094f5012d01060038005096a15bc2fb85e708ca010402b809b02163bf475e80ff04363b2a085c09b000e07e4085821f043a3aa20fcc41708220f44777410b8216010400495ab0005042e02b80410bce001425a84bd0ade17dc2328003001204d4019800708620894104817303f2105c75b955b1c760874246804525e9026e2f3800700ae010400284b50ade17dc2328003001204d401984310aa6026c10280ff082e042c0b988372ab6131c9d340ff8012001425a80031e0603fc0b98049081e0862102c0070aa6155c10582052ac908660018009026a19a42608e6303f2390a085c5ef0bce001c02b866f2a6d03fe44c8ef4813717bc2f3800700ae19bc00284b5097a000c10495371df9015e2a885530b86001ca984041800e000c06b80d51d6900260028553106e000c00284bd0bce12d42b785f71c3600242328057044a07e4703807d0862001c70880d51c3a103c020848d100a1ebc0c68ddb01b602f4a67828504a60aca02bc005096a12f42b784310006001c70880d51c36002470e840f008212344038783100a1ebc2f385f708ca06a402e8131056a381c14281f91c120624ab48dda8083001c00284bd0cba3842004c003000e001425e8e1101aa12d42b784310aa2155c052952d1b66002471196531c2604e40d4877d276a027412982592f8a3832004c005097a15bc0208e1309220022020c411000e001425e8e11043a02946d98031000612d4a96804901aa1d5a004c007000a12f470880a51b66000c25a952d007e17e42f385532606383c2bd80091bb6012c9d095290456383412c8a6a8013001425e803f2606383c2bd8db3000612d4a9680071c2215bc21885ef0bf2154c05795d905120a9c3a889170f2601c4a5c822b035a3832003c005096a12f42b7803f0bee179c02b846501da168c0038e2307a2386c004821f0426384c9818e0e8013000c0038005097a0024709813900ae36cc06780310bce12d42b785f708ca168c711874d009210449e440098006015c00284bd000e36cc06780310bce12d42b785f708ca168c71180ed0e9a10c401f97492c3a) (q (ReplayFast.packedGroup 6 0xa1c1e4875f296246d2307c68f00ca0e5c12a8015002e252c4a388fd119619141d883ad125624bc9f987d70efe4d0cb17893d0b23100ca83451582de056c7a6450f847a2d721d1c6b9285d07e612a823d04762322032ca8303f201944588255122601b40358039141254344d4932f0c520b5447289c5092e0ab404984831f0501960fc825500d601b4032891f11222a0c2e583a32a1a241a1d1c2551506246c2d78397124e5a6c487803909f64cbc28986291f5e024c4644065950601941cb85491962181431a8397149a5a6c4fc86f11176543499795a7136e18a41bd841d2cb623c2032c39715060e8ca868065147a1af4ad38a310b5e51141bd894b0a1a23e21d1ca83116a16bc35e95a7146251141bd88950a1a2232032d2b700da07e454185cb04aa01ac16a80651362235428985af055a0e8a032c0132d3600441d6815700da07e454185cb00ca234447688df028216bc27d8513231901961d68a8303f209540358011002a005c049932f0a26124451885e50e4202f420185190b221a340e28064886b1bc4b2743a3807600e47c490a302fa492a1cbc435072e27ac1cb843513a6143c4dd83a3146a1d04509860f0a2a09544918039007a149c33e88f510be21741bd9791133519f61cb843513a6143c4dd83a3146a145412a89230c7e1bbc11c968911025bca28ac5490a96284c3a88a228a1f10d41cb83a30e8e28d21cbc3a3072e2a0c95b88ec89330e0c0e28bf929a90e5e0fc8499072e2a0c5044499aa1a2a0c4d843978c22152428786bd0a2a08e431f86ef00d601b424c88b51156186c37a841d11260dec1cb8851113e1f5c43144998c22152428786bd0a2a08e431f86ef09321d3420e8851103219f43ab893f29e624ba3abc61b0ece264a3a6c9f70c3624e224cd50d0a1e08e431f86ef038a58c41c4929d083a1e5cba884988a2b0954541891a87470954393891f074610d43938a4487470e8c3a683a50d8a1c9c1d087670c4e23c4b778997136e0b5cb2b88ba874707e4393865104aa01ac03682d5074618a4a788a0f2b0a13dc28a850b0a92181412389b7117627e44cb841d028258a23a6c7270eae1d3439388f08eaf0ab40fc8a0f128607143ab950d136d1d5e01e80391eda024c45d474d87465a7a21cc441247510de36292b4886b1c944c287af086a1d043628723141e1d343ad86b50eae27943ac89f8886b1c8c3d782550e8210dc21a891e886f1c8c309861f12861dac27f88ba886b1c8c4a1872311e218fc39186ef0472283c1c586130a92071421c9299086a5024439879b086e214221ac43508865eac2f144398716184c41488311046210c3ce887104c610e4a044437886e098a3d7c723130a1d1c4db47898d5e1adc4a1477f8e8224ea3b5c039007a0b3442f885d04fa0dec4cb82372fb91d4630c87508ae700f401f86190ae61d442cd93ff143d1d9e01d803d0d8a0e4c95a4751807a00fc626474d807200f41cd88f10cdf0e7c42f462185b219a22d6c03d007e188c2bb4499807200f44d28987072e589a12fc03b007218849f69081007600e47c74255807200f43a684990b5a094c12a86c50d821dac3378a13038a0eac4cd837d04be0e9c7b8425f812622fa12ac7670eb616b424c825f04aa1b24377876b13fa27ac24d877f128e1acc3a8874114261524a208829104e537416d93e712ed1dfe12f83ab133606fc0da89768ed70954391825e8ecf166c3ad85ad093209543a6825f0e461d444fe89eb0586147424d867309021fcc45f475d942616bc51a45ad8932097c12a875d0b5a1c8c47a475d893209543a8825e8eb700ec01f84a50a0e130a35dc4a50a0e13ca24cc25504be2a0c289849929e21c9c476449984be09543a68617007e00ec28986bd098612642878a8303f228c420586bb13e227dc49c89870d620b6ca7246bb8e4e28244ef893f116a14740e280930d1909563a6825f0dde09540fc8a830a1e569c9978a0f073627e41bd86030c52152431888f1072e22ec4cb823b2c9d09563a6825f148a26142d68741058623c43ab89e5141e1ad4377875913f212944e6863d0a4e141c50786b50a92184c218803b002e00f43da86c51286071434686bb0e1247b443982550b991d6628e94148eaf0e3c45d474d84be1d344db950d0a22291439d89848e9b097c3a6950d0a221cec3a8c7270e4628d23a6c25f0e4e1c8c4d88a83137519be36286bd128d097e1d98a4d0cde28f43a689bd2a1a097a3a6c3b3149a19bc51e874d00260044036875103f2143c2e58a010a26102c4cf88c302ae13ec0a0918c8ea30ecc337820314791d36035803d007e01b42cd85af2c2e2862337c3b30cde26f43a3c5110e7519be1d9866f15062952337c3b30e82285c3378a0109f2565c3088a4d0d620eac4cf8385091208ec4358813257e28bc4614741807a00fc36086190aed19be1d9850f14aa1294acb803b007e141c26186c51296071433788c28d7700f401f8443088247fc29c91fc8d1b00e401e803f1eee3dcc7bc843b0a723dd2337c039007a13fc0498f768a1f129401d803f0d7a143a334c5492779195612d91ee8a1f143c2614621807600e48f245b98c264bb22d1c197032643b22c7d009032a3f2a2b7c03b007a41fc8ca82f92369131e01d803f0d8a337c260c6a90985124601d803f08b71a3c34d84c288a7545426c43ffa10e) (ReplayFast.packedGroup 6 0x3ccc0c68f0a84bf0acc032802f0076004c008803d06260f1c45f814f04bd0ace032899b016600e401e837b04f223d41c188be853706d401740b380ca00bc01f80b30552019410189bb04aa248c1cb8a55005e23d43b383b1133625dc45f823907065a3c39f8be281671b0c05982cd1469080e017803b007a080c1e083c50625080e032802f0d8a16b40598a35072e29543228255002a005c03683b12dbe171c36e84032f5902ce0328255124600bc05982a9055a23d405bc39f2d3d02ce0328a130ca201b42e5806504aa248c31a839714aa00bc00a806d0ece06d44cd820112ee08f4b5593f9144500be2ac8203002201ac12a80bd005e019401e806d07620d8c2c880b313a626ec52282b301724a943ae85cb206502ce10183ad016602dc3948996816f02cc2c880b704060a6c1788729040a287a2c8c0b304aa1642178c3812872143c3eb86592eb902de10183b1016601944bb872912e102ce101802f076225a412a802f1236080c059859b016e286c0f886d900ca28d43078a090c1a1bb400a80110026005c6d3829b075a264c11e8739287102de12a801500da5aac1d88200816700bc0328a350c1e28243068549002a004400980171b4e095448d820300da081420285c514360e6c4ef86cb05361adc3768559002201ac12a80bd007600e401e884507fa20d49a18fa521764114900938705e20be405b80b310961c2424d88208c1f156401789b1007a4a922acc559005e272403289d30e5227322b9c57312351566017855904aa246c2c8c065124615ce394891e8adf00e401e83bf078a09e22acc06b005e10c424b801104aa02f414d803b007a156405c900f1f820be417b9035077e40b22acc0b9005e01942418a350c260a6c35b86ed0c8200440358255017a00fc2ac899305b60e0411e94392e961f5c21d8df50b9915661d6820289270ab4b194203872e00bc51e80650405124624d939287af1b64b23430b85ee464a14dc02f127e01944a387291285081612a8015002e0ec40dec40329cd00be0de802f00da08141ca830b06c60eb43a0839700d600e401e806d149a25ec47c88c314321d1c1a681c5053626f2185c02f040a0e540de837b00ca0e5c035806d063e0ec41eb8a5511f2230c11c8741143207143a389bd2f82589494e4205872e081418583b10e82285a185c205037a00bc1bd830b0922095448f8997141e2f8c9db857289230e5c12a806b00da0d3436787411226262c5f187d92d964da45028a1913b64d6a185c74112c50816017806506160ec4102430b86160f5c0de802f00ca0e5c4cf83a7047a01941cb8a550c1a0dec01c803d0c3e0b34461827d2fba01941cb8a5509ee13fc51689bc87af0e5c12a8927076223fa185c1bd0d721564017837b072e095400a806d063e0b64100830b124e247c322834d07ae20bc464861f2c960b349ee85c70a724d6a1ebc39704aa249c2cd859f2d562452185c31f037a00bc1bd8065072e0c2c5268205840a0e9a185c31f00ca0e5c12a8015002e0d34367830b14aa267c306823d2d965f7451384f70c8612442c8430b8d9e0d3418f806504aa0054322830b13362f8cb6587d704c2288c3fd88f50dba541c9ad964b07ea146424089d30c825d12185c34d00da095400a831f04020b6435c860d040a0c2c0e2882f0b36167cafc96ab17c6263a185c6cf069a01b412a8015063e080416c86b911a24dac5f188e90faa5aac416976a840b19142ac8255002a005c036861f059a4f742e386dd0b2106f6017837b00ca0e5c12a8039007a252c4a388fd076224ac3c481bd1196187c42e82cd125e225413e8be326f61dfc43b860d0e1213dc27f8a2d126106f61cb894b076201944a38789128624ac12a88fd005e0dec12986150472183c0de83ad125d06f63678065128e1bb412a88fd007600fc5f182dd0faa5d2c3bf84f70a92055e9a584c2805f00e401e885f00ca0e5c12a8013002a01b40178a4d128623c452283b1071608041b189710e82283c0e2812721e500be01c803d10be01941cb825500d600ec009806d005e252c4a388fd11960ec43c48615125604a449b8895120a048c82e8f3b02c605f41d6929b125d00be036815707620d8c359802f007200f442f8065002600443a3875b025205440de820505660d34185895b28462552102c01104aa01ac05e91112052064c8b641bd80ca06f44bf88f4837b0e2c9fb4157807200f442f839711f206f41d48397007200f442f88f900ca29541c5803b0026004401f88c30e82285c0e2962722aa26f42498156805f00e401e885f0c1e00bc1cb806b00da08143a08a18840b00e401e885f072e23e40328a55071607147b88747040a26f20dec065072e29541c58255124e01ac00a803d00da08044bd8363069a47c490781c503e228643a88a26805f00e401e885f0c1e1ab434986910d1e019412a806b002201b41d883ad06c602f4017899b11a22544481838b069a40a405c8980805f095400a8011007200f442f83ad04a20ec4009812700da08043228065002e07e40178977119a0e0430a97dd2e2e13dc4b18619197a1cecb5b402f8022095403580bd00ca0d34367802f11ea23241c097c3241e40a42b7828907924892017c2db0de600ec01c802f007a00fc1be94d521e63e2c92790a51d7e483c81491110faa06f412c93bb008e01d4079922507ae))) (q (ReplayFast.packedGroup 6 0x10460f8863b047a0b743e9886e8403030c060802300de0802191c52f170d02c646a83b3165a0eb45ad823d26b62e440f886d916fa02c45c3812326de4ea45cb838714d10a369ad8b750a3210845be849b07622d3c09183b3165a02e4bd8813f14d102c631d823d11c6239c1d88b4f0db207c416e94350fae1f543d19343277e0a4c9a293ff051a1604191832b01620874208957c91ab0ec45a748d183c60d846a448cd9e72063478748cba1660bdc8fd48c9845a08cc12f466985b619a2461c8b1062a0b8c10048bfab5a575a45dc65d01b21232227c5eb0be6113cad69230848308ec12087d706d522d629284d891630b7c18a40bb843a02ea455c3a919d5228e1d08a9e8c6f18dcbeb489f84425b02112c2ad044907ee0fd85bf2dd5225e169867087330e6444b489b8de254ea253c11b004e07821efc4a707bd225e0ef92a7048e18941409678912b039c24b489380fa053a448c52b02463a9442d488d81ca0b5242ec3fd0a52410a42dc52b258d213e1c384c6909714bc96748438dae0ff431c851b0842126c909847880230044651415980220562420c0112ec119d60088674906f004466248318022566a126c011049920be008963c90570044b5c4827802258e2412c011276120860089614903f0044515480780225872402c0112bf9138600884e0857b004415e47f3802240aa169c01105a51f46008928a8f9f00449b147c780224d7a253c011094d1ebe00892f0805b00440164071802201c23a3c63f0e8d10e63d78439248610f491e4439888610e23d7cf851f0610ec7c0479d97ae2f4439d8bd48f13298c535873b14cd1dfe27f84fb17191d9e0f887668ed7096c12b8f74849309fc1248247029d10be045842e8ecf4d049ac96f28ebb00449cc475b859a5e1a3acc14125a11d5e31d8bf28ea318e4abb468d8c6a1a3207fc0cb01fd126611d84988e9b1bb49bb47478da6216a3a1c6b92e8d186636d8618844b08ec112435589020d52244c61509110f6e2f983da8e8318f494a473b8c724c8a39cc51f27b50446097811080730b8401c47358d8a4e0a399c6c5192d1cae3628d40862b1b1418a431b8d8a0c6a042c04501091b2e36294888d870b341ca96368d5b1bccb2046918de250a2346c60b29c519f610a959e8cdf022497f462f85765da230cc49b2611183e32696588b9b18bc9fc45c58dda17322d6c6f12d8d164601b95b0888b1824222457d802208c49d9411181e604422b9c26d2c1915be1c7838b1549156600883f10952129c9af80a108cd133e24d84cf285a1fec40744c7827a5f421ebd317012d0f3e0c48fda879b0a2482743978c8e4e4416185ed28210c66079812f293d0c5e7b391d7087a473216bc3fd225d0a6e897846f2269097e362831884ab02e431a847f08fa178432e93ee843316fc9f8420584b605a41e642038022304a0fcc0470e6a07d20dac0171636361427d8d24802f005c27f84f915f906ce4fd88bd09fa29220abc137016f0bdc1a940b38062034c3a1406d80de1722035c6cd0c660ff42d280658afa4f4c23c403f819e1cca01ec2d9069a0e8a01dc0252d2900e63628399062900be7fe91a1051246a200bcad709fa342a00ac6c5078a0c4c18b82290366078a009c037087a104c95d4011805e004416b8cdf0d8a0efcb774011805e06d400880130d6a183412a8017007600e447f823d2e9600bc0da8039002e005400883850ade233201cc03b002e004400986b50c1a00e41c2872a807300fc01d80170022004c35a860d005e095401c803d00ca1c244358729257e2f8c464866f1235019600b801500220e1c2b7888c807f00ec00b80150022004c35a860d04aa247c11e974b070a15bc478403b80221c1c27b802f036a004401d89710e5225a439d895509fe226a01dc017002a0d2c1cb82550076293448f82052faa287a01dc4f700221ca401d84f7002200bc362825512361cec3ad890709f2243a01dc0170d9e004400986b50a921bb401786c5007600fc5f181570fa9005e00a834b005e06d40098065072e09544cf890312a2265c367820526d6263a00ac02f036a004400986b50c1a01941cb8255007600f4189837b002a267c4818951132e005c3848873268658bc102898e802f02dc0174015805e00f401d8313073e0dec00880130d6a18340fc80b72e95004e0328013132e0194009803f005e262c01e94a50c32264c3948010802700bc1cb825500d600ec01c8015007a00fc0368203002e1b0c50c81b5073e004c10089630626217c154834b29322824b55863507ae281200bc203002200bc01e803f002e529447281b5070a258c5f182dd0fae1f549a193bf141e00bc0da8963072e01b40358a192e6a081450240178022005c472861911da1ca4478401780220e140598219002200bc362803d007e01b40da80170ca21ca45078575040a172200bc219040608f4008802f0d8a005c5048a0f12c6187435782dd13525d2c3ad84f913e1005e01786c504aa005400b803d007e01b42ba8619037a172210cc011072e285c10c8a4c840700440178255007a00fc48994a50c3215ca05bc4f7098d02ce008802f007a00fc30194a5079d01963b3802e802300bc3b380650166004c00888f4802702dc017401180ca266c14d8013024e004412a806b017a080c4dd803904be0f0c45f814f012604f4178cf470567) (q (ReplayFast.packedGroup 6 0x219c83a815d1e590f5643283d512625b848354c978a2a41b264acf4f02de41ba646c1390b2132166b18dbb27b236cc0ad8db698ef05dc0b08f50860f0c1c04b4c6f8c4a4aca183c30725a931460ba8f54989b3d9c0b4914e98973d040b79064986b3d940be91d69837562473b8e6f02da391260acf2b02ee42f2609c16f02e63e8a5c3d1af170e41f2600d245204206648844bff82724c725fec0fd2916025a5fcc019029d2fde5fb8bf91f3e05e47d74bf982ea05dc9384bf79ed6471c0c091de97eb1bdc094812b0dbe530a5f9d5e7014d2f565ea8bf302e205e48624bf3a4e205cc85a4bd7a356196c8e04bd5a38e422c0bf91de978f17ac9f44bb58bca5c2a5cccbc717322ed478e8181210d2f1e5e3817502e205e47964bc7ad1a05cc0bb8f24976b05fcb428f6697333d7cb429080960716bc2d28d1093f3194458149b3936627e25c9cb9321163dac0b1915296072c0ca9a4b9782c63d925cac62b08c92e4e43390c502e605dc7984b9182de05cc78b4b8782fa3d6a5bec23b2abd2cfe2528c7d09561ed259ecb3b167e2cf44218b3896eb5af459b4b5d8c9a0a9a5add1e9244a0bdc84d49dba2ca276c810426784ea099a5acd0332236064c8b94b4fa21245940ca92448d731ae42ae975110510f7e1ef802c95c32d3c57090af05ee47da185d07d061646a25a7cae105ea0bcc848494385ee250a596d09d24520bdc8f5445d978e11746c54ae1a3e6429c17c9252951b00cc01b80311e4d283eadc948d141d27364e68a8c958704c409c911a92c701244b14a9b881e104c89249f993f24154099907e948b29140988139220a196c88d49cd81aa2732546c9cd01b203447b24a6b806600d40188f1e94d30dd43554a6394c6061c0c5913c94c7436c0c7918e94ab449c89d855b21e9130634b84c0937726ec8024a4d8bda5e7a522c1310272445251ec21b041e425251ad1af0cb6477a516c06f00da172c36e86490b321b041ee4047808a011a515cfed031a4342513d0d9144706447e44a1f81ae105c9e44a0b806e035c50549ab81aa26aa503ca07210925de4bb89aa9437432c0c5910c943344640c590cc936704d44d94a17842a086c8ca497781b225da4b9c23112e5284e84284b923ad283e2ab86aa9417104c9e44a0984ae02c2503d07d0cb6422a3b6c0d70eda448a023c04700863f324fec04513f92816027822300e128060218fda93d746b48b28187221125fe4f5897e93fb010c7e549f9826e04d409790e0919b23347ad49f788260fa206fc04b01bd27c67b286571ed527ae4f58189030e3ec24f5d05503263ed24f2c1d906c20c4a4efc657221d276e0c9910893a73e2432b8f82939b273406780d71f0527367ad80d32359265e4cb8ffb018e3d6a4e4c9c9139a034c0668f0c939b3d9406390049393033c06b80c91e2927168a98657229926f62d1897e937743a40cc91d8936f06340c79024936704e4098905a9363012c06d8070935751bca369020935346b432b91b28ea704d43a949a5a146195c84e499f845208bc12f499b9ff6437c0cc91b0932f033c0648f0e8d5b1b6c3564993898615b4be2498b931629243938a56931719444c2872914a1261e8429063031a3f024c1c3210fcd260682d907f031a3eea4bdc21b026e25ea4bfcfb320d60634829497ba84e0aba4bbc0cb200925ce2e4941900e125c67f88969831a435228bc033043a035409a8516813b096404e496380863f5a4afc0cb01a23c321eecc8708060f74261495b8322063489e4955832206348334951831a3d0a4a6c51f1651252e32e8faa928f19748604943826e52ec08b493f806e4aea49ec5e70bee118a49dc93b127a08741079216927b24ec9028213245d24ee108821f0436483249cc1392d592246369889090cb0f540ba8864926f16bcbaf49359ffe451c0c990e2926305940b48f1c87ab4fb41ea45a38b1e168c0c3818b1fb9163e49885a30b1d24c67f090c703324542497c441087a40f21f5c3eb00591a0e0f8852907fa1a0a495c8a1070a2302493c49b261e491a491c6c50aa61b84a6b420381d6080a26cc49b0a3e136248fc5ff0bea14bcb1046838172190443686830f821784ba9429d853a4842243c4132d7e121a48dc6c52519245654681da8b4706242d147898f122992489cfe722860634865490f89f61862483d38525425f6a482c6d30a564b023a4cd5d0e91240e0498f771eea10ec7b948ffac9a03ba08ec11d2806061c0c68ff291fb472c2218f6491f3197496548f5a00a468c14491ac91e345c483b82f722b123be0b0815b2185037e06f807083d315b40f448ed91da3eb479781671ead23b6476918b02fa41da476c16302d6430a474c04f044e01c23e9c23b2d611dae3b587d291cf05ec0ba908891cb540432ac65504ae09747c346558caa3de2471c0b90e35237e292852d15bd235e7ce90b302de47123dcc3a30f724a6246acb59027e297a437c86f0cba19648c4486fa2ca195c8b547d3a3ee09647cc45818cb24912191c383064510b601b803500623dca085c10b1a6d0946012802b04a110ae86c818d1fe90c8e11d861708690a8615087450c0102c619180b115062e5a058c0b117321c8c5ca4323972602c45cc872717290a36215842d005902c605883b3165902c605883230b020a345c8458187622d3c05886d903e22df45ba96550645) (ReplayFast.packedGroup 6 0x140c4e48a9309062a522b8c27918022b843b58b450e522d0a281c2790cba27240058b750a0619541c1838f0a52332a023c4ff09f63242020c3b328b24d6c4a58947198a05f41d683b1078624ac0a980412ce22cfc2b892db172630040238db2936f4abc2a3499b94c632c2495c86f172624ac6d942b382de0aca4cbc9b71335257e4af8996936f26dc9b0910c972f50145cb9683031e312a5cbcb970322063c0b98fb0972f59f40be967e88eb474c23a90069727195c32e932d221e06648134b8d88ea411a5adcc9502ba056c7914b599586197428a4ac3958641cc688914c95872b0c688815d1e552b0e5cb90849437286cb454a69a366443c0c690269427110421d8f60941733dc6828d0d0e763472502d035031a44724e4cc9916b52696315866e92e73cfc0c68f1492671af43da403f875a306401f48af8e3a29a2452c6570cba48e2282cb83173a2de439d8b8c86e70bac01642e380fa0dcc0a7404780ea284a01fc651007e14bc29d85390a66141438e8047039e1e0c5dc846112e61bdc25f84b30d564b54183830507a5011e25e84bf0966489c2308cf328f61bdc35595c525aa0c1c98b830505c6276c08e8971145622bc07293192d56011c49989f91586282c1058071114a22ca499c17902c2195c8be48af8cae26923c1c5c9045a576a282c8af0a6614e429d8505007d1db60bf8d4702ce451a282d47b086219441d8812b12e203941e283c1140a25cc4d996ab244e24cc4fc89db023a25fc4d2876d01ae06a428287df0f0524ce1e7865717a922be29985390a7624cc01f48a5914a22bc39d88a6926711841f08003190e194425d83f117722fd4b028b9313f2274c1e283c1053a26cc4e489db12fe26943b68b5905ea1d4a28ac515126521964d4886f1aba056c4324c99994e4264179908c972b0bdc7a4486790ce0ffc0b081771e35257e06a895e88c718ac5ca84b508c5306eb4e8aca97fb05f40bf8f509777058c0b381651f3529ee83c817b1eb126ae315827e85f7179417d4977935625da4edcd8d12d3276c0c4896893b73fc40c38fd8925724ac4ed4a138cb22eec2d4926c934b402c8a9819321dd25ce0728972925719640c9913687f71c7c300403f8a6600fa12ed11d206a064c8bb403f807e146443485390a5e14ec12e892b145a0ecc908811d036a0ecc1d683b107f61ca45658af5156e5a7409190d487f70fec56c848315d10fee35789a509060fea4d2cad115522aec5698a7b0d9a0b74be6492b8ca20f4c38e871f07660ec4a3589d312e24c9c0618201004a5f4a12ec53b0a5e194429c803f10d21bdc4958c4d1836277c5cc8c51142626940da82b10e5212fc2418973243e343416586dd027e2dbc5fe8f47227e09748a34c4daada1fccb34492b8a7200fc1e9946b125657244b8492b9256284a522d0232216064c8b34a1393be31444f8cf6503024702495c65d125527aeb32865d079f0f3c64c49df98a231348e149d3935221bc0c389d30cba277a4e9c9a913d619646c549c582be056c85a49a5934a195c4e289d31eb205dc8c649c593e227140b591de807f0f0401f49d382ba05847d749a5934a274c8c281771ea5274e0ae81611f4d26968eb89f102d6271201fc9a50a721bdc29d8533007e073c25f8da6807f571425e8a13135221bc6628161139a00fc9da877d03520efc522403f929601dc66281612b6a00fc21c8d630cb249da4a5c9d30cb2252a6d3c71d060d269629989a4965b19645964b9387fe0f3c32b8b92934b0f044d24a2d876204aa4d2c53b0a720ecc1df83b1025626cc4d28a13a8f625c24d2c12b0ca2284c4e6897101820804516886f135206a43be8761295e251e4d28659128d365635b94149ac7197421c4cc59b62369a515d149145606240c38fd492e3244c6da8d631b2a25c21e7c3cf198a42126dbc2712cd136c632e8db09b17362c43743cf879e32626dac65d122536ce8108659209536c632b924a9b4f490c32c92829b2b06240c3865d1fb1358e32e8d8c9227244c6b18189030e3f3a6b1cffb0326437a509d665142619746b14a138cba284a6b1c3cf1ac642126c6d0e9200a064c8a64d8b830e44da432c9a50cb6251a1ffc86507fd32668c290bd02b6475a1e7c17302c241ca08ecc99023a0f3ca014d5d90de26a46ae815b0cb243026b1c86719890d56a9583550cb23ad26aed165213a056c8d649a9a3b626a26a5d18b030e44e26a3c17302f205848384d418e664b52495cd411a8e05e44954d479eb606048d74d41a46a46ac0bb8f7e9943110479d495b92b632847ef4d3f89564d7264bd183031e434a63bd2a5192e135a127c2e1049d31466288c771f3605748bc4d3582da06047a34c5182be05e46284d2f82f205dc7cc4d0b86264c2ca4384c0970f2e1c685817702e63c8264bd50f07b5145664b851502ba3c825dccc8707e22ee2696d2372356063c8834a1394263444795815d20e534460ad816f1ea5284e8a68f6502c6284a5c8cb911f85342e7c2816f213d33ce2f385f708bd2f5e5eb91c687d71f1c1f583de99bf475c93481751f4d24ae0ba8f84911f24ac4474cdb82ca453a662c167229932c687791e1032a454a653cb5b05f20bd48f34ca38512411a54dc40f153657540c6903a92c701144b14ca1831e414264cc11d21ad28d620a925a9437286c0c7818722d124c651a91d690cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39cb0c848b08b1343680990f7031a4672685c4a50e5a5bd267bcacb15460df45384cdf958e2c5c1c28a6c99bb1b4c36a8aac99b72c7c2b78a72998b0dfc6614c2b9c9230ac1c38c64940f05fc0bc8a0699634e3c54f8b1707022b1a653c0e728fd326634d8348992f07ac9f5435f86be01c264ac38f1669324e1c2838b1521016e565805b163532462f682a695172a2cbb98bcc8cd31bcc3344c6f84b2465a4b5c42112d65e52626ce7902ba374a625cc350972219a1f5c29d254619c2050c0a107d52e465c8900680b7016c58f4c35986a42247b4816322a130d661a907702ba3cba61ac16f02b63d5a60cc6432efd305600184430876373a609c5ef0bce073c3354bfd8c8a59225fcd1392d92462a234d0cd1fd206348a242c58c3a11a215fc2bf058a01c25facccf17de2f8c6474bb98bd617cc3384449889219c2234c4690ce12e769509454972b008cb9c4a45ad06291489c818d20992e4eb8d8b0a94473f2c14490dc8b1f163c80190e70326452a2c7c58f1fde0634869458f8312061c7eb442b8b46163c215818f14450ace0ad82b2971b2dd473e8e47032e379a5bacb751cc206446f14b758312062c7014307860e025a00ac3c100292d3e8de96868ea31bc43a843078d2e0c1a59fc0d319250276068809c8b4704ec2d14b3d8de25b5a0abc21702ad03fe10780fe96071b5cb2a4ae1841a51f24f2c5232f690b8e08382e28bf70e7c4f2444f8bf6113a212c4252e09298e0ef8cdc8d23190434840658c720192009c0d3002502ee06c80ba90571b144154a45831e06447ed4a279e1a05f47da46a3abea35aa183c6a30d4e0c1a499d27f2a1a24ca2c0d32d0b024a1250bc6c12991284e4db92811f5a10f493c4a0b942e464c10b91a88ae3304c2b849f184e64ba403781e293a7237c57b8b010a362baa00bcb03002d23f6b2e88fd0a42147469948fd9a7a149c6ac431791fa0c5a4e4d47b10cd26f67c684410886496a4dbc9b71f4210ec7d449b78882110c93a48fd942623f2433c867136e05840bb8f56936f45440b58f6892b73c6c5ca8f4e8edb256c3b689b7210e057c83a49b79a8e05b4835476d92b61db40b88cda92b7256c8408d472161256e3b691c302b645e2495c1390262445a477c92b11de45440b3908891df23bc0b990769257462c861815b23b921a673e8f0102c23982433cfad231605748ee478999be34bc4f84783ac1a2e6232ad0b121520bcc849428d851a30422b8cf2902ee42da1ffc3ff10ce15c47a3817d20d515c60b581671e3914162828c352109141660a816f02e63e9a22ac16717f9112e7fb828922c1097612e8d4b0316063c86b425da29e43ac0ca91dc84133d1c79a81951ed101061158362807f04f409f8cd2802f346c68a400d807e010412e95c5001a082422592cf002e19449ad921f244e51ec25c89c9078204742c781792379112e01f8041001a082425c8b7484bb082402084b90ca200fc9ad800d243e57144db92cf244e0a741e083ad02a6163c62889c884130f24006401781f6515a006c209002e0104328803f26b61e0c006947b04b9082601f80410972005c0068651112a151a006c01728f60104ae284bf097a00fc9ad86510a8a0ecc0068783259e0eb4531400d81c6029ca2d8023004256dc637811b06c2170c1d881d90019005e02084b9097a00fc9ad86512b8a0ecc00b878308c2151432a4017807e0ecc02095c509724d6c32880170d7e49fc434811b0b86008406183c30ae1005e01f804109724d6c32880170a8a082422a825dab8a15c200bc03f008212e42a3803f07660104ae284b9097e12f49ad865128b224ac2cd93970b864c9c2258c6f0bca59c439083c3075a53340a98017169e1dac12e8b3d0f120e34282401782a6358c32e8a0b148a1ca400b492b807e0ecca2c80410972571449580fb075a05665fc815888ab01b44ad444ba566170a18ccb8d24f50bee1c2850e808328b40208511063101060208c4d05f50c6601f935b172610c402082fb15c2102414e89d308aa112c59f811d137a168c2c78a2b02e6325c18c8a2697270bec570803f16eb19444db42fb95c2010417d853f28f600fc9ad865112e215c403e878300da029a17dc9d3007e010457082fb26b61944a3d84970f0615c259fc3ad167d274e57089d288eb11d48ee4b3f80fa054cafb814e95c30f2459f8041007e1504570807d075a054c0a784272bed2b86328803f26b62cfc3c1854507662b840204b3f807e4d6c02080e30ca2029ca2d807f167e4e5c2e18625078609ea59fc04101c651fc01f83b30a8a2b86ab4892a85f7039c2a34103928e33140b3886e808300fc37b804115c204ac09486df02061c842f78bf50bde525c25b82fa95c30104288803f07662b8459f92a30a8d2cfe57080410ca200fc9ad8783244e2e5c4e44ae1808200fc96783b30ca24d6c3c1854528b20eb41e48a6382a624aa4e4c9f90a05010651680411392298c32892af007e0a749ad8507243e140c32b82ab13b5298e4e4865100824abc4e9c03f0a8d27261e4804092b7125c2a34041807e4d6c1d986510082256c03680c1092e0eb42a3850702a625c24adc04112b614fc4e983ad0a0e054a4adc041007e0ecc2a38655a54615c64cb86590a07256cb514041807e4d6c1d986510a8a51642a08041272e170c993927f075a0f0c68585710cba) (ReplayFast.packedGroup 6 0x1a642f791310bce52a41e985530aa2170c1aa84a30a6617e42aa827b2a4a0bbc2838521080a145c5078e7b02e23b7a0a2c4b907821a642f79131094614cc2a086a70aa2179c2ab94a904d60d541df8e81028a389c03e837113e2097c1d341458a661a642f791310946179ca54826b06aa0efc74094cf0a821a9435386932da6144c29081451cf6062472f4e818aa2154ca218273073e261422e953918b909ae2f785510bce154c1354e238752054a2adc5510ab62fea710c3c5062922de45b93c89c2326143938b1a9bfb3adc75182891bf9156e0018e890ab63b8a109ce11043e084c74b4e119d9608447534a098bf2179c13d800307c2154476d8eb71e063a3ca9e8a08941f179c2f7866d1c22388c71086590a41145e7828e7b1d723bcc28b8e208d3f000c1f086990d4a1a7c2a885570d2659845074e73924a289428789789ce3000c1f085e70aae08aca104e6f80060f8407d84b919e65462735c22d062939a632e82b689bb0e0c26e442fac9a10bc1334e678202224a2bdc57b13b939961ad88b09c1701a4be74ccd8c8a392a32fc65f1999112630e84490c012196b7188649b7705747bd42b584360ad49e2835297231be497e43fb8df60ddc1fd4b79ac1a5df4af541e5976a09e45e3934d03c911a62348b791ffa064c8704b798312061c7e84b39aace36ec737817b1c15022e04584eb02a1289e5bc838d071e2ce245fcb91117e289a731d16d0dd245f272dc61f0c8a59bc07382ce9cb35f0c8da4e5787aa138c5cc4e55827a451c729d0cf1c9f06347f54e4daa9a030a725c673295619c222ac4551e4a05ac8384dcb8c3a5b625e8c46f17a115c66e58571210605f47b14e49843608548f84e3581f6224a6d8c3c91c6934d669a8db09c8b13f48bc4e41914a49b432c92329c7f34844c28d229c7326141cd95e51b2d38de1df876c9c5312fc6a0415f82be38a2713d66324be5932628c6710c8610120b6cc511c4e05b40bf906e8917091c2454e3587820f523c9c20f051203fc0fa87930f5538ae0b38fe0858b504c2478643058a379e2f693e2858b19cc30f82c52b9a09f269acd3502d205ec8374d359e4605947a74a7b94f605940b48f309a37162c9954cc5a18605ec7d648bf82ee05cc78346d181ce22fa243c6c90daa1b420afc15f02e259ea238c471090d28d620b8a34993b085410d820f23c530ee6f38cc5187518467cd861122f1314692a90a902ca45ba1e6c3cd24451b463688c9c975f11c45d749df93be314469a8d1a863338ac18c49d193a205e40b9905c93a3274488f4e33806600d483d4e2b88da11c48204cb58cb612325c1c033006a423a5a2cb45196a2e0a0b7d0e320ba05bc79d4c6f9ebe31bc8d5415fa0de057c83f4e07a886381a6e1c22d03c127166e189c49c5345b4852815b236930ee6f38c3a9c4f49548b68167214938962cd884518a9381e1238629176a2f1c300461182c642c2131c1c50c22098a64ac59b1c0d2e0e1c38c9495172a2c1c6838717592cee59d8b82968b32d45a28c28996b0e241bf838d16c515be65a856f071a2d1a70fd0ab1f2605f49324dbf9b7e4282290ce1f0a4214746984e1f9a76149c6ab4e1daa9a02aa70dcf7d235205dc9154e199c32386c0bb81611e99386e8b3815d1f0938668a191af02d63d6a709d6731c2605dc0b08f4e9c27384c8a24e179c2e42a48dd816f1f21385eb8a817302ee3c8a709c16b1eb9226e2a5863b1135383ebba8c60991735c41a68c8a9c1b00ac2024dfb8da637ea310c49b0c41382635786b7187d188636d86209c0f489c22e4d259a421c9c692474987fa1d2259dc38d071e2cea701c6151ded1196247861d08c937ee36a8dfa996b31941c48baa96f330ec1c48b78970731041c48b82945f318c35b8dac8f2f1c9c65a44dd84765a3c3cb8813257e28ba191c41d06460e0c26e4ddb9bb6374a26ec67909b92b0e16f825e8a2b0f54561865d0782145222ec45d2ce938066068c050e4e30225a2c37f07062d126fdc6c91911177e39887c889bb1a1c34086890bbe13726fcc7231a0537de154974c9beb01c416982189b930e1c27f8dc88b8b17143eb4df38e5235ca6f7c167216537b61bf88629bd735343938d508ab318ac2ac4d539a9e1ca46a94de99b061ca46c34de7871a0e1c60e4de5870e30826f0c6b305b63782493c6cd0a360ff44934de38a9a12749dd4de18bbe137a6efc421267a491a032c3fd00c9376e16d86b30bbf1bcc2ef4dd389365e6a6e7d3591089373637c84a512452d6e20a83e891cf2d6c4734dcb8ae2474a6e4cc57250d371660c86709b87370c0af81652115370e83c817122a527168be89c5238d37068eb918502ba3e9a6a0c6fb1a812e7632382bb2c91218e5ce88629197232c92b48e7a0fe3d740b1914491af235c4738f6902e23cba437c86f135205744a54081a59e51fc05380812fbd36fe7c3817d249136d693986e924ad36ce2f585f30cd536c67c590a502c645b26d3c46f1735363601080069b17451c0ca90e2927b3d14bb345a980ea16a23a7c2cd2e99199e00183e112790816068821b040919862e08070852f1d143338661052d081612d874f0409358e91b90390512486a6aec189030e3f4a6a5c9551f89351e123899092a33da44a88f189a5f190cae686729a3b08ec16d81c52e31346e7af816b228d345610f95ba9a23)) (q (ReplayFast.packedGroup 6 0x27c600193208cdf000c337460180061802355c0030d55276e9c088d6935b04fcb80498d99d20e6c69181db070e1abc309935492f70d84412493d8e462bf2499ca7328122a9247ec5f7073522d609f88b491f31ca457348d18c0e184c56a474995fa2b5c5798aa10e923652191c14106450fbe1f781e2915f000c1e9832d07792266b2582cd1a5e1b0a34cd39d0d3122566c1851f1add210e1c9873490831ca46934807875a2b2a074c68b01d1145e28b8a2b017210f47858f09030e3c32400c0030dee22ba3f0c84517d91a7eb26869e8f071c8c56b44a18a9607c411c942a847f128439184a315fa2bcc11f8ae689432c7456d8b0115ee2bac56686af282a0e1449384a08ec718543098a608eb32c7456d8b0115ee2bac539841d2526206449383ab16262a2453a979316151d26537838b15411c366498a5f0702296a353cabf07022a5a352d36911065e5234fd5c9015650cc215466780060ea41c9873305c252fc371837914ea199a34ccd750a3e3622349c52b1a5519ae09e813f19a1199e08a8e211bcd17e616c86828bef360c64781bf199d17be64f8da48bcf0ebc0ed45bb8e522bf22d5c1eb0b2915ee39487251b0d156e36b87488aaf184c3ac8ce88aab000c6a045539e6a43a421e90e48aa3352cb3f451b8106530228bc29d13b5134e6c5818b031e433a1a7cced069e32aa267c4cf07362c643918b16899f38444c644a38d921b4c579448d8a5a34ca228d679049d0f2eae4812b08550d56296852b15b909ae20b8cb4815314440544213872a351a0e7c0611535036606c88f880230b84008414585ea25ea08ac8d103cd03b628d84ce81d31b5cb2840a98c46210200bc7830ed9001628989328007005c002814500060f842a28cf2802f02a4002814500061a642f785f70d4a15442f385530a76151400b84ed0e4203a433581b509460f8c21d8efd0e461172054c017000a051434c85ef0bce14ec2a2872101d219ac13584a2802f154c2a885c3000a15146094005828a1a642f78553000a005c29c80e90e42128c0e780a9091e0f2a054c005002e14e40e781150bde1a6439084a30bee1a940a284ed01d2000c076844301520d546ea40a9802e001470585ef00ce125c00c874f0151073e028804b1c1601347218e051dea4f1c78241159c160144027804d028a154c7818ea31de211442bd4017800a382c2f785e70cd6005a076c5510aa626e44d7859f1359005ebf18005028a000c1f08cf3009a012c33380ed002e10ec3b18e7481db012c028814500060f846798e0b1dfa381421d84d3134500160a280e9000a03b42f781cf0bce0454169866c822b04542f786990a721c84251855304260f2e4c28c94842717bc34c8721094617dc352814509da0f2c78241158bde1a6429c87210946000c1f18443112a15442a9855b1bb100162f781cf0d3214e439084a30bee1a940a284ed000a0d5473d4005839e2e7c2a985510b864f3444c81152f9e08b410585ef2826594c07686990a721c8425185f70d4a051427680030aaa1a4c3da821308860d54002814500063bcc7488ec91baa103449c951b2a95084e2f786990e42128c2fb86a5028a13b41098355a73a0a6639188fc842700140018ef3191a3b22076c5ef039e1a6429c87210946051400180370bce154c2ab8e7704d6001432888991de2012420683551e0619b407682991d8e3a8c10981390dd216ea1aac003028a2264778840d0092194473b8005006e4f34b2997cf173e3adc763820b045a04e4aa892cb1ba251ec6fe41cf8aa6155420281cf0cce051400183e119e617bc2f383551cfe39d421d866b002f154c2a880171a262ccc68c4355828a151c00281cf0cce051400183e119e617bc35285510bce154c2aa86930cd60d543da8517091a305421d8db71dfa17e476b448d8bde179c335800307c255cc0a28cf30aa60f8c251800d19ea12346848d191086340228bc14500060f8467985510aa614bc2d5869f094639bc28b8c15002d0d560e785ef0bce19ac00183e12ae6199c0a28cf30aa2154c1aa839b091a3bf422e86e90e0e3b141df8ed6891b000c2a88553087612346898d1910022ccc3f094a31de91a7e2f785e70cd6051400183e119e614bc2d58e6f182a38fa333c1451cee073c78180031df2104c00280370bde15442f38557113219ac1358ef10cae128c024839b0dd23b1ca3583b307620efc1e28e3b127a282475b81312aca549446882530865123621d848c8bf31c1c22e426b8aa615442e181450ab63c0a076c0ed100d051629f84b9028a1a642f79131094615442f385530d2609ac9e6866b07821c3428b855b930a117228bc5ef0bce19ac33380031dfa376421e83e3930a3492135c1450d3217bc89884a30a82179ca5483e3167209aa1f1c3bf0aa615442e183550946155c28b869f04160f8ca2183a103cd0f8e25189850aa615442e1866700060f845fd8e3f08ba28dcaaa83e31cfe3bf46ec8139002509ae4c2826a8a2f17e435385e704fa097c4c2826b190a0dc49c0850b074d09ae2a985510b860d542898b16828b12e42f38693028a1c3434c85ef2262128c35385510aae09aca3293cd063619ac28b9595130a383a28bc3c504d705142a086990bde44c42f394a907a6154c2a885c306aa1a4c38684a30bf21a9c1358e710636156c658837907522de2135c1450a82) (q (ReplayFast.packedGroup 6 0xd9c68186af06d21b3cb9a8cff0dba4d6ca6f8cf10a3233ec2d686872d5d12666fc8d070bb232bc11e83a486d3340c6fc8d070c8a32d21b3c3670c1a181c30a8cfd1a0235145b343679bf2341c1b3800d1a010d9e616836716ce33c42ec8caf070237e468383690dbe1b7424c8d0286d31764657823b0c2a37e4683838110ae32f428c8cfb0292108471786870c410d9e6fc8d070c8a17646578c2d05b60e0437b836914be2f4c1b383b11af21d3c3eb8c790902166c3fd934319e24ffc9e18cff19f61b7465e4369985a340c1b48df91a0e176465783810dbe1b7424cc49918f10da66788c2d083237e468385d9195e0b6c1c08857197a146467d814906d24e543ec936909be1a1c38186218bb232bc6fc8d072f020e922eccdf9075a341a1b6c3870ba608ec43a836d26d25ee22e7c2db04765e9a24cccff07660d34bea8bd2810f1c1404380c2874b0ecc5e943a1904a225a191c54b0de6126c21085cf29c10b5e1d981e684c308f436b81f12fb1079e53f8a5903ce2a0429783b114ee048c9ad8a851ad610240968a7d0a520b5a0f3c1e7076229620f3ca7f0a3e29e40a4849b29b229f453b84210db6308a0aac2cd10be580c55040ada6ea230a002c5132556543435e870f06f61c2c3018629000a102c1d085eb12362a0c13081e702a602b40aa8323171e33546c38d7b189204f468e43238a264aaca8686bd0e1e0dec38586030c52001420583a10bd6246c541826103ce054c05681550c621c9c66883a51ab105560aa849906462d843938b6489331e5c65b432382a613ec049813f1ea902b6b0c8db71c3a02b4a2d886482ab055424c84fb0645126624c8c331a4e188468b44998c621c9c4828d0282ab05545b896e916d9055627d815502822e145a38ba909361b346ed41558e4e05545c041e782a612640f38b6b174a2dfc5af84fb02a9079e09f85d9184a32cc66b84fb012607148ab8f5503ce008c05545d9873608ec3ed90bf0c42364c2ec8d5e8fb7317c61e85d92559188611d81c505b657e485f4499999e34245c48c43093235da130c00d07620e6c0ed8621199e2e2462182611aed188609f87db0c422dac4878b7e8fb7331c4878cb28c431bc411d88330fae1f543ec879b26d21f6c6808d130c4230ba3edc23b1ba6024c6af8263187900169558a83000a5a6c0068afb15e20e6c582849b0a921ac420583b1158e2acc28f884c800b239c28986bd0e1617ac387837b2a1a4aac541800511460e6c318840b07422b2448d87db15f9228e00285130d7a1c2c314870f25562a0c2058727114629b4582971b158d246e35e85132eb5001647385130d7a1c2c2f5870f06f6543458e8adb08160e84552891b2bde129435d87bf0009246e5668af713a62c0424d841d1bc25b3c56648e789462bdc3668b1c916f4af42f584a509de1efc07d891b02b1225649e88ee908306040bc967c8eb3147c5f347499c021c364c28c588d3f0e1c0a08e448ccf1c3467b45f18be242247da819720d517c62f88fc5031241da2f8c19103163eca28ad6cf159a04fc66a44119bce0a9a11fc06d076208fa14ccc8d130a2104290423f847e14fc299806d0dfa141c28884b7097212bc711841105320cf45ba86931cf910462158299ab920a6211fc53f0a6601b427b85070a2212dc25783a9082208fc34f964b0be20cf2208c15308560ebcab4823e80db01b408a84f70a0e0eb44c284110dfa133c2bd87291ae61864655441199ea076a14cc4cf18961454290420788ae0f4a036c1150a7e14cc09584f70a0e144425a84b902a62614036842b057a4842036c15302560f2c215806d07aa0a64057935b001a0ecc58681db15f62a1c2088ac680db04ac1e5842b077e273454689b305324d6c00683b301820e6c037806d040e24ec4cd86e92d02239c51a88b685331bf42678515131904562998895075a141c29f84f70a2212e425782d30cea04543ac83ad0796084c39186670d260a643a44115ac563214ad28393086e1ccc3718a750eb604523acc3ad0dda0f2c109869318961d6244ac5070a7e14cc27b851102a60b4c44a812b08560ef49ad8ccd1a4b01bc060489587662e7434f823f82a61a4c625823e8a43148444a4d118a3e14a469d4cf59ade2c6430c8d828d2734dc34985251a6d33ce30a861316d10a3e05c87a30ff64f0c32e828e97171b3ca2748418a3e37ca3a5cd291082348a043c0870c01194ea2a8239252d13762a5863b0e950c8e191865309b90e96482890717160e94622405780ae2b2a65ac7291a01019636b8064993f0b34bce4c9384364e241ab448d8a561232349c52d0d2524f6ae2842a854b24f45804299853230d2150d2a3054a0a82646c9851bd132161b883d29723152c11e91d48007000c5c843fb80060fea32fc0030cbd1b4600186d08893000c2244c158006396a217c003085d304e0018e2897f7000c96a43d780060f5a19ec00306790a5e001829697db000c6884ba180065c72183c003060d269600189a4973f000cb6a4b7980065312133c00304cd0a8600182a0889f000c227444d80061132125c00304952ce60019482812f000c04b4aa180062e8254dc0032d25022600180889513000c97b4a5f800658b252dc00326091cce0018732946f000cad94a2b80065242196c0030659283e00194fa9413000ca6144598006116207ec00301f9) (ReplayFast.packedGroup 6 0xa4616e850f25220a44b57849b1a610a4628c851f26b635920efc32b07620f2403683b307620eb41e492110e0e077a103c6db0921077e09581530239071e0de803b07660aa416681c7070a1c1c0a482dd040e08f492087d70fb21e8c9b493ef09b22dca0e3c2d10c8a00ec0a481bd06560f041d883c90dee4e943ea880d03be14642e984f90e72071c1d24251a28e3fac0c6812b219d081e0a48b27129a2ca459784210db6126c3578c22838f18741d041bd86560ec400682d303b504569f78421102a1e7a056c1490a461084bd9403b878a0f041d983b1075a0f24004803b18e631c4ad3872918e900ee322803b18ea1bd4b89868f226100ee1668c73176e2d2411c8c690c8a0aa430a8c670c8202e429493ef0f421e9401d934710920e2c60780ad0446263c1fe88452f7611f42cd8c6d09025cba01dc12b176e0aa49088c67169e02e42978df10d2231aa004c32b078a0f041d983b1075a0f240de803b059a071c4c78223015a1b749ad9211059a0aa408a852f0012054c234811d0e0e09441a68cc9040e048c7184251975a307cbf58c1c84471b7432286f72d5616641ed840304a2197a103cbcb16c2330466882390c2a1a420e3c3c9075a0ecc1e081bd0076081c38e83b10af24b6436c832b197a00241118bcb1992071c6608cd1024602e40764223878a0f041118bc1177e2f0c091873b124e1ba4383911084470aa40f886290dd20a449ff80b9107632e465d88110e71081e01d81bd06560f041d883c90dee077e08a854702560a5c0e2ca450e0e2d3a01dc1bd078a0f041d983b1075a00ec96c898f036e07141cd81f10552484465f80b905221ba480a41c58e5207c41549211198202e40e290170a7e1c1c80e41b797961ca45e4400999361bdc11f812d024e1db40048a0880770f241d883c1078a00eca3896ab2ece00ac201403b87920eb41d883b307820f140ef864926b648440db803b2ece0a540158023004e208410380032ead00ee36e864900764d6a0dbd61b0dba19249ad8563036e00ee2cc812b040e14bc01d8402836f1b749ad86f72ece06dc0158023004e1aac410820709d25d5a103c469001a245461241df8dba192436280ad2d561664b0d81df04461894103422383be0c4c64d86dd015a5aac32485992c3608c4362935b24222234afd82070c4615940068bc9196614bc2018cbf0076145a103cc870aed077e05696ab0dba19242cc961b04621b149ad92110dee077c2b3856d05aa2234afd800d179214bc5bc94ff197e2a6c28b8cb2815b088c05641bd875a06f436e898f0d8e1a3c1e283c107660f2410382cd0dea2d8c6758bcd199608e40f8863b024616b43d093bf268e0ca4374857e840f0eb40de86dd131e0ec496c871d078a0f041d983c9145a0b2c96485c3040e2ccc1638cd6840f266c103850285970aa46758bcd19ce17342d280af05210b1e2d2859d19b107160f882910cae406a0deca2d07820eb40de95a719d506f61e483ad07660f041e281c5131e0ec431095a726b648441b7852f19a60b1c614834d08d25d5c01d81bc858f192430582cb058e298c46187af0b31182e67382a916c6182c11c8ccb0246330c05c8ddd0d2118861d683c1038a263c9ad86210a5e334c1d683b307820dbc1668b6304720aa46658739101e1e8c9f78cc28c431924898971286df569c5e641c587820ecc1d681c5179a2f2c9648bc50b3e5a6c5e18bc10e762efa0e2c3b10af24b641e083ad07920aa40f8862119d64b2466c866506de0b3430d86bd16c2498c61381c523210dbe2bc85c316660dba35eccd9059a186c5b09263184e0714878818d201919961d992108c530f141e491a107a2115c314462183e20ec42bc92d9078a0f041d683c9055217340578457052218843748629a1f6061c8ad46218dd246822e6c63b03e215e415483d1069a1ba49ff836f107a1cf42d68239243e0b343328b63286e2cd21e8d1a1202a063487d436f83e20dba195c3ad0656007a1b7c291234e0634881432b878a0f041d983b107920f44195836f12f25e3c0338069256e0b521b7c97507020e1449688cf193e1ca44b6432ba8320aa41958381070a0e1c0f3823d06de28844a288f3193e0e6c90f85cd281e28421b7c32b05521884166836e8c4308f447597f703e218ec2d687a10dd25aea1b7c06700d20b5490f836f0e5225021b7c23d009e503c3948a1d141a07c42cf8757234e0624b98432b80ce01a4310832b06de2492310c06700d228941b7c6bd0dea511c16a432b847a0b7436c81f10c7616b43d0879f277e4a7c1959241009e012c1b781931ff10f46a0c83c507820ecc1d883c9055218a436b8e7307a2188449043d1a832012c0268621122e2d3c2a5852f121a0f4448846d780d24b242e386d70e0a1ba4385470594221c14510470b8096013472c47058a1e167c49046d7809e013492c912306424872314c3b105520ecc480804d07920f040258b4f0a5e256494889608c4308f4a0c850f17c61f5c3d193ef138d17663768e028b5b27cc1e943238dae0c8a26fc23d259a4b4c96244998b7a221ca8795e0874b0e9468083691a0e1c9c68143a586ce2a0c682436986ce34141d68d03195e4adc9558a8314622d9c67e8d01126e30b21b3c5d9195e0d9c1c38ad086cf37e468383a50bb232bc6fc8d07076231e416e8499269e1f549df87d72686)))) (q (q (ReplayFast.packedGroup 6 0x277c00383fe83c30eb40e1804b00360064026814f0855070e322941900d20cac2a28e4a8327013c025804d032502463228600803b02449a88091003a0ea44bc83ab124a0eb452b821313ae55b416686c3282e22049a181bf144a4ffc2cd9764837f006c00c86d70c861b9452d81512cf1007604883ad01220ea452b80910756249452486c90c7e23dc028804f003a01a40df97630dae5eb42cd8a1503c627b434e86b12fb6220443f93d1105a51044a48393062a0d2c37541bf92f223dc4928a2528be275a048c1bf040a013c00d8019009601a4541899d1492249404888f7059a053c09e81c3077a161451281e1129253a450a85c70b3e112c8b541e19492295c364820506fe0b6cb8f89d68387506432283b1144a1d3c4bc859b2e6102465418651037e2494048820500ce006412992df133a0e0c11e801b009601340a7813d098e1f5c3d189d701724fbc7f58f0b04b20f0c7f18fe106220acc7d9410f840a019c00c825325be013c02580932d1e3c2c1448f4a81230814033801904a64b7c4ce83831116014400d801d00960134034811b074e25240f082db029e0f5422a9155027a068c8bc818303863d447f591750a8614dc087809104b202e45cd8db1180106fe1d98367075e0da40df801e86d323ec1b488ce837f081400d8019029e019c1b392df075e0ecc00e8069037e295c30d813d0236253c0f0836312b6024c35e41bf80960b0c0278647054e17b41d7932f12f226740df8a48832743747fc819322810da646981bf11e50d9e12182bb0c8e504214ad41909420a5451289d713da1a445814295a8321bd44d7836711b2268c1b489090c2a0a5237ac61309f21c0438286f51216270444d881919c51bd62a584f90c261bc431c8ddf0dea5cac4ae47058de2012c02689c713ba259448b81230c8202e46ee8dde8e031c1438088eb0472245a382c90b0472236a380c4f90dea08e446e892711e51bd627c890d124e2482250c9ff13ea23844e189a719e6258448886ed09411b5e028804f0dad0da61b4812312ad1b5e2de97628d7b54344df46918d222492356c7071fa51a4651281f112f1199e05c805100962172235c46b2d6919964e780690e46276419594191999104632384108b1f0ff450e4205840a0014460458580a2013c321961e86e70144025804d0b1d081610288c70e4622f2102c3730dfa006c00c83b1113a0ecc0f3803b075a053c4509419116607c445c86450dee019c027804d2826229c55082610246223c79b90f9219208142c243738e5222f2083c10706e6053a18cc31912a5192629689851bd518a68008191031e3f52310cdeb1aa9097e35486a11cca0d6c183825e8c175a0450c818f030e45c22c2c2dd2fee1614a0545f1955e13e455445e98a5e13c427785f30d36537a035c52900d515ae319841b090611ea229c56b0d550c8e11e832285cb0b9463085e9265d0b962298c450e6e309c172852f07660ec49ad8bb1182e315416e8c390d0630fa172cc390e6e309c6318c3f2de622043d1934305ca30c42f89527091e2ec411e93ef0552504c33986431c4917c64c28c6285cb26143098737184e5bcc43e929f08a6311437c82e50a92152cb688c4f18aa0e1432185bd0e9e2d0a172c41b0e6e309cb79887f277e220431e972905ca2d0c5d882cd14be191c5ce83af0e8a305c64b97788a3b0b7436a8c0288a730fc2298c630a3a1b4c2f88c3125264da44419795187117c62f8845318c6261439b8c272a4e2ec40a487468be3114c63186d30a3a261424d8737184e13e438386ff0e0630c4a938bb118725154210888110fa0b9434496e488a74db42f88737184e4d94103c14909360b74103870108a517c62918c388bbb1de40d045cda39e40fc0c691288b77048c14d45ada242061c8e245a3939222522cec42b2b8a17c22c5d15122f605c40ba90771eae5714a3d842a8b0b166c6fb457f8c762e422bbc5dd29ed15b664d95cf024d159656981491575158e2c284088a2f346c2c58e0c8a1f05f4a4095dc85370a6c7ee44918e421a4a1edc647104a0afc338438b835601c2167c495059d0dbe08e83712cd90c4e28f836685ab191401d941285a32adc58f8af515d21d9c58842cb93b630d2163c9f5138e245c4f2898e852f410c897819323050a5611c875084a34cc403841bda23a328488f403b801a0ec409583b3242206f40e3803b06560f041d683c902a610ac299811d000a5a7412882d3162e36046028d4d02f227920efc123171506f60e3803b037a0b7419583b30a5e5a6c9ad800d05a6077a148cb450ccd077e6b68d9d180a1a0c6a641c7801a0ec409581c7037a00ec1e083b307620eb41e4829126b64b649088b4f070e48440ef42918a5e071a111c0b90cfd077e16e81e7047a077c99a852f0b45077e15487d70faa1e8c9df93ef15ba2b943e282cd04462b8a0e3c03b038e077c1c2838705220e1c2dd8afa85230b3453341df838e06f401d83b307620eb415481df059a0a443eb87d50f464d0c9df8295047a143c9f78d391a56325c111429585ba2fc45f286cf02464fac19281eb0dd2088c3f08be085234fcc5f18b2a83bf077c3cf929f17c62fd43948bf083bf077c5f7823d27de34ea0efc72917e2507469e41c7807606f41d982a90292071c0ef93a50fb24da4006814907361b3c357829117ce1d6424d8b410d59) (ReplayFast.packedGroup 6 0x2ef4366841b0a520ff431c8009090211e43fc880d099900265e584e10c362f343918bcf0c8a0ec45db80090ce1071e2708bcb0c4e071c5e644e1975a2f2c270850b0a5e2f3c29a8bad09c2142c2978bcf0e462f2a285c50b177d14d63938bcd15062f22285cbc30a322f04210853103ce04fca7b8817277e2f045e583b103be2eda270c4e1178214a45df44e1975a00145e6850b178613845de8c7d0d362f2c0db8723197a2f3a270c005179a2f2c2708bad07622edc16c8bcb069a2f040028bcd02461b3419287bd270e5f040f3450b8dda2f2c3598bc10936142c5de84f9251e1c8c40b8bcf07624d6c5db93fd131d142e5e581c7836e138432281c7282513863918bce821f053408744c786fe4b92250c26908b105960b291c4891728ac449447f85be1b14ae28a3706764c2a1aec35d03b222c2235c0b90c7614ac1fe884508fa11fc2cd84810bc24fd4339436f8c860dbc0378372889719042e243df817214c4b218fdc87b7049472543b7800a2b62083c7df00c5001e396814d2a06001c0834251800e09421c5c00707150e8600383da80db001c0364397800e25ea1b9c007074108fe003823e8407001c101436f800e37d21b6c0070cc1028600380a086bf001c1af42bf800e0afa146c00705190da600383de86cf001c2ac42f1800e1d72169c0070af90b1e00385a08023001c00842bd800e1d6a054c00701510ace0038674852b001c41b424d800e20c2102c00726910786003824c837f001c41741b3800e20aa0a0c007104d04960038824821f001c40f410b800e1c4a038c007100901a600384e080cf001c15e4051800e1fca027c00705a5013600387d08097001c3e7402d800e1f1a00fc007005900760038070803705041b64007800a001c00f401987fe0dc45cc40078096007400d8019283214bc0a88373001a001c4f0858f1395012e29d801c803f001c4c581bf1481007600e92cf00360064025804d02a210ac0d1810f00a2006400e804d0096006c0a8842b0a821514a86810b17f2007c0279183230e3fd40df846f13b1013e1028051009604fc0b390b91385007e102806700d20074026804b085615142a081252d8654340038051009e006c08d84bd073e4a9cb3c96670b96007c2ca813d231e45ec1c38c94824b118425e88ec803b0814033801b0032029c0d981250a8a150400e815103c2042c47684bd1425078600e81250346043ea0c83b3075a0b1c003800d021d0076092854100360064ae1814f075a04942a285410366006400d814f111200740dfc007130a262c51c412580360064026804b0856053c1b2800700ce014424b8125076e00344f089cb19ca16ec4b64125800e019c24b804d009610aca0081b30032029c0df84b9097a22dc00e8125142506fe102801b00320134025842b029e0d94a008067014e001c5cb81bf0a16262c67241b39372001c4da8727001a26fa087c9e1123a199c4e5401d809601441028a5713b213fc18c4007821e14ec087820507860f24003801d00a2012c2a28541072e199418c84ff09fa1c1c0d989bf259e280a0d9c04f009614b43918d631241064e04b930a821f006400d810f02a2064c0f084f7257a078421381b283c3064c087804b009a29140e1c4e7251106fe102801b0032053c1b888d68327043c27184e90326081400d810f0032053c003801d009601341b7838f071a070c17288f30e660ea410986c30dc606fcab64193832600740f08723139d078600e819303c21c8c4f441e18036043c00c814f00ce138c27584e90366119424586f92f4a1134321800703c2092e39983a90dc507860c986d3040a006c0878019029e019c27184eb009606cc232848b0df25e94226864307c2092c09d811b0386248451080b92be20ff40b98da88387007439181928367081400e84ff0366064e087800700ce0144027801b0032012c03481930c3a123c4ec814f2802142421389ef2db2092cb61892914b602e43218a2907fa40641d497e48327043c00d8019029e0ea40338007040a043ca00801b0032053c00e89bf09fe029c025804d03860dc447d838f169e138cb36410f800e007410280670032012c0268193021e078405389bf038613fc47d811d0126141c501813f05e107860338007021e064c00c81e125be0a54159832baa4e5e82159c2050a22277a14aca5112fa012c026806906c6253c1a6846883c301a4003819306ce0ef4b3c8395059a4df2087c193021e00743918974821f043c3968205003a012c026810f0a0e047427f81b38e4626e2087c04b009a043c0d98511023906ce00e86fd0e4606ca087c01d040a012c026810f023a13fc27e89a6821f00740c9804b009a006403380a70386078421587230a6a043c4dc41e1803a1c8c47941c3800e0d9c10983bc821f1b5428c810f072e2482087c205003a0e3ca2a823911021e6c087813f13f5064e1d481c3003e012c026842b0a320784102813d03260dcc1bd8585000e007437683af0782244c3918929145208f4be882890fae3f84299853912d20474332870308d507861028585000e00745288a210c6e21f494f83af109e24820e1c007003a070c4cc87231341070e102804b009a0e1c72a4193809e012c0268193219206347f2400787660ec400c82050036078429781510c8a506400e86fd00ce01a40e1832b2826029c66682950a6a)) (q (ReplayFast.packedGroup 6 0x44c6f8875f01ba53f43c7801d050a082c0fa958d1d32105c4748ee080bb004c76684bd1c2a00cc76a80551c620114029810b28f6082c6f880cd190e3b4420787f10201004e009854d0a920fa40388ed5020a39b4075801d0416018470a8415081a03c47708ed10f22080c9b992dd1d7e0174743410580e2018c76a4071802615342a489f680c3004c2a6854900c22d6c7704061802615342a483e90a9e15240308413081a3b5476880711d56018c73680f101d61e4400e937325ba3a1c0e581c905de094c12c80a51b8d018e02a8e31030e063401bce512c2637c2009c03700aa38c43f587e30f2a004c736806300c2104c20a8ed51dc2045c70a810501c204de0c68df0822f015471880450a9e15340798287031a01cc1418df0820b0154718854f0a960b1c4748ebf162a3a62031c0131cda1fb401b8062820315342a5846f0801018e02a8e31008a014c0c3818d1ca237c422b8eab01aa018c10d820f043a085475f8e991dc23a1c0d7833105464822078c0551c62152c2098415081a3b547708ed101d623a410193731d323afc5708e8680271fb43b487e3006e015471880450a9e15340098e1501e6523c14380f11ca204046e380752bea37c2080c0130fda1da402a8e311c2a523c2a680370fc601142a780f3050e03c47289723086251ec6f8854d0a9214ec2a28edd1daa033423840f19c2a058c03c859e80271f8c01b80551c6201142a7854d002603c407d82870b423942009c0370fd61e2c08d81011ca204146e380551c620114029854d0a8a3b541c5820b00250416177854f0a92038caf6972304a6073474381d903a61ebc05041018fc6015471880450a9e153407b810081f31e041ac40f580f6246202ac055025501de25e8e1480bb153c2a482f7039501566d78055097612c419e405586663b34082807700ba39b402a8e15063e153c2a58ebf01ea03e436084b71db205cc08b8e9903ee1e443b094af045d045e18f831d12863a1a07ccecd020a03d402a831f1b5e153c2a584c3026e15342a487910fca27dc29f8ed481eb36bc108821f042e3a647708e87067e0d1c229407780ba39b402a8e15063e014c6d7854f0a9a152c2a482ef0d8a50ec19b8b391d3212bc76c8173022e1d7c3b2878f0fd207dc03083e880bb36bc23f80551c2a0c7c0298daf0a9e152407c8ee105a63aac07a87ed00ba3b3425d84b100ee2ce47438e491d7e0bdc0e5976d260103d602a80f51c2903e607c80551c2a06c4766805d0fda03d63b480f5045f514472840f580a603d408981670a823b620d8c31f1b5e153c2a584bb09622ce475f821f026f07dc74c833f068e1aaa07cc0551c2a014c3c887610fca017476684b51db2514472880f52c1d01de169961103d208b401581b1021626acad4405d8a9a15244fb85451da9015602e80551d7e36bc108807680bb555c18f8daf0a9e152c02e878f03ee01de74c834707ad017602a82ef1d7e0c7c0298c8080ab36bc02e40539b5e014c7368135027204c470a8ebf1c62015402ec32f0676025a02ac0531cda04c4718813519363852029c05f00ba15342a480f900a604b4718812f0266385475f858f0f1a1fb419c405381f2014c75f81370266015470a40539ca2014c03b8e14820316841434077825e38c407c812a80a703e40298055993638c2029c05500a6017c02e854f0a9a152407b822f02021e143c682870fda01e403b8df11b8e572421883e7061d08be2d3883f01f2017c02e854b0a92569477083630b6e08bca1f45a780be15342a487e506730fa4187c4bd1d9904062a7854905de0c3c08040f9863e0154029805d0a9e15342a580f91c6204bc0998e151d7e0ce474c81f70f224b742c78e5101ee1cc42d0c07900ee167e6f8947b1b8d163e2a785490f7e4b9c2c7433981f238c40998ebf025e38546d7833907ad163e177810183963a1a07cc31f00aa014c02e854f0a9a152c2c78df1025203c408080f91ca2385403c81370e623afc3c8833703ee3a622c7c0dd2ba204a22c2c6310c663552174c6e105d21aaa035c651000a01ac267457d8a5a14a457b406b800a16142be806b0b1e2c6c2978afd15e6338c40c87fb27860b5a2c7c2d70e5201ac28c80050b0a02e42b587f726ce4a7c2978aff015a201a035c0050b0a106c319857d07620ecc9ad81e700d62c3c55a8af303e203a634181230a520ff4074406b8e522c440358af48b0b23e42a1457d890623e42418543800a2ba229ac22d071510fe2a18af1000a2bd429a8af7157e15f421f8af28afb14d457b854315e219140028af50dee2afc1bd86a7070a299416792a9049a05540ec838a887f0b5c1d88aad0c8a0b7411e8be30fae1f543fd9343277e5cd457786dd26b632f456e803b0a322bb49e194130a6e169c21f83a48a6b14d45788a8315ea1c8c57945438a8615660028af48a871c940068af68a6f108429181492f021a1c33c86810d125a9a29ac72715e50aee15d82432e0d142e2478c1928251386007958a83e7147cbdb40b383e61e5405941c7aeb2151ca028ca711dd06de662926e8013138400481b714622f32004c1c7177a13845e08bcb0c362f3435780090c3e2c9429a8bc30a3e142ca0a453580122f2c270861b179a1c8c5e785072ce1142e1c781e680132efc004836f131d00265e084e11796186c5e68723179e0ec45db8123038e) (q (ReplayFast.packedGroup 6 0x922063c28921fd018e1e39723222e042c315810d223e442ca7885fb018e018c87f82270f4e5d9489d86591961031e08685fb223e0bd48858fdb0196094c0a286e9227614ec2a2822d227244ccb768bae8133031c7a083c9221603ec1e380dd0131031e29d805c81330f0c88f91171fb6031c2a291330436096c73487a9276a3f6c04c822b897a449a094d12707b244b206ec0dd0a3502c632486210a5235d2030c3c304d614ec002845b098202c439085f3257a0aac03040b184d6151429d83c9000a08ac09492cf2512570c3519723178e514405882630c9209bc0de8199206a24bc789426f874a14a467c4263942636fc935865d1c7d08ae13585450a760f24002845b098219cc5dc8de7257a01840a981ab003a0f1c1d4822d0d8656f423086931426239470f8b4b166e0d345b641298982116c002826b00c258ac29d81530a8a0f240948461149a599c13180e3108e042cade8a170456542411683ab075216041cd81db1b6a0e6c3a4822f18ba35b46a685f91b3908be39193fa82535c8c05d8a1301370f8c3a540618a8a14ec1e480610df60de42f685f51bce29341238721173e02c407540618a8a14ec04d81ab003a0f2429d854503561a4c476812900c2592ca09945a80c3036c030917a825351ec1e485e50bea17ccb338bf301e20094010960323a2100c094822b045a165c1a4816d0ce6040c48a8c37187a08bc629409b90ae0034390809b271e034cb33917b22f245dc8ba846d056109ae22d84c10d8a130c35081ab003a0d841e1819284c74b3cb338490846b14ac1d2422f87fa14a414b421f808a280210ec53f09d9082e11f854683eb07d4292852b16f507d65c7851f170902cea868a71016629b43948a6e816702cc16a8a72816707d40598a6c84071c8c53741f5950629bc3918a708167543405941e983d207d4223872d2db658340fbd5eb00de142a0fad50d03d2212c26741e983ea2bf40f4872915f507a60f481f5aa1a2bfa0f4c2d50549074e1d48ab8839f5e4c0f34115800a2a8c08a8aa50e460b9208ac115001a2a7a08ac645022a2a640e78a931512142448f41cf800a2a8c30986ed07622a3c08a8a99197a1b741d983ad153a079c548854b03e208f4a158a94822b2a5454b851f0c8a10841d983ad03ce045454841cd95b201ac58b41158a6e180c11e8149093607ccb878114839706ac1e4836d0ce507265fe85308363208c3db94410dd20e8a089c23b02261cfc1314169a2ce19748c241638d8a0cb4a1d40f7a69e4d4c1b582db027a2a3a079c0f301ed04de2b78cda82631bdc60a41178142337a087c81b1741012e025810e803713f400d411386fa173a088c6fb1c0d04162598c12820312cc2aa40fd8c8a1d3a06bc0d7039d03de5538ab7070a2972079c0f3070e5e32079cb49071e31d2078cb4528b603ae22a861081b732c461589850e4e0b941bf8cea819f05ec26740bb85321a62030c51500c200fa059c72514e102c69c5856f0e4e1c941728389174d0286050838707062e8a050cb5f071e339a04ec51107e2135c31195050281021e5608523157901e60148e5d1bfe01e40c48e7880f337fc29d81971e0101de07e80a080c31c940694029a8f601e47aa80772b8a435c014809d22ba02c48b380d1041e0f1c1e1916f22f204cc190825b00c2455c04382af0f560e2c3e5822d06ae1ba48c640b1879200a204ec3c901ba571486b80451eaa00c42a288e9013a04cc1e3916e813b46148b3918d0176021e1429458805301e403b95c521ae3d548a789df00520bbc188830d22ae45bc04382a304020c7c9519185042e033c098804500621f9c2078417230246341518516810f01e403b89df00520c348b7831122ae0bbc7aa95c522ba06b486b8321042e453c0678131008a02c48c28087081e104c8c08c8722fd021e059867d050a48448b3402980ee553403b811b00f20a0c8c280291eaa01dc25e917f082610f420191812ba61f943ff88bb1232459a03cc07913be0efc03c8c4d13be01dc04385eb01b6027425984f30d2614c443340db80f201dcae280b18a720972043c079189a277c03b82a1010e02762a3871d060d021e03c8c4d0542151c03c8c4d054201e470980791b820a7470c8077189a571404e84b30a6213cc32e85f31772021c15180b10642179a03cc079078651641d9853b0d263eb40b4926e81a704fc09e8cce819b04f446a40b19b76469204ecf4102ba43aa047c57514aa02c203cc0dd12ce1aea03bc3ff00ee0f0c3088bbb02d23cb203bd0751eaa01ce086808f02f618441e183fe80e30c7c091812b21ad018e142828929fa3f6a030c211035a0bcc429976d06a5017607195c080ab09bc029c5672f8900de1b08d49062900ae01583ee8027004c02a8e3100c639b429e8edd0332065401b401380263b3402984b51db1014e038806108ae3aac0098ecd00e601dc02e8e6d1b8e05dc76a844101ae004c76680551c62014c11a877d0f024ed43b087ef167e0274088826b04a63a1c17781e91dc101ce030807101b60b02038c0551c62017409b8e6c80c3017473680551c62061c728405d80263b3403b80131d9a12d476c805d1ca20154718804500a6153c0b380f70066153427080791be201ccb7f405d80c201746e3406180263b3425a8ed900aa38c425e8e1501e63b5402280530a9e152c069817d0a1e) (ReplayFast.packedGroup 6 0x36aa124c5eb0be62ee4bbb83730a8a08cc9d541f3827635aa004c3b30011065e16e849b258607cc24d9724832b06540cb8fda846b1164653422b8052401a10fd5c5287a04aa102c20506be4b6a102c5bd02ea0c720f2cba90e4a2e9a0f1c6c506021aaa0eec0d322f5074609d92c4836f063c79941b3817232fa0d7cad300d62bea0c9c1af0442227cb8681e2830313f44d6416d80de064c464402b82ca013c33982e10d8a00ac259819300de05b49758ccc82db0b840b2804f1bce0de40b683ab25c105b61708165009e19cc0158193097203bc2a382e102ca379c1bc807d0df6025c25e8673177214c4bd28181049e05b430f8406832700741638e6a83031624204417da0ca06347e1402b82ca013c6f383ad05c219cc464801d06360de40be853300561294298402b85c2232418d86c50496130c1b782bd0056524a0bec3ab17721bec9448547095e1444970935d049603bc321842e82eb0d8400e416582ca04920b6c119097a0da20b2c2e10a8a00da02bc0571591058e201840909564d6c34940bf8bfe17ac1d082bf00de5ddc05f88e916b905360ee850a8297303405c8d54828b3fcc0cc90d68253310c2918c36822306dc859817d1f39042e2f28c90819f251c4a5817b1c81026690191f505f24952025d09f212e0a247e14039878e022c0718247009658d401c85d12b7a18ac312802500420de41f9811b0a821302025c3a90116091c37d80ff009659e41bc83ad0a8a150434b869d081619cc5fd80cf020602640b640cf8816133a025c08b01c60eb402580810d25012e045972301fe5d9407185411a7e53c42a283a907564dd41d6947b025a16040ed80c9003a0ea40ed81d10096032c2018123019d03fe116810a819f0a6c04a40cb95e2355c27e8d6c819344e4910832124c9030e620852b18c9023e03781e4811709e4045808f03b20e2c1e9408f848e023c34e83790f7e030a063c2350626343a061c247011e1a741bc808b07a626aca7685410d361a3c69f87b4812b1884048c9851aa5023e04a808f048e024204ac08b0df60b840c940918df61efc1bc869717f5023e1d4827929da2ed4123970301161cd418e85930122170c1d68111012a030c22e808f075634d409694fd130a2fac1c692572222066481440c39f2a496406790ac812b0eac04587350222091cb8183ad099e025404cc91518be261462e409581161cd413c94ed176a091cb81831d0b260eb4088809508ba1ba471c409581161cd413c94ed176a091cb81831d0b2602442e183ad022202541728727131102563a480951f3e42d4452817d24da14fc938409585ea29ec4a390a31e6253f429f81810799024604583d2811f27e4aa4839a81170eb413c94ed178e0444123970306060de497383c7251202ec16584ce80eb29144208b4e80d359fc4aa8fb1031e1542031d667040900c637b80908023162c2ce815b02c90006045800100220f241e290eb13a203fa008c001009a0dd488f801101863d042b983c5062a1efa008cfdb000200c416682b9075a079ca7880b915d22b943928aea8003004400080948023000488580c900e900061d4801120ca0004885804d06ee3f6c88f806921d6018c7a0827929da2ed40bd96f9018d01a68328fdb223e274408a82f921ea0eac063401180021efc0264001a2163f6c026814d029600440348099000243ac19a892b025101a6026814d0296004434d910b1fb638f439a8163086e0eac1e3937521d643fc4e8828903cd0006026809921d63f6c1d580690002023c9714069a23e442c7a0827902ea16a49ba90fe80030eb4026809921d60a7c000892b25de58dc0d284ce800301347ed910b075a0264875800125de526c03492bc800301340a6814b00220bbc0658377036600e413a8001257904a619a911704a60bbc1248010818705ec0ba9065013243aa045c04d029a0eac0614031879201340a5911f06ea0ddc22b803b078a0ea41d5821f148a445c04580ff006243d418a82f3022900c61e490eb1256445cb068f4100624dd487f82110f7e1afc26783c921d638f432f8a0f2276287c89940ffa22e447c832873505ea0452064d11f04ae096c87a8f41299e3f6c1d583a9018f079c9ba80c6812b0134885911f00ea096c7a095ed21d6095c87a89d1011f4b9c6424075809a05341b2910b1fb6447c03a90eb019204e409a892b012a41940ba84bd097e4b9c7a0808f295a57acb268447294e0dbcb7140c9a23e3f6c8858365009a053403a90eb043e03fc1a580c9012b43ac7ed819107520eac1d68a5d03ce29cc144828b0daa0ca49e092c680eb032c04c901f20ca3d040bd80750b52025487f87550fba0e4417782f92a1e43d207fc04d029a447c88b80ff0132407c83287351e820bd40bd811481ff321402640c9a23e27440ba92e71e8243d4b318035042a44cc32e9551082608aa034d10b06ee01a403e80fb1fb6032410f8253028a329c89987bf05de1b1400894cb1002000413a90f5006a085432e95512a3e104c094400184a603ec71e82810cde4b9c88b8249107243fc07f80010f55092618f8343260243fc3e687ad01fd0516885837700fa03ec0648e3d0c5626941fd827b25ce445c0a287bf0022092487f83431071092610d825301fe1eac3e58353063e000637185790b0616343c9913b225a000468a414585de1efa06ec0fb1c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x36b404880b11ae614a40588005003619442678dad075633b41c38113029614fc29e83c324dd052e0588005003619442678dad075633b41c383c902960f0c935865d246d052e29d801a822702c400286510036133c6d684fd09fe15ec04d853b259d02d62b0855d0376195c596401b8162001432884cf1b5a181c5258a4f016a14646b9801b05ca28bc1c681ad0af602540a58633034a069c0ad84ff02ee05cc0bc81610136111c6cb8549031233b416d811303ca07e43db934705fe0bf4a2e82170382368c3258c0b047a02e433f8d692abe0d5c090841f0846177a0fcc7d52709062605880050ca2026c2238d9705ca0eac2a480b1000a194404a8dad0dda293c60592e1017206240f284930d1a14343cc841f0b6616c4411893f253106266b9839507525e24655415b8162001405a8dad0c0e1944267801b145e0b941c6814b0a661c240fe83ab03f207440c3818902b63f6cae28fc283fb21ac95f88730162001432880b51b5a181c2678d73003628bc172838d035a15ec04a85330a321bb467695ef069e0b6c42797a70e1a17840ff855b1b4507e605880050ca202541d58c0b017207447f98371206d07469708028835b13f409f923f09b1052e058814b19da001432884cf003602d429985310162001432880951b5a0b941c683ab181602e40b68179045505b697083711ffd052e058801b05ca35cc0028651099e02d428c8dad027a025426f870d03a2131a00dc0b1000a194426780b50a6614646d6801b0af602540a58ced070e04f40b6839f03ca06b4a30870d1ae600146d6885903a31f643bc81d1033506b632880b1000a36b426780b50a66006c2bd8095029633b40b6839f03ca04f46b988590fae1e8ca26870d035a074609183af195506b605880051b5a194426780b50a66006c2bd8095029657bc676816d073e07940d6813d10b21f5c3d1944d0e1a1f549df81a704760e1c1778d731496293c1d78cab02561b6c16e93a9064a08445ff848507ee100c895912d2cc605dc79e41ad899e05e4014811d2b8a342c1ff417989fe1cb404d416d99da04f40028dad070e35cc10f816d13be433c8a3947b1c9d05b60028dad19da0e1c37c86c509d205b41d78cab0246438c88f817713a238d479d416d99da00146d68c0b115e08f442782a92d51052e6b980051b5a0ea41c983ab1956087c0268c0b25c2048c06dc0b90d5a000200dc0b1000a194426780b509a2052c26880b1000a14cc32884cf0a3236b4676815300361a7c1cf81e4816b02c432880b5000a133c6d680db029735cc0028dad1b0e13f430c83a91955036e11f820b251235ac967874528a2026c27f8a44816b19440588005099e36b467683871ae6082c11f80b519560d3c3ea880d0e7215ec6b592cf012a0564653852901f6501205ac651016200146d684cf1ae633b409e8387075e302c31a823d109e1f5c3ec9369016a13f427f857b259e026a05ac6070dda315c26c88510af6106494440b18e4e00343948005016a319406d81d11b1235d40918651012a02c40a58b8b0f821f0c3fd87790ad60684be58d2882971c9c00680050e52052c1d58727001a1ca400280b518ca036c6ba812319de2e2c3de929f270a2c7a05ac0db0e4e0014394800d063e07446c48d75024619440b68cef0a0e04ac37980950b0a02c4267813d03fa02d433f81a10baa178411e8777181a1fec2ad856b0bde192c69440b5873e0014529814b017202d415c95471b3216bc3588549027a048c328884d035a1dd43ea819b274a068c0bc83d3293244ea0d6c49d093e16bc30286b110464efc9a3855f27d61e1c0d6820d03f107f6393872919de048c3678bab2fc208ec3e9867f0faa203426584cd0d0e11cc120416d81b61c9c0028729001a07446c48d75024619441c983ab043e1d240b68bab0a0e02540a580b1009a513409d85dd0f4905b632883991b3216bc170814b2c863f7c0b685ca83a319443938729000a003406d81d119de07f426880bb1aea0e4c17083ab044a1d22122c3c90071089610f812307be35520fec6510e4e1ca4002800d01b63194267813f09a202ec6ba82d90d661bc4367812309362e2c3de93670aee21520e8c0db0e4e1ca4002800d0ca20b740a484d1017635d424d862d10161ce206dc727001a001439481d1195a0ebc39380050e52003467780db1b121944135874883a31c9c00680050e520ea465640db801a1ca43938005195a0ea400687290e4e001465682631b4a07443288507075e052c3a48dcd18ca025425286f919de08f406d8d99088e1b0404d82e9051a06fc09d8519258a536c2b540db847a1c9c0068729000a319416d85850ca2025406d86bb027635d405892c50d9a35a43eb87d50cd21e8c3fd84c504a9036e379800d0e4e0014394865108324ee43eb80da83a31c9c002800d0ca20ebc3a487291b9a319435984a50df21b840fe82e70d561b046cc86050b5e0ea4677823d044a2eac122963b0376164c2af85f310521aec95f81d084c71c9c002800d0e5232b41d7826281b7133c1b28c6501b60b6cbd3426d8b92140a131c005001a19443a48727000a1ca40068d750b4a194404a80b1108a0ff441d884904c509ae1358d54840f09b444641978a3e1b6c37682070dfe065a135c26b0fae2064056426b847a0a3a131c0b90c6a11f412a86570f424d1c422424faf2e) (ReplayFast.packedGroup 6 0x19c208ed5c502390d6631485cc849f134c2d6917a800b00141274073800a01ca02bc00500ad026e002809a8187001406140bb800a02ea065c005019503c600280f086af00144304355800a5f8201fc005007d073600281cc814300140504095800a0252168c00505a1016e002805a85230014148434f800a5e5a09bc005026d0d1e0028e82867f001434c433d800a133a19dc00515150ce60028e3e866f001461d4335800a289a198c00516750cbe002874886530014645431d800a32c208bc005022d011e0028046863700143bf41b5800a06d2158c00505610c4e00297bc861f00141f2430d800a5a72181c00527590c06002938e85ff00149c542fb800a1cba17cc00517650bde0028b1a85e700146b842e9800a2bfa173c00514e10b4e0028ab68597001456542c7800a2c42160c005162d0afe0028cd2857300146ad42af800a3172156c0051b590aae0028d6c8553001465242a5800a3642151c0051a990a7e0028c04853b00146d5429b800a339a14cc0051b010a5e0028d9c852b00141d3428f800a311a145c0051a410a1e0028bdc8507001463f4281800a2dba104c005166106de0028ba28317001458441878412061c0c581b6830f3d0c0c38f56803f0bb400f42758eda122c5cc426fa8d65714a1d426b8afa0d545754265a5be0094201409981321952131c2f10a8d09562478645282608c49bc407f9bce01fc1324241a22600a210bc0050a2a00fc391866a82d7085c723816b1b79085e0b08216844b431c0b58f34842f05dc6dc4079903601e20fbc1f702e638aa106c393005507f64c283c307561a7c67441f9805204720fbcfb502c23eca0f2c00503ca2d5400d8b5114ba013c27f84fd16962d34b6d844703ee1cb20f2c00516aa03cc5ab872316a503ce52e83ad01e600345a840f3800a03cc5a48b550c8a2d4c02786af28262d2c309870910d64afc42783b3164501ae567806b15c906ee81b8199223d06a60228133130502ce0598a60831335fc5d2418395d62c4c1fe8af6830351dc368410f89e213b4256810e82d3006c1cd414b8a8e2ee41698db2826b01bc24b4113937a498492e4107a66e22d205acae715d61c8c2a14091800a2c7a043c0910a66021c05a88570dbe141c1d681530a8204ac50d40b580364d6c586839b07660ec40f38ab303e2482c9c69727245a1ba49264087803614cc048935b0a0e14442898087161a2b5457d8b1707660ec446881e7156602d411e83ad158d02d620e86f126e1021e28985070a6614fc048935b10ae2ff436f83b3075a079c21f851f010e2bfc5578a6705f62be2058c233199a4c9a048c53f0a66141c28984cf0ce602441e38233097212bc25b801d018a274c75d91b1214204d40d487530efa0bbc3b08363291e2ce4886409191ce144c29985070a2202444e983af0752079c0a9843f22d214542b2945510fa4d9c0588723183502c657e92931635024629985070a8204ac1e99381143501ce00d805715f62c5c0cb81da80e34cd499994f68037003400d8725016200146a880b1000a006c3928d71003602c40028651099e14b439286d300e2361409f84210d4a53da038c01b016200140398725012222ac00d86d30162001432884cf0a5a01cc03887250c620d943a092c1120e22040f282e50f4618ac1cf83af287a3024bc580dc81231cb403840738162001432884cf00e2006c3928631195235c442d88810f4601cc09d813f027a36146758509009a02541d58395181251340f24073803602c400286510c621c946548d7110b621f49b3852b012a01ccb3b8d8480e719440588005003618c43928071099e32a46b8885b11061de4091852b034253bc0d281a7012a01cc29c96a5112101ce6548d7110b621fc40693bf024614ac36a84311486291c0958739112213346c2868b07ee11bc284886d064a44cc10881070a0101c605880050ca2026c304801b0e4a133c6b880950906106c0398ceb0a561b4c39280b1000a01c2039c01b0a561b4c39286310dde02c400292c10e821c6c0f2888110fe02bc05c855b277e30246d083af057232a464b92f280e30eac4718c08803702c40028dad0c0e1944267811300e20b9498d886b1026006c0398d86803701c4058801b000a194426781131b5a181c172931b01221efc43987f527a20f1c51783c90a0e025403083e1088a026c22392cf1b2e14f405a40918162044c002865100360f242678dad012215ec0a58ced027a35ac283853d02d1052e1e18294812302c40028651099e044c6d6860700e20b9498d886b102601ce0c0809080e3044c05880050ca2006c0d184cf1b5a181c0a58189195601c46c3813f037633b41c382dd2836060c3ec937b26d21dbc43b81850e1201cc33d85111a86026a0ddc07101620624655814b00360f240028651099e36b41708393075659e4b118c0b078e0794be3856d071e0ab43fe407181620624655814b02260014328801b099e35cc0388ced07260a52038c13d0a0e01c20c4c0b1000a19446d683a919da06241d7870c831302c40028651099e04f46d6838702961b1408986070dda18d4427823d26f64a6c62b85e30d6a10646cb86bb013a361c21a809a8297044c05880050ca2006c0d184cf1b5a052c60594fd012a02e46b994510a52056c0918cab075233b40bcc38728c1056e7ee85331fb5052e05880050ca2)) (q (ReplayFast.packedGroup 6 0x35ca08ec2f3021e068c11f804f041a3824094811d1ab204fc2dc83a52826191429841298b461efc0e3411d9a66068c10682e5009e14bc6b9863d02520e9424794132a4e5e9444c864317d22e046b3945f023904a617997c110d621e4963811d87523222087c11d0252058c299810f1ae604746999527074a05646ac82f309fe184c1618647027a315c2ed8685170208dc30f8003262a453a0b1c10f1ae604746999527074a05646ac86f905e613fc30982c30c8e0eac664813d18ae176c0b18685170202bc11b8a5f0c3e28cc15395a12952089c1c5847482c70bcc27f813d0bb606745c0877302163824670415985e613fc09f85d312de04a61d58cc8823b0bcc5f4811d1a6601eca308cc9025205b411f85a2825351641e19038823b043c2998d7317d234cc03d853128c2332417983a9191237eca0b95f110fe220c09d87b70ef201340cf839507860e4c5c0822b05ca382411c816705b24c9419082fc821f02fc5f482f3075a33240bc8d32817f191437b82f307720eec6648c8905ba50946ac85070a5e59c42f4810f0113022405f410b8216068c1cf82f31a6604746b9848d02522fa4317898482532bcc1798179199259e41d4813b1bf657c208ecd33073e042c10f8af305e60eb41d883b3078e51646648c8917d201ec1c3823d283619047e990290fae0c8468f410b82162bcc08e839f05e608fc0948d73075a0ecc664807b03a20e1c81b41299a6618f4579848d073e042c17983d306b63224963887d253e506c664820d130904761cf82f309fa13fc6ac83a5259e109c29d853908c60f4c051817482170b340b441078d821262082c4fd18f503fe0a4807081e70e0435b82db064503a65728b0d15e201740f340cd89365a82063cd5717de34ec02e8d7c816302c415540bb86e200ac3df407588560dc403a40b183b60a7c151805d052d024e0498282814b5c9c96b977680f72fa405c8d3280e71aaca89933f0ae9018e323861f04862e7436882ba80bb07c431d80e8805300a408e83fe800b06ac2a084bd0a8a01742308005096614ec00d8063029613b403989d314262b6c3c183b680e70f242a2867311d212cc2a0853b029613b400283b326b6079c6bc8857075a3334058822d078610fca66811b0522008405e8d6300db147c2948ade80c711845788ad5142614a4572405d800a12cc25e85410a760174277801b00c60cf457883b1075a01ca031c3c90a82151429d814b0ce6018c07f945b00da5cea03bc4410886499a002c5410a8a0f240028077097a01ea03bc3c3078e0f2400284b30a7631f42a0854500ee007425e84612cce2934af680a5282602ec07f830906f2031c2c080c9801a1a4a063c0a101a6398c1cd40bb8a820f0c1e480050a8a0f1c03b801d097a118496f842908be599ca0980a52bda14ec2598c7d1cca53340828721077a1a4c08588e90b0202840ee4077803a0f0c1e480050c5615042a280bb00ee5bb411084bd2cce5de205dc3c307920014315853b00720374af484b318fa15042a283b106ba12f434984612cce2934a0985d101fe1604069830122f501de1e4862b0a7600e406e83c7096631f42a283bd0dee00349ad83610812034c03b830122f604a48b640778c561b1420381d904f2533403b400581765c8c1e180a70042046c22884b900460a34a2d853b003a05d400d81d906ba5cecb0194cd07361c8400285f703fa0ef205dc3c3096615141e395c50a8214ec25e801d0176379c5dc89910ce616fc27688e9045a03341d280c711ca0322063c3a5096614ec2a28bb909da031c07985290561031e063833e81e719cc2cd83ad10ae0ecc0a994cd00520a4490c879c81930a045b48b6d0e4613f428f8b7101920ec407940cd942610e408381f506360eb442b8153019a533414891788177150400e84bd0a7615141e180bb045a09e400d80cb142610e40838b7f0a522dda083c09312061dac12b8f9b01c710ec7cb40cb874a0a2c19c8b6b26b60ecc1d883ad071e34645ec81db04c232ca05dc01b0a8212f429d95c5078e15141e184b3073602ec07d815906ca022c6728a131b6a0a2c1c78b6a817714ec2a0854509de02ec01480e30766516205dc0bb0196038c1d683b101a6076c688871881c714844db8338817702ec18c840902c64d6c509809a817734ec698851f17f101ee4b3846100f6579a036d45b01c63634053406b8a0e01ac10b851101360cf400d84f7027e02ec14e85251b1e20743b8937b035e0dec4b7829b072a06dc04981850346041c03640bb835e1444035809b00360e6c357833d0a0e085c09f837b017616e210bc01b191a0a62083c37b0a0e13dc11f829d05320aac24d8107039b0ea414d41af80d6141c05d8533035e0ea4283806b067a006c2a0806d83b613dc03682990c320aaa0d7c33d0036054c06985410b1501ae288850700360e6c035837b035e0b0457d8ad515e21abca1141af803607340d782aa839b0ec400d81db09ee06bc30c8298835f0f0c11f4129922a04a2035c3ad00360e6c28385110a660bec1b48217067a073403581af158e079c9ad83b111a2108411e8641161a2acc59e86d903e22e4416e87c12e65085e2998507042e0ec428381530a82144429984b907960f5210bc21702a61504349858a86d30ecc19e80950136106c00d839b075e23f400287230a46155a1b0c6450076) (q (ReplayFast.packedGroup 6 0xacc11685bf1196026438382d0819f035406795eb02050356672839b05fe36d2049c09303c90336106839302ca072a062d70d0b820f6a057cbb909ae0532056c233017e0b12043c39f0c3e08340b282132cf200e433888992e4614ccb33407f872a14ec01c4071926a357472940538ce6014c338406d802610fa032cbf9032a0512009c06d067a01b403880910026015c575806503ce190403f8b01010e2c4c07981151a8a265439d408780da004c166807f13a601c4580861f01222c7435786430432504c1c58adb049a0d1ca0a407f80ca01b400982cd0c3e01fc08a839f077a0d6c1ae943b01ba04945dc86ba80ff01940f3805700e201b400982cd15d602e41358641047a1944048825328721f5c3ec87a30ff61de414993ef041e01fc043813b0d75021e05c84df0342035408f95fe80ff1064b848bb880cb01c4036801315d6187ca938a33173a2b6c2cd8481083609ac032836f162501c6036833d00ae004c166807100da01fc043837b016a1b4c295811510c6079c5ce84810c8e18f43a0888110fe21f43fd93bf253e03dc2f0847b015e5de40f593eb05a61c8c55a4087802601c403686e680ff004c038806d073e1b9a038c6d3002601b402b833d00e21c8c57385270e82220443e87a30ff64d0c94f83af03ce50e423580b9022a2c3c43d839f05be0d6c10f86e1273d01c6036833d00261b4c17b85430e8222049a18071022a0e7ca74818b2f760af4163407180da0cf400982cd0a86015c36985270e8222049a187fb0f46094c17783af03ce11ac43182c7061e0c0c0fd850b0b6a0eda02dc26f0691004e03680130122016c58e86af067a29cc30a805704760d5c37980710faa21c424484f700fe079ca1c97d12da2045409d85151b9a1aec58984192e8101fe036826b01222c7435780570de6549c56d9415160257bc57581ff08362c4c2a5953280e32034036826b0026016c473805714e608ec1ab809100e24d3ca6a88590d16045428a8dcd03061322038c26b163a0cf4539823b0fae01c40668aea80e30244539861504761bcc58081e915b62bac20d96b5162637343708115020e2e4a02dc06d00260244539861500ae08ec1ab88c50de62ae416e86db067a2c74135812327e6065c9d487d70faa1f640f481eb27a21e6c9a193bf101a1de456d8b8b064a2bac08a86e90d8a211426584cd16261a1c1fa83f72562190c2ca9689161616fc23b85d7003a067c062893880271b4c0368057067a01c4240848f016a18f402d87230ec629bc56b8385010e106c02b8a6f04761bcc3cd96892d6a15240098b0f160e0a5436292b080b7149c31e86d300da015c37982e700b60edc11d87410c2e106c44087fb2d125ad423c8549058e0fd40c586430dc25d3a038c06d067a1b4c02b86f300e202d431e807f05ce0edc11d861708361d0444096892d6a15241638a75031501fe31e86d30de61c8c3b18a6f15ae08ec03f808791021d0203fc41b2d125ad42a48b0f14ea2c1a038c6f32a4e079ca69863f00e21c8c5378ae7070a1854b79888110fa1e8c3fd93432de2108457e86f92db65e9403f844d0c8611ac5874071aa4e079c2a196f310fa4d9c94f80ad03d101b600d800f80ae003c16083b105a60ecc0f3806d05d20c3428f80710842150a036c1e705a619142a1805d058e1b74a6f400f85ae015c379823d00760ec407486452826003c297935b00da03b4294808681db14bc9ad803b00ae2b8c130928906f60922043c23d017207cc33f406d95522aac55886130a52190405c841b07fa4cec26e400f80761914a0983b100ae003c5578aa90c2614dc555400f80da048c0a9803b0c8a504c1d88057047a1bdc0768149028e050c2b288a9115a2bf43578087001e4d4c9f9943906f6299c08a80fd059e055429a824c801f048c36d82dd0de61f543ec93bf1bc61de49f5832503da0a241a8800f01f2067a043c3b1007608f4043812b221638b43838adf08962f8a076c123047a5ac433f87d50fb202bc9df877927d6066c14481a30256244a074c3b100ae0a140ed80ed03b614bc9ad80e881db065c57d405795920b2c00d872300ae2b3432283b102162a9c1d9843f15761b3c09181e7157a017429480b9131e1b7409594df158213e4076815b07ea08042cc410b85aa2b1a05fc0a3003902ce53382e709f202ca044c211035101ee30f82cd0486191c51996ed28620b3c10296f680532bcc17980290a32006c1cd807b0dee19149ad88571ace1b1c1d686df199232241c3941b0fae1e8c05f8be91a66148c6ac85072b864af4b388088817f08f431d81f127520664149407b805212346b9402982d20bcc014838d071e0b940858b8080531944179810f034606940d3804f047e047466481591ab21be469980bf1ae6058c62b807b0c8e549c1d286130d0a08dc11d8b810216297c30f8b9d025213ac368802880f734cc09e82f317d201ec0e8884f0a3a40dc811937b077e21dc442902f0e82324c33b839c82c70bcc0d1823f1a6657bc664804f034e279c4f184ff0e0605cc1d2861d091e504ca9397651b965e9439683f118a2190c5f4807b0b3651ec71a83e1172a399c6b0814d1f7e359c4c08fb926561ae451e83f917fd02fe179810f034608fc0ac8d590c8a02fca06852f2ce20fac03d83a509fe41320acc11d199204f417984fd0ba651244b78be9017e) (ReplayFast.packedGroup 6 0x13441d481db0756027409f87070a42026c0919543103a1dec0d080b900c1034e29688e2819f17c416940c78de615fa05fc69b04bd02c609f800681530e4c0b240a180465d92030c0611a9d02760308c06813701846b7409580c233a2040c061163101ae119801c80bf017c06b406782721c5a016c9330121004e0308b1900260184003804f1ade06b4357839a802b001c28f85231a61004e030804f0c261834691802d1b25001e0038afb000e00546678013063e23f46ab83b317de08f40698d3b1a22088a00ac007075a085a003c013063e013c2528507002a0eb403389851ade048c003812b00d60ce2003c015075a004c02789851ade048c033836519ca141c1cd86cf063e1cb40168007025a364c0408ba5071e02541c98c5f05b2245401e87430f721ecc2cd8b3307c21eec40184cd1b3e5ea419383f50bca16aa04ac09507560cbcb2197e8810302541d58395065e590c06d406b89fe00041ca96f503123d02033c015075a0cf200ac01307361b3c02780671b3601ac0918985012a33a416e806d070e04f4a0d87d50fb24efc406877917160c940cd81a118be0d2c0d18015099a132c1cf847708e61a1c5d2861516f9019e027852f0a0e17a4009831f00ce04ac36e884b07360ecc9708005010207140274081877e0f0c818820b026a1ba4136406b8026013c6638d6f1a62505c43e929f283601b2009c013191e0ec410b40678a5e316ca6f401383b6013c4c2801307620ebc603401387520ec40308d4f0c8202e46b78a3f147612946cd804f07361abc37c86ed19d208f400987d70faa1f643d193430ef251a4149820f163205e409e83871b92069c0d083390242111c6c987b10a925eec4288d9f083e108c4918c5f05b606c4afc82b7038254ba009cce9009e213c0094061930a013a02dc02307a5005600a83d280ab136caa184211a6100b602a802d0a224a940ea8367142d00b602a802d254a489c11683f10a22116c9cb814118ed01569528055244e08b405f80a880ab00b49529227045a129a016c511254a075c913822d07e2188c02a8a17095200b426b846701ce007202ad2a503ae1b0408c802d0139013e02782a90556015414f805b03d6018414e86d30a560a8c05c887b03990186027831280b7013c1548061055614ac15586d300aa0a7c160805b055e37b4035829a80b70b0402d8055053e18fc15586d3009e0aa41d49455053622049609343036e53a4152839b2f760a8a02dc04f05520a5c37082ab0da6015414f945510fa4a7c035829b01020b7c1ad806700b50206035829b00aa0a7c15586d3055e37b4160406b809e0ea4154406785820e7c95681b680c30ec414e4055809e0ebc154404f863e0154027829c80ab015418f839b07560d3a02ac2ab07360a7c18f834f0a561b6ca2a887f277e077c157806107260152030c2c105320aac24d852b0db604fc4b582a280ab015409d804c80ab14ac36d945511061de409181a101720a8a027c0550dba013a02ac2a30556076c02a82990a5e537c9ad864d01610156294842107660eb414f80ff0535013e1d980b0806f08fc19f4027a1d2154c8738bd11f95008e0278014802f40b488a818d23710056011805107820f240358015002e01b200ac06700d6008c00a801b00a2020c01d83c1079212f408b806d077a087c732822901020bc406f80a90f1259b4030809a8047005400d839b01061b1401d83c1078a0f2437d83ab0e6a0b8418a80370102075c17884bd00d6046405484b304c60cf4080809b0496277c08986e917ee01542c1866e802b006c1cd8051010600ec1e083c50792005401183ab05c20c5401b961b01020bc425c84bd08c2026c19e81130dd22fda011c0230076019c1de40238106014400d83c107920ea473282292b32037c0118027043e045c0a78070810700ec04180a10f7e031c00d804f0736028422b803b07820f141e480d50752033c8188b4f122a08bc15740cf87820f2429980ce81ab013c06380a108ae006c1e083c9063a054c5a784e3019f014400b40c7a8a202860509557018e01b4065c3a90255031e00d83c1078a0f240278db102be0e6c07286e9138a08c400e40a18782028406383c9023612e402880212a16277a063c3c1079236c43b680f50a6610aa050c03b0107013c19e404d809a14cc0f040818452081a03fcde70c86112203bd47b049e0f54002837b28f612e44ef808301f605442a38745096613b2032ce7d1cc205746eb406180ee038a025d21900960bd48179215051248aa002c00500360182002c541000a0194036838b035614ec2a283c9029619cc95e822d02a60f0c128976f052203c404082550d2501861c5806500da00140d5853b0a8201fc03083c3010349bc859811102ce02040a9917a80c30194002806d071601fc2a08061096206ac29d83c91b364d6c1d883b3078604ac0ed80a1016213f427f80c701024ae4b38891f04fe032a050c241037501fe18e85fb014101961e183c7000a210c1e4807f075a06ac29d85410a8a0eac1d4812b0716035406795eb28f60204349826500ca45ec6f7926e819f15041e383c90a8a14ec0d58365075a01fc002884307560ea41c580d500c2006c06e8d3f222603a4067832f19ca0bfc1138d6281d3052c0e5846507e5037607588ed026e14ac1984065866a01940bf90b881ab04540f3826b067a)))) (q (q (ReplayFast.packedGroup 6 0x399ca3d826904e61c4413b8109077e26cc0198a0b1c6600d4001871f006e46a418591930036018c04a83bd063e0d4c17287c90dd24b7453494672656467a01bc0312d2e100c01b80311036054cb4b82951cce51ec134871104ee224c0848e35077e26cc0198273141638cc01a80030e3e27f41718253007e0ef4142853912ee4bec8e4860f097628aa01fc71f075e015437083490b0e14e44d440378062206c0a99697052a399ca3d82690e2209dc44981091c6a0efc4d9803304e6282c719803500061c7c1298063012a0ef418f8409006e013c65340379c66282c4fe89b312ee0adc21987ab0f9600dc2079085002e055c8cd4037a36e466405b9082806b27f41298997006e26ec32e8034806f08d4b039520806b04944bb814109da10cc25a91c880670efc14a827700621c44139881b28f6399c71a815300da00cc0c8818d006a265c03490311a1a05cc89c84e72c0e44d432e817f006d00d6019818d00da0efc018829504ee1c4413982691cce054c40d84e309d6000c38f803502e6445c885803f21e900d614a82770062054c134800300660634021806d034e38d473383bf13661c44139947b00fa5a5c4c0905920ae086c01a80510cba19644c39069194e571ca5b843120be16448304051a0b2094c04a8067080a01c4830403380da069c0188e351cce0efc4d9829504ee1c44139826928f6094cb4b8153006605cc4c08fb100d23edc7dc821b008a000c01a8051012a019c2028fbf00e3103c29c898680a301f432e8659130e3f1c65395c7296e10c47de85911f7d00ce1df8031052a09dc388827304d2206ca3d8e671c6a5a5c0a9803309c613ac001817d204640bc808871f007f006c01bc25301c65e0c1de87ab063e00da019c9b3132e01a48188a450066086cb03803f031e3f6432e814103de3f5a01fc253010a412432e814100ce103c82140378f96055a018c07900a2001401880370a7e020c00d800f046656944d88333085500de002803100b60a54028827104e612e429f80791ad601b4a3d842b00360524083823f006e0ef401f834122d23fd4478915f05120be2018c00500f235ac028806d00e20a5413482770172168c2a386d10be60324018869281731bdc349886880f3014428c80b9052a09a4138827700f203ac37c853081d7014428c80b9052a09a4138827700f203ac36885f3020503ae028947b0a3202e414a8271022203aa09ec03302e6059c0fb951f2295044603685330a3202e414a805104e200144f5955712e101e637b871f0da200340884051800a01b402883ff0a6601b4002805107aa0a546b58c350a320ffc29f8037001a082c19f4037820e00da028c00500da555c25c89df00f210ac29c805080f301b400284b913be555c0fc816b00f2393409e8d6b07661a4a03cc00500da04fc0b580790a66019209fc00500da312c05c813d852a014495187450036038a081c6bb0a61014614a8051003603aa07ec86f001d02e6038800500da02e41ea947b0a66004205cc4b900e3001405c806d13be1db4aab947b00e103ae09286bb02c902e61bd8291003603f41e380b90102008c06b853d0a6603ac08185f30136580c0b295f309e60ef444f86a9193102e603680fd078e006c011829106f60cdc07581030676516405c813d0df253e40c280f10d2a1aa434d889f146e0d2407c83bc827b04f409f85231fe903f600d806d05220dec19b80fd068e14b40a78d6b027a162a0a7c37b0522006c07e85310102016c07686bb0be6053a07ec3b101fa062ead2805a830b0614bc2413f827e3794147413f871a0dfc15f413d827a04fc01f838d184106260798ada830b13bc2278bc68307094c1b883ab25c23e6c91a825923f2543c90c81e6830343f40c6901a815b1db41ff84a104ee0602003c0ad000d03360668006818b03140034087810e001a057c0af000d01fe03f8006814b0294003405380a6001a031c063000d01ee03d8006817702ec003417f86c2001a0bccc83000d05d6106800682db52a4003414d829a001a054c0a9000d00c6018800682d3064c003402b8056001a0b2c1c9000d058eb6d800681fb03f400340a18142001a0afc3db000d05761b7800682b70cac00341598822001a0aacccd000d05461cb8006829f0dcc003414b9132001a0a4cb9d000d051e6e58006826304c40034145aeaa001a0a1cdc5000d050662880068273379c003413586da001a094c74f000d04965dc800682434eac003411d8426001a08cc991000d045eba6800682235924003410faeee001a085c219000d041e6bc800682070af40034101af4a001a07fd413000d03e665e800681ef351400340f593aa001a079d527000d03c6b9d800681db0b2400340eb8c5e001a074d77b000d0396b86800681c7297c00340df824a001a06ed64b000d036e42b800681af4c5400340d58b7e001a058c663000d027632380068137191400340958c86001a040c61f000d018630e800680ab1944327404f891e001a00fc495000d00563388006802719b4003400f8ce6001a004c2eb003d001e00983ad0026001c02783b103b600540cb8009000e004c1d881db009e00540cb849b0a3e048c0d98cbf08425ec4058800e802b331c00380130762076c0a483b317ce4cd43ec9369009e005469880550e0614da009c013009e018404a8387010101860278081000e) (q (ReplayFast.packedGroup 6 0x5accb17823d00a10096021804703ce2bac31d804314e60094585854b163a1abc0008b010dda1084bc9874d10e620d4244962f00a3074c02b404780362c743578001160206241d5805706aa5b3c4e985b8804b010c539854b00022c040128003005a21cc57584210bb25e62012c01b019a010c5398615163a1abc0008b0100ae08ec01284888087006c01180330012000c0bc800900ae000c2bc8b1d0d5e0004580801b0dda2c2c4ca860d008607641c58030808700cc00d80812dda1cac0f38ab9018e5cc416e84d500b100964398b3d15d5000601c804700da00245398af709a2008c25281e9004a5bd455c812b0086048c00085eb06f60e4c0c18c10808f01b4004801f15ee134425281e92dea2b6c3838025157204ac09180430bd6304429c803f078606f2021c3ab15d6079c00d8ab900ba0574589403f8a7201b400d8023007d0106007806b015e23fa01fc00f190a05d411983a906c500ee00495ea807314cc00f4035a5c21aea00fc005003e0084b098034803f006c00f80358a0e151a00fc0e9004600d4215853f194e291400a801f06b2110c01c837100ea07141db403988562e540368b97096603ec0df401f809e007c25583f3257a04d40874035a8a20082006c1530019002e1d883ad0015004e02381050505002e00986f702a60084299871d0a76000c0a9806d001638dc18280968017008429c805b00061b145bc806d001607e418389b307fe0f3c0118033299e244c4bf821b07ba011200ec0d500390056b3e8951031e0644784401381f21c7496786dd0dbe1a7434784a50136008c1d98d6b0a0e59c4944891f0956004c00a80a5018a037c3da822d01f606e40df4021800a00360068b8d0df21bdc37d869300da51ec032400d801a10ac01d86c50071003600680210756002401a83931c9900d600695c50046286c010947b030e0784127807700850086006806d28f6008c259801b00424d6c1d9809b1a4a057a010c01b004213d43498c4a801b51ec0068003006a00fc0c3804103c2093c03b80231436022c021c25b05ce02cc11f825c808300cc001818707520eb401183bf0a8e08fc3058041186a2d6419f80c302c6024c194834d0a560ab2020c11505a60d3417b403f801a00ee0658002806b0034070800307560302006c6c500720034a3d803501c2151a01ac3ff006a01b4b3c825d0166061c170801d133e286c12d8393049d00d627887450a8d0036a3d85070a7e082c01a83ad001a4d6c03680db0d3a00ec07e88c902a900d619f8c35006a01b201cc12b068a28da01bc3a9000500961d4806c80431d140924009801214640198023011651ec01083a9048e0094215837905da049a012c3a9007e0084019805b2ee2002428c80230116091c02095bc804300cc00485190489004622680208013008c004400b88d251ec7094009806600240058039011651ec008801b0049002e1d68033048e14cc005801b0102046429884eb004a14f4b91814b08bd009601983a9007e3214076836280435e8c298400b875a00cc0268530801300dc01080230066091c02183a9007e0d8c011800907163212004c02100460eac01983a9007e091c1bc94bf0012009401b805100aa029cbb8800a80ab1aa434e8697006600fc12386fb0c56028c13d948d084a0fb49b9807280a300cc021c06f014e1744116801b0141009601f947b011e02f2010c023006600fc1238025004201441bc804328f6022c4d594ed0a660fcc08d84c0808700cc02880232bd2015404f800b003603b400e400b8066091c1bc804d07560ea401f86fb008614cc00540438d3a1a5c03189f1022a010c9ba809880c71a7434b8115019e06d41a68b79000a11a202acbc70119014603e8036809703d45834045821a04f2021c1150096079a01fc01b0046021a01bc01b023900d600d817480670e7c1ca800280630204011839f01ee016c07681510285002e1ca803900b5001e003838d07120822003cb21071e0be2001c005000600c40a9806d0066001c3df8e56800f001c018881b02a600cc27584e90046000c02d800b04ce1c7c01a801b0046003c07180e706be0ef201acb9510361b2c00d80e3115d001e011800300b6002cb0180350036001c0784035803604a2005c03128f6399c71a81530066138c011800300da598c01a800b001d00d6018807d0156598c00181530066016c27480231036569400d832d020215a40a6400b97aa002c503893102e205f2005c00b17ae196c5024033804600c4001805b2bc6006c03687bf00662e540a9881b006e00fc01a8b4f00d205ec0b88c7d00f659f409880f10d9622ba01fc0230062000c02d95e3003600dc3df8b95103601b41488dc31a5a2d3c5c1947b1732235c0b78045031e3d7c840919718de03440978215086600fc8e08413096a46fa01fc0b1054100de036803100061efc0198153001e043c10e403382a6206c34a869b09ca09d2001c01b006251441df803110360a5401a80330006054c03687bf03862e5a019c03110360a540a98033000600d4b4b806d006e14e406e403789c6008c04085f5012a09f40b184090a72257c00795a90f7e2a344d985051c2e22fc2b8821b1b4d00ce018881b052a008c01a8033132d00d604082a102924b82019c023000600c40a9806d09c61efc5c34003852a094c0189697172a054c40d88931c6a) (ReplayFast.packedGroup 5 0x9e01380298a660082013c01b0016009c01083c90051004600580610021009e013802f003600840058d0b0a6100be00d80090062000a013c027004200b600d800b02c614c2013c0171936008c01380210036002c0fc80298a7a04940814027804214ec0118021002e326c0138013003614e4259812509e5009e112816102ee3cca009c0170026048c1d284fb09fe0ae200fc3ff015a2fb200bc037000a005a00ec021003e054a00bc01706b6016a00bc3c3002e007c1d4800c802f0f0c1d780230752000c1ad82df0d8a00cc00b86a10d3602fc51b8349003605a200bc0230a7200cc1d4800306b60ebc00d81250762040c29c801b024a003c00182df0d8a0bbc299831f1036054cb4b8b9528a21aac01a8343296a25dc00e8e35062212f40a3842d002e5a444668e1b02ee437c8e48089233d005e2168977193a009c00b8029056a00bc0d28316805323d44b9818102ee328a013c96312ee009c08983d1074a00a4016802f05123c440bb902e805f2f6c143872317bd00b68e4802f01b100a60d2811f21c1009e01481a50266288c013402992c60d4c3f387cd00be472200ec6c513262b0a003c001026e001c19a84872be1000600e806d000200a404882f70d92150c00f802d027600fc0d195f12f3100b600e80010ab200a404882f70d92150c296863d27ae21fc9df806d009a0ea41c982d303be045200ec00105ee0004174854300520244364979510fa4d9c00082e90a86108401480910a4a1564298801d29ed00a600d800a803b04ec0104001800201b4014801d0e2a0dc429880208053006c000801d11be01b41d583a903ce3374a2a887f277e00b40ba805b022a0d2c391802928962ad2016c00100da1c541d48cdd0756079c0d1802d004204ecaf880b4805b007400087150a610096011804100b5007600f8519003a000400d872315ce00b4050859b004a00a2016cae70046007c28c806d15ae106cbcc80010c7a128c30a86ed0036515411c865301a62204b5a85490902012c58740258036008c00084a301e603fc0f3809528aa373c587401d8002080c004806c8003006c0058043003600945898095163a000458080230dda03fc0728adb161610740288a73008e007408a8137005a21cc43887b7007a2ae457583b5039d007601180a902ea003c0d5801c808f006c0128b1300a2010c0008b0100ae0d5402389d32892079a028c09500460204019800901ba045c085800302a20e2c090404380360094589809500022c0401184f901fe2b6a012cb1d0d5e0004580801b0046009427b84f915b60624050804f01fe079c575859b024a599c26b83e1161618342ae88291012))) (q (ReplayFast.packedGroup 3 0x206c00186c5002e00c40098b99005a007c0f186e301ca1ed200fc011003a14e400180130a0a5a5c00d84030ae2103c0248023170e005c0968b951366385c1de821b050a027406c805314d5004e00d8011002e533cb26815b0049004600f80110036004c018401f8022002400140118022004e1e180208023008400f80270036005c011802f299e00cc092800f00520f3cb328547025625fc0fc8173077e059c23489b31c8e431c10d80450ac6004435d8012806700bc00d804f2c3100be013802907fd00860138021000a14cc3b6401f803e006c01185f50bda035c010401f8036008c2fa85fd0bda009c0b6801f0271) (q (ReplayFast.packedGroup 2 0x44096881b097214fc09d8069169e05ec0b8801500460eacb26807f000d000e008800301f600640098ac48033000c008801b002e006471a801d077a051429c8159001e03bc47440198006004e008801b0175000e00180110036005c0118c8502ea0064bb8803a8007006c0118011003a14e40a984e92d2e) (ReplayFast.packedGroup 1 0x801b0016001400180390a660034008853f0036005c9c0802b000e115c0c5800e800f000c01c8533001a006c01580170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36317 : (runProg 6 (evenMask 217) (s36317,get4 s36317 0) p36317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h103 h106 h108 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36317 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z6938,(R u1 Z6 1)⟩,⟨Z964,Z4646,Z7550,Z964⟩,⟨Z1788,Z5306,Z1788,Z1788⟩,⟨(R u117 Z2752 117),Z6090,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,Z7072,(R u65 Z208 65)⟩,⟨Z1127,(R Z4776 u78 78),Z7837,Z1127⟩,⟨Z2030,Z5453,Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6350,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4196,Z7224,(R u65 Z424 65)⟩,⟨Z1315,(R Z4882 u78 78),Z1315,Z1315⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z5676 u107 107),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u64 Z3171 64),Z6692,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z672,(R Z4378 u103 103),Z7379,Z672⟩,⟨Z1507,(R (R Z5162 u107 107) u124 124),Z1507,Z1507⟩,⟨Z2639,Z5833,Z2639,Z2639⟩,⟨Z3472,Z6821,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,Z6976,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4700 u124 124),Z7627,(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z5332,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z6158,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z264,(R Z3996 u78 78),Z7115,Z264⟩,⟨(R u95 Z1169 95),(R (R Z4796 u78 78) u124 124),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u57 Z2100 57),Z5502,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),Z6426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4244 u124 124),Z7254,(R u15 Z506 15)⟩,⟨Z1349,Z5057,Z1349,Z1349⟩,⟨Z2415,Z5703,Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6736,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4420,Z7412,(R (R u15 Z731 15) u31 31)⟩,⟨(R u96 Z1539 96),(R Z5187 u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2669,(R Z5866 u124 124),Z2669,Z2669⟩,⟨Z3539,Z6860,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7018,Z88⟩,⟨(R u53 Z1043 53),Z4720,Z7671,(R u53 Z1043 53)⟩,⟨Z1939,(R Z5388 u107 107),Z1939,Z1939⟩,⟨(R u53 Z2822 53),Z6224,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4044 u78 78),Z7161,(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),(R Z4818 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2180 106),(R (R Z5539 u103 103) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6494,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z609,Z4300,Z7294,Z609⟩,⟨(R u95 Z1384 95),Z5084,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z5731 u103 103),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3351,Z6760,Z3351,Z3351⟩⟩,⟨⟨Z873,(R (R Z4520 u103 103) u107 107),Z7447,Z873⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5226 u107 107),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2705,Z5978,Z2705,Z2705⟩,⟨Z3577,Z6895,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,Z7046,(R u4 Z157 4)⟩,⟨Z1100,(R Z4756 u78 78),Z7719,Z1100⟩,⟨Z1972,(R Z5415 u124 124),Z1972,Z1972⟩,⟨Z2895,Z6284,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z367 68),Z4160,Z7191,(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z4853 u78 78) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2322,Z5579,Z2322,Z2322⟩,⟨(R u121 Z3040 121),Z6561,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z656,Z4340,Z7330,Z656⟩,⟨(R u96 Z1431 96),(R Z5112 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2585,(R (R Z5804 u107 107) u124 124),Z2585,Z2585⟩,⟨Z3413,Z6785,Z3413,Z3413⟩⟩,⟨⟨Z911,(R Z4608 u107 107),Z7486,Z911⟩,⟨Z1712,(R Z5260 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6038,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3620,Z6917,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z6943,(R u1 Z13 1)⟩,⟨Z969,Z4678,Z7572,Z969⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5310 u124 124),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u53 Z2756 53),Z6106,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3892,Z7079,(R u65 Z218 65)⟩,⟨Z1135,(R (R Z4781 u78 78) u124 124),Z1135,Z1135⟩,⟨Z2053,(R (R Z5478 u107 107) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2927 57),Z6362,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,Z7232,(R u65 Z431 65)⟩,⟨Z1322,(R Z4892 u78 78),Z1322,Z1322⟩,⟨(R u112 Z2376 112),Z5683,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3183,Z6714,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z707 15),Z4392,Z7386,(R u15 Z707 15)⟩,⟨Z1517,Z5168,Z1517,Z1517⟩,⟨Z2647,Z5837,Z2647,Z2647⟩,⟨Z3493,Z6827,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z6982,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4708,Z7637,(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z5338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z6178,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z277,(R Z4017 u78 78),Z7124,Z277⟩,⟨Z1182,(R Z4801 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5506 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),Z6450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4252,Z7269,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1366 u31 31),(R Z5064 u107 107),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u15 Z2419 15),Z5707,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3275 64),Z6741,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4490,Z7423,(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z5191 u124 124),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2673,(R Z5870 u124 124),Z2673,Z2673⟩,⟨Z3546,Z6871,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,Z7024,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4724 u124 124),Z7682,(R u117 Z1059 117)⟩,⟨Z1952,Z5396,Z1952,Z1952⟩,⟨(R u117 Z2843 117),Z6238,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4122,Z7175,(R u4 Z339 4)⟩,⟨Z1221,(R (R Z4823 u78 78) u124 124),Z1221,Z1221⟩,⟨(R Z2210 u44 44),(R (R Z5556 u107 107) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3000 57),Z6522,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4308,Z7299,(R u15 Z615 15)⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5745 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z6765,Z3357,Z3357⟩⟩,⟨⟨Z887,(R Z4538 u103 103),Z7461,Z887⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5231,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2717 u100 100) u124 124),Z5990,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3582,Z6901,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z7051,(R u68 Z162 68)⟩,⟨Z1110,(R Z4762 u78 78),Z7755,Z1110⟩,⟨Z1976,(R Z5422 u107 107),Z1976,Z1976⟩,⟨Z2904,Z6302,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z377 68),Z4170,Z7196,(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R (R Z4857 u78 78) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z5583,Z2334,Z2334⟩,⟨(R u64 Z3070 64),Z6614,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z660,Z4354,Z7340,Z660⟩,⟨(R Z1470 u31 31),Z5130,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2600,(R Z5809 u107 107),Z2600,Z2600⟩,⟨Z3420,Z6790,Z3420,Z3420⟩⟩,⟨⟨Z916,(R (R Z4612 u107 107) u124 124),Z7502,Z916⟩,⟨(R Z1736 u42 42),(R (R Z5282 u107 107) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2739 117),Z6046,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3637,Z6921,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z6955,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4684 u124 124),Z7581,(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z5318 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6122,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z242,(R Z3982 u78 78),Z7089,Z242⟩,⟨(R Z1154 u31 31),(R Z4785 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2071 112),Z5486,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2931 121),Z6390,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,Z4224,Z7238,Z461⟩,⟨Z1331,(R Z4896 u78 78),Z1331,Z1331⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5693,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3208 u128 128),Z6720,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4404,Z7398,(R u15 Z714 15)⟩,⟨(R Z1521 u32 32),Z5178,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2660,Z5858,Z2660,Z2660⟩,⟨Z3500,Z6835,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,Z6989,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4712 u124 124),Z7644,(R u68 Z1015 68)⟩,⟨Z1924,(R Z5360 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6193,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4026 u78 78),Z7133,(R u15 Z289 15)⟩,⟨Z1205,(R Z4808 u78 78),Z1205,Z1205⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5527,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u57 Z2948 57),Z6462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4266,Z7276,(R u4 Z551 4)⟩,⟨(R u95 Z1372 95),Z5071,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R Z5721 u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3319,Z6746,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),Z4498,Z7431,(R u65 Z843 65)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z5205 u124 124),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2678,Z5954,Z2678,Z2678⟩,⟨Z3551,Z6884,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,Z7034,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z4728 u124 124),Z7690,Z1070⟩,⟨Z1961,Z5407,Z1961,Z1961⟩,⟨Z2859,Z6253,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4134,Z7180,(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R (R Z4840 u78 78) u107 107),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2295,(R Z5563 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3010 57),Z6541,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4314,Z7304,(R (R Z647 u78 78) u79 79)⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5750 u103 103) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z6769,Z3375,Z3375⟩⟩,⟨⟨Z891,(R Z4545 u103 103),Z7468,Z891⟩,⟨(R u96 Z1649 96),(R Z5247 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2723 53),Z6014,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3589,Z6906,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3876,Z7058,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1116,(R Z4766 u78 78),Z7764,Z1116⟩,⟨Z1986,Z5427,Z1986,Z1986⟩,⟨(R Z2909 u128 128),Z6318,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z387,(R Z4178 u124 124),Z7202,Z387⟩,⟨Z1296,(R (R Z4872 u78 78) u107 107),Z1296,Z1296⟩,⟨Z2345,(R (R Z5654 u103 103) u107 107),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6638,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,(R Z4358 u124 124),Z7350,Z664⟩,⟨(R u95 Z1476 95),Z5137,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2608,(R (R Z5814 u107 107) u124 124),Z2608,Z2608⟩,⟨Z3458,Z6796,Z3458,Z3458⟩⟩,⟨⟨Z935,Z4626,Z7512,Z935⟩,⟨(R u106 Z1755 106),(R Z5289 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2743 117),Z6061,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,Z6926,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z6964,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4692,Z7593,(R u4 Z986 4)⟩,⟨Z1871,Z5325,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z6138,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z251,(R Z3988 u78 78),Z7107,Z251⟩,⟨(R u95 Z1160 95),(R Z4791 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2083,Z5498,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6409,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4237,Z7245,(R u106 Z476 106)⟩,⟨Z1338,(R Z4900 u78 78),Z1338,Z1338⟩,⟨Z2401,Z5698,Z2401,Z2401⟩,⟨(R u64 Z3219 64),Z6728,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4412 u124 124),Z7404,(R u15 Z723 15)⟩,⟨Z1531,Z5182,Z1531,Z1531⟩,⟨Z2665,Z5862,Z2665,Z2665⟩,⟨Z3530,Z6842,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,Z6998,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4716,Z7650,(R u53 Z1027 53)⟩,⟨Z1933,(R (R Z5370 u103 103) u124 124),Z1933,Z1933⟩,⟨(R u53 Z2818 53),Z6210,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4036 u78 78),Z7155,(R u15 Z301 15)⟩,⟨(R u96 Z1210 96),(R Z4812 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5533 u103 103) u107 107),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u57 Z2955 57),Z6482,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4282,Z7287,(R u4 Z563 4)⟩,⟨Z1376,(R Z5077 u103 103),Z1376,Z1376⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z5727 u103 103),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3335,Z6752,Z3335,Z3335⟩⟩,⟨⟨Z859,(R Z4504 u124 124),Z7438,Z859⟩,⟨(R u95 Z1594 95),Z5218,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2690,Z5968,Z2690,Z2690⟩,⟨Z3568,Z6889,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3839,Z7041,(R u4 Z153 4)⟩,⟨Z1088,(R Z4751 u78 78),Z7695,Z1088⟩,⟨Z1966,Z5411,Z1966,Z1966⟩,⟨(R u64 Z2877 64),Z6270,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4144,Z7185,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z4847 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,(R Z5574 u124 124),Z2318,Z2318⟩,⟨(R u57 Z3014 57),Z6553,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4328 u103 103),Z7317,(R Z651 u79 79)⟩,⟨(R Z1420 u32 32),Z5107,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2560,(R (R Z5793 u107 107) u124 124),Z2560,Z2560⟩,⟨Z3382,Z6777,Z3382,Z3382⟩⟩,⟨⟨Z901,(R Z4552 u103 103),Z7476,Z901⟩,⟨(R u65 Z1689 65),Z5254,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6022,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,Z6911,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3880,Z7066,(R u1 Z186 1)⟩,⟨Z1123,(R Z4770 u78 78),Z7812,Z1123⟩,⟨Z1998,(R Z5445 u107 107),Z1998,Z1998⟩,⟨(R u57 Z2916 57),Z6336,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,Z7215,(R u65 Z415 65)⟩,⟨Z1305,(R Z4878 u78 78),Z1305,Z1305⟩,⟨Z2356,(R Z5662 u103 103),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6658,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z668,Z4364,Z7358,Z668⟩,⟨Z1498,(R Z5146 u103 103),Z1498,Z1498⟩,⟨Z2613,Z5826,Z2613,Z2613⟩,⟨Z3465,Z6803,Z3465,Z3465⟩⟩,⟨⟨Z942,(R Z4638 u124 124),Z7527,Z942⟩,⟨Z1771,Z5301,Z1771,Z1771⟩,⟨(R u117 Z2748 117),Z6074,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3683,Z6933,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,Z6939,(R u1 Z7 1)⟩,⟨Z966,Z4648,Z7561,Z966⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5307 u124 124),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2753,Z6092,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3885,Z7075,(R u65 Z212 65)⟩,⟨Z1128,(R Z4778 u78 78),Z7838,Z1128⟩,⟨Z2033,(R Z5460 u103 103),Z2033,Z2033⟩,⟨(R u57 Z2921 57),Z6354,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,Z7225,(R u65 Z427 65)⟩,⟨Z1316,(R Z4889 u78 78),Z1316,Z1316⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z5677 u107 107) u124 124),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u64 Z3172 64),Z6694,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z675,(R Z4380 u103 103),Z7380,Z675⟩,⟨Z1508,(R Z5163 u107 107),Z1508,Z1508⟩,⟨Z2644,Z5834,Z2644,Z2644⟩,⟨Z3475,Z6823,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,Z6978,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4702,Z7628,(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),Z5335,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2785 117),Z6162,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z270,(R (R Z4005 u78 78) u103 103),Z7116,Z270⟩,⟨(R u95 Z1172 95),(R Z4797 u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u57 Z2102 57),(R Z5503 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),Z6434,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4246,Z7255,(R u15 Z512 15)⟩,⟨(R Z1363 u31 31),Z5058,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u15 Z2416 15),Z5704,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3265 64),Z6737,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z758,(R Z4472 u103 103),Z7417,Z758⟩,⟨(R u96 Z1541 96),Z5188,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2670,(R Z5867 u124 124),Z2670,Z2670⟩,⟨Z3540,Z6865,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,Z7019,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4721 u124 124),Z7674,(R u117 Z1053 117)⟩,⟨Z1942,Z5393,Z1942,Z1942⟩,⟨(R u117 Z2833 117),Z6226,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4046 u78 78),Z7167,(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),(R Z4820 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2187 106),(R Z5540 u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2981 121),Z6502,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4302 u124 124),Z7295,(R u15 Z611 15)⟩,⟨(R u95 Z1385 95),(R Z5085 u124 124),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2495 112),(R Z5739 u103 103),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3352,Z6761,Z3352,Z3352⟩⟩,⟨⟨Z875,(R Z4524 u103 103),Z7449,Z875⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5227,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2713 u100 100) u124 124),Z5982,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3578,Z6897,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,Z7047,(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4757 u78 78) u103 103),Z7721,Z1101⟩,⟨Z1973,(R Z5416 u124 124),Z1973,Z1973⟩,⟨Z2897,Z6286,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z371 68),Z4165,Z7192,(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z4854 u78 78) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,Z5580,Z2325,Z2325⟩,⟨(R (R Z3050 u107 107) u124 124),Z6562,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨Z657,Z4346,Z7333,Z657⟩,⟨(R (R Z1444 u76 76) u124 124),Z5113,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨Z2597,(R Z5806 u107 107),Z2597,Z2597⟩,⟨Z3415,Z6786,Z3415,Z3415⟩⟩,⟨⟨Z913,(R (R Z4609 u107 107) u124 124),Z7490,Z913⟩,⟨Z1718,(R Z5266 u103 103),Z1718,Z1718⟩,⟨(R u53 Z2736 53),Z6040,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3632,Z6918,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z6944,(R u1 Z14 1)⟩,⟨Z970,Z4679,Z7575,Z970⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5311 u124 124),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u53 Z2757 53),Z6110,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3966,Z7080,(R u65 Z219 65)⟩,⟨Z1139,(R Z4782 u78 78),Z1139,Z1139⟩,⟨(R Z2055 u48 48),(R Z5479 u107 107),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2928 57),Z6370,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R Z4212 u103 103),Z7234,Z436⟩,⟨Z1325,(R Z4893 u78 78),Z1325,Z1325⟩,⟨(R u112 Z2377 112),(R Z5684 u124 124),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3205 u128 128),Z6715,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4398,Z7392,(R u15 Z709 15)⟩,⟨Z1518,(R Z5169 u124 124),Z1518,Z1518⟩,⟨Z2649,Z5855,Z2649,Z2649⟩,⟨Z3495,Z6829,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z6985,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4709 u124 124),Z7639,(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5339,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z6182,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4018 u78 78),Z7125,(R Z279 u78 78)⟩,⟨Z1185,(R (R Z4802 u78 78) u103 103),Z1185,Z1185⟩,⟨(R u121 Z2126 121),(R Z5507 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4254,Z7272,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1367 u31 31),Z5065,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u15 Z2420 15),(R (R Z5717 u103 103) u107 107),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6742,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4491,Z7424,(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5192,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2674,Z5871,Z2674,Z2674⟩,⟨Z3547,Z6872,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,Z7025,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4725 u124 124),Z7683,(R u117 Z1064 117)⟩,⟨Z1954,Z5403,Z1954,Z1954⟩,⟨(R u117 Z2845 117),Z6242,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,Z7176,(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R Z4824 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2212 u44 44),(R Z5557 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3001 57),Z6526,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z644,Z4310,Z7300,Z644⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5747 u103 103) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z6766,Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z4540 u103 103),Z7462,Z888⟩,⟨(R u96 Z1643 96),(R Z5232 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2718 u100 100) u124 124),Z5998,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,⟨Z3583,Z6902,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,Z7053,(R u68 Z164 68)⟩,⟨Z1113,(R Z4763 u78 78),Z7756,Z1113⟩,⟨Z1978,Z5423,Z1978,Z1978⟩,⟨(R Z2906 u128 128),Z6306,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4172,Z7198,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z4858 u78 78) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z5584 u124 124),Z2336,Z2336⟩,⟨(R Z3076 u44 44),Z6618,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z661,Z4355,Z7341,Z661⟩,⟨(R Z1471 u31 31),Z5134,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2601,(R (R Z5811 u107 107) u124 124),Z2601,Z2601⟩,⟨Z3424,Z6791,Z3424,Z3424⟩⟩,⟨⟨Z917,(R Z4614 u107 107),Z7506,Z917⟩,⟨(R u106 Z1743 106),(R Z5283 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),Z6050,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3639,Z6922,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z6956,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4686,Z7582,(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z5319,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z6126,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,(R Z3984 u78 78),Z7091,Z248⟩,⟨(R Z1155 u31 31),(R Z4787 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2072,Z5487,Z2072,Z2072⟩,⟨(R u121 Z2932 121),Z6394,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4230,Z7241,(R Z462 u42 42)⟩,⟨Z1335,(R Z4897 u78 78),Z1335,Z1335⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5694,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3209,Z6721,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z716 15),Z4406,Z7399,(R u15 Z716 15)⟩,⟨(R u96 Z1527 96),Z5179,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2661,Z5859,Z2661,Z2661⟩,⟨Z3501,Z6836,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,Z6990,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z4713,Z7646,(R u68 Z1016 68)⟩,⟨Z1925,Z5362,Z1925,Z1925⟩,⟨(R u53 Z2809 53),Z6194,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z291,(R Z4032 u78 78),Z7134,Z291⟩,⟨(R Z1206 u32 32),(R Z4809 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5528,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u57 Z2950 57),Z6466,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4270 u103 103),Z7279,(R u4 Z554 4)⟩,⟨(R u95 Z1373 95),Z5072,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u112 (R u108 Z2481 108) 112),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3323,Z6748,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4499,Z7432,(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5206,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2679,Z5958,Z2679,Z2679⟩,⟨Z3563,Z6885,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,Z7037,(R u4 Z145 4)⟩,⟨Z1076,Z4729,Z7691,Z1076⟩,⟨Z1962,Z5408,Z1962,Z1962⟩,⟨(R u64 Z2868 64),Z6254,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4136,Z7181,(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z4841 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2299,Z5564,Z2299,Z2299⟩,⟨(R u57 Z3011 57),Z6542,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4316,Z7305,(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1415 u32 32),(R Z5099 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5751 u103 103) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,Z6773,Z3376,Z3376⟩⟩,⟨⟨Z895,(R Z4546 u103 103),Z7470,Z895⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5249 u107 107),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u53 Z2724 53),Z6016,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3591,Z6907,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3877,Z7062,Z175⟩,⟨Z1119,(R Z4767 u78 78),Z7766,Z1119⟩,⟨Z1990,(R Z5428 u124 124),Z1990,Z1990⟩,⟨(R Z2910 u128 128),Z6322,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4180 u124 124),Z7205,(R u1 Z389 1)⟩,⟨Z1299,(R (R (R Z4873 u78 78) u107 107) u124 124),Z1299,Z1299⟩,⟨Z2346,(R Z5655 u103 103),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6642,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z665,(R Z4359 u124 124),Z7351,Z665⟩,⟨Z1479,(R (R Z5139 u103 103) u107 107),Z1479,Z1479⟩,⟨Z2609,(R (R Z5815 u107 107) u124 124),Z2609,Z2609⟩,⟨Z3462,Z6798,Z3462,Z3462⟩⟩,⟨⟨Z938,Z4628,Z7516,Z938⟩,⟨(R Z1761 u100 100),Z5290,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2744 117),Z6062,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,Z6928,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z6965,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4694,Z7594,(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z5326,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z6142,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z253,(R Z3990 u78 78),Z7108,Z253⟩,⟨Z1161,(R Z4793 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z5499,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z6410,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4238,Z7246,(R (R Z487 u76 76) u78 78)⟩,⟨Z1339,(R (R Z4901 u78 78) u124 124),Z1339,Z1339⟩,⟨Z2412,(R Z5699 u124 124),Z2412,Z2412⟩,⟨(R Z3237 u31 31),Z6732,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4414,Z7405,(R (R u15 Z728 15) u31 31)⟩,⟨Z1533,Z5183,Z1533,Z1533⟩,⟨Z2666,(R Z5863 u124 124),Z2666,Z2666⟩,⟨Z3531,Z6844,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3791,Z7009,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4717,Z7661,(R u53 Z1032 53)⟩,⟨Z1935,(R Z5371 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2819 53),Z6218,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R (R Z4038 u78 78) u124 124),Z7156,Z304⟩,⟨Z1212,(R Z4814 u78 78),Z1212,Z1212⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5534 u103 103),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u121 Z2977 121),Z6484,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,Z4290,Z7288,Z599⟩,⟨Z1377,(R Z5079 u107 107),Z1377,Z1377⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z5728 u103 103),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3337,Z6754,Z3337,Z3337⟩⟩,⟨⟨Z864,Z4506,Z7440,Z864⟩,⟨(R u95 Z1597 95),Z5220,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2691,Z5970,Z2691,Z2691⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,Z7042,(R u4 Z154 4)⟩,⟨Z1090,(R Z4752 u78 78),Z7706,Z1090⟩,⟨Z1968,(R Z5412 u124 124),Z1968,Z1968⟩,⟨Z2878,Z6278,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R Z4148 u103 103),Z7186,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4848 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z5576,Z2319,Z2319⟩,⟨(R u57 Z3015 57),Z6554,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z653,(R Z4334 u107 107),Z7321,Z653⟩,⟨(R u96 Z1421 96),Z5109,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2576,(R Z5794 u107 107),Z2576,Z2576⟩,⟨Z3384,Z6781,Z3384,Z3384⟩⟩,⟨⟨Z903,(R Z4598 u107 107),Z7477,Z903⟩,⟨(R u65 Z1698 65),(R Z5255 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),Z6030,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,Z6913,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3881,Z7068,(R u65 Z202 65)⟩,⟨Z1124,(R Z4772 u78 78),Z7819,Z1124⟩,⟨Z2001,Z5446,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z6338,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4188,Z7216,(R u65 Z418 65)⟩,⟨Z1310,(R Z4879 u78 78),Z1310,Z1310⟩,⟨Z2357,(R Z5672 u107 107),Z2357,Z2357⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6662,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,Z4366,Z7359,Z669⟩,⟨Z1500,(R Z5157 u107 107),Z1500,Z1500⟩,⟨Z2623,Z5827,Z2623,Z2623⟩,⟨Z3467,Z6814,Z3467,Z3467⟩⟩,⟨⟨Z952,(R Z4640 u124 124),Z7528,Z952⟩,⟨Z1773,Z5302,Z1773,Z1773⟩,⟨(R u117 Z2749 117),Z6078,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3684,Z6934,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,Z6940,(R u1 Z9 1)⟩,⟨Z967,Z4674,Z7567,Z967⟩,⟨(R (R Z1814 u100 100) u103 103),Z5308,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2754 53),Z6094,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,Z7076,(R u65 Z213 65)⟩,⟨Z1129,(R Z4779 u78 78),Z7840,Z1129⟩,⟨Z2036,(R Z5463 u103 103),Z2036,Z2036⟩,⟨(R u57 Z2922 57),Z6358,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,Z7227,(R u65 Z428 65)⟩,⟨Z1317,(R Z4890 u78 78),Z1317,Z1317⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5678 u107 107),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u64 Z3173 64),Z6702,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z676,(R Z4388 u107 107),Z7384,Z676⟩,⟨Z1509,(R Z5164 u107 107),Z1509,Z1509⟩,⟨Z2645,(R Z5835 u124 124),Z2645,Z2645⟩,⟨Z3488,Z6825,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z6979,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4704,Z7633,(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5336,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),Z6170,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4008 u78 78) u103 103),Z7118,(R Z275 u78 78)⟩,⟨(R u95 Z1175 95),(R Z4798 u78 78),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5504,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2942 121),Z6441,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,Z4248,Z7265,Z517⟩,⟨(R Z1364 u31 31),Z5059,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u15 Z2417 15),(R Z5705 u124 124),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 Z3266 64),Z6738,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z759 15),Z4482,Z7419,(R u15 Z759 15)⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨Z2671,Z5868,Z2671,Z2671⟩,⟨Z3542,Z6867,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,Z7020,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4722 u124 124),Z7675,(R u117 Z1056 117)⟩,⟨Z1945,(R Z5394 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2834 117),Z6234,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z334,(R Z4047 u78 78),Z7168,Z334⟩,⟨Z1218,(R Z4821 u78 78),Z1218,Z1218⟩,⟨Z2204,(R Z5554 u107 107),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6510,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4304 u124 124),Z7296,(R u15 Z612 15)⟩,⟨(R u95 Z1386 95),Z5086,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5741 u103 103),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3353,Z6762,Z3353,Z3353⟩⟩,⟨⟨Z882,(R Z4530 u103 103),Z7450,Z882⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5229,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2715 u100 100),Z5986,(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3579,Z6898,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3861,Z7049,(R u68 Z159 68)⟩,⟨Z1105,(R (R Z4759 u78 78) u107 107),Z7727,Z1105⟩,⟨Z1974,Z5417,Z1974,Z1974⟩,⟨Z2898,Z6294,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z372 68),Z4166,Z7194,(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z4855 u78 78) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2328,(R Z5581 u124 124),Z2328,Z2328⟩,⟨(R u64 Z3059 64),Z6602,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z658,Z4352,Z7337,Z658⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2598,(R Z5807 u107 107),Z2598,Z2598⟩,⟨Z3417,Z6787,Z3417,Z3417⟩⟩,⟨⟨Z914,(R (R Z4610 u107 107) u124 124),Z7491,Z914⟩,⟨(R Z1734 u42 42),(R Z5277 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),Z6042,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3633,Z6919,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z6946,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4680,Z7576,(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5312,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z6114,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z3978 u78 78),Z7083,Z225⟩,⟨(R Z1151 u31 31),(R Z4783 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2056 u48 48),(R Z5480 u107 107),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2929 57),Z6378,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,(R Z4220 u107 107),Z7235,Z440⟩,⟨Z1326,(R Z4894 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2379 106),Z5685,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3206 u128 128),Z6716,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4400,Z7393,(R u15 Z710 15)⟩,⟨Z1519,Z5170,Z1519,Z1519⟩,⟨Z2656,Z5856,Z2656,Z2656⟩,⟨Z3496,Z6831,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z6986,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4710 u124 124),Z7640,(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z5354 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z6185,Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),(R Z4019 u78 78),Z7126,(R Z280 u78 78)⟩,⟨Z1186,(R (R Z4804 u78 78) u107 107),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z5508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z6454,Z2946,Z2946⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4256,Z7274,(R (R Z545 u79 79) u107 107)⟩,⟨(R u95 Z1368 95),Z5067,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u15 Z2421 15),(R (R Z5719 u103 103) u107 107),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6744,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4492,Z7428,(R u1 Z814 1)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5194,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2675,(R Z5872 u124 124),Z2675,Z2675⟩,⟨Z3548,Z6878,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,Z7031,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4726 u124 124),Z7685,(R u117 Z1067 117)⟩,⟨Z1957,Z5404,Z1957,Z1957⟩,⟨(R u117 Z2847 117),Z6246,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4130,Z7177,(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),(R Z4825 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2214 u44 44),Z5561,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3002 57),Z6537,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z645,Z4311,Z7301,Z645⟩,⟨Z1398,Z5094,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5748 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,Z6767,Z3372,Z3372⟩⟩,⟨⟨Z889,(R (R Z4542 u103 103) u124 124),Z7464,Z889⟩,⟨(R u96 Z1644 96),Z5233,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2721 53),Z6002,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3585,Z6904,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,Z7056,(R u68 Z166 68)⟩,⟨Z1114,(R Z4764 u78 78),Z7757,Z1114⟩,⟨Z1982,Z5425,Z1982,Z1982⟩,⟨(R Z2907 u128 128),Z6309,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4174,Z7199,(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z4868 u78 78) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,(R Z5585 u124 124),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6622,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z662,Z4356,Z7343,Z662⟩,⟨Z1472,(R Z5135 u124 124),Z1472,Z1472⟩,⟨Z2602,(R Z5812 u107 107),Z2602,Z2602⟩,⟨Z3427,Z6794,Z3427,Z3427⟩⟩,⟨⟨Z928,(R Z4616 u107 107),Z7508,Z928⟩,⟨Z1744,Z5287,Z1744,Z1744⟩,⟨(R u117 Z2741 117),Z6054,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,Z6924,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z6960,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4688,Z7584,(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5323,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6129,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,(R Z3986 u78 78),Z7096,Z249⟩,⟨Z1156,(R (R Z4788 u78 78) u103 103),Z1156,Z1156⟩,⟨(R u112 Z2076 112),Z5494,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),Z6402,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4234,Z7242,(R Z464 u42 42)⟩,⟨Z1336,(R (R Z4898 u78 78) u124 124),Z1336,Z1336⟩,⟨(R u112 Z2388 112),(R Z5695 u124 124),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3211,Z6725,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z718 15),Z4408,Z7400,(R u15 Z718 15)⟩,⟨(R u96 Z1528 96),(R Z5180 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2662,(R Z5860 u124 124),Z2662,Z2662⟩,⟨Z3505,Z6837,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,Z6995,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,Z4714,Z7648,Z1018⟩,⟨Z1929,(R Z5368 u103 103),Z1929,Z1929⟩,⟨(R u53 Z2810 53),Z6202,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4034 u78 78),Z7135,(R u15 Z296 15)⟩,⟨(R Z1207 u32 32),(R (R Z4810 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5529 u124 124),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u57 Z2951 57),Z6470,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4272 u103 103),Z7280,(R u4 Z557 4)⟩,⟨(R u95 Z1374 95),Z5074,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u112 Z2482 112),(R (R Z5723 u103 103) u107 107),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3325,Z6749,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),Z4500,Z7434,(R u65 Z849 65)⟩,⟨(R u95 Z1590 95),Z5207,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2680,Z5962,Z2680,Z2680⟩,⟨Z3564,Z6886,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3835,Z7038,(R u4 Z149 4)⟩,⟨Z1079,Z4730,Z7693,Z1079⟩,⟨Z1963,(R Z5409 u124 124),Z1963,Z1963⟩,⟨(R u64 Z2874 64),Z6262,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4142,Z7182,(R u4 Z351 4)⟩,⟨Z1231,(R Z4845 u78 78),Z1231,Z1231⟩,⟨Z2313,Z5565,Z2313,Z2313⟩,⟨(R u57 Z3012 57),Z6545,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4322,Z7310,(R (R Z649 u78 78) u79 79)⟩,⟨Z1418,Z5100,Z1418,Z1418⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5752 u103 103),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z6775,Z3378,Z3378⟩⟩,⟨⟨Z897,(R Z4547 u103 103),Z7472,Z897⟩,⟨(R u1 Z1663 1),Z5250,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z6018,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3593,Z6909,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,Z7064,(R u1 Z176 1)⟩,⟨Z1121,(R Z4768 u78 78),Z7805,Z1121⟩,⟨Z1995,Z5429,Z1995,Z1995⟩,⟨(R Z2911 u128 128),Z6326,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4182,Z7211,(R u1 Z392 1)⟩,⟨Z1300,(R (R Z4874 u78 78) u107 107),Z1300,Z1300⟩,⟨Z2347,(R Z5659 u103 103),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6646,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,(R Z4360 u124 124),Z7355,Z666⟩,⟨(R u95 Z1485 95),(R Z5142 u103 103),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2610,(R Z5816 u107 107),Z2610,Z2610⟩,⟨Z3463,Z6800,Z3463,Z3463⟩⟩,⟨⟨Z940,Z4632,Z7518,Z940⟩,⟨Z1765,Z5291,Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z6069,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,Z6929,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z6967,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z4696,Z7595,(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R Z5329 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),Z6146,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z254,(R Z3992 u78 78),Z7112,Z254⟩,⟨(R u95 Z1163 95),(R Z4794 u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u57 Z2097 57),(R Z5500 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),Z6418,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4240,Z7251,Z493⟩,⟨Z1340,(R (R Z4902 u78 78) u124 124),Z1340,Z1340⟩,⟨Z2413,Z5700,Z2413,Z2413⟩,⟨(R u95 Z3256 95),Z6733,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4416,Z7408,(R (R u15 Z729 15) u31 31)⟩,⟨Z1535,Z5185,Z1535,Z1535⟩,⟨Z2667,Z5864,Z2667,Z2667⟩,⟨Z3534,Z6845,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3792,Z7012,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z4718,Z7663,(R u53 Z1038 53)⟩,⟨Z1937,(R Z5386 u107 107),Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z6220,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4040 u78 78) u124 124),Z7159,(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),(R (R Z4815 u78 78) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5537 u103 103),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6486,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4294,Z7290,(R u15 Z602 15)⟩,⟨(R u95 Z1379 95),Z5080,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2489 112),(R (R Z5729 u103 103) u124 124),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3339,Z6757,Z3339,Z3339⟩⟩,⟨⟨Z869,Z4510,Z7441,Z869⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5223,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2693,Z5972,Z2693,Z2693⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3841,Z7043,(R u4 Z155 4)⟩,⟨Z1093,(R Z4753 u78 78),Z7708,Z1093⟩,⟨Z1969,Z5413,Z1969,Z1969⟩,⟨(R u64 Z2879 64),Z6280,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4156 u107 107),Z7189,(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,Z5577,Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z6557,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z654,(R Z4336 u107 107),Z7328,Z654⟩,⟨Z1422,Z5110,Z1422,Z1422⟩,⟨Z2581,(R Z5795 u107 107),Z2581,Z2581⟩,⟨Z3388,Z6782,Z3388,Z3388⟩⟩,⟨⟨Z905,(R Z4604 u107 107),Z7483,Z905⟩,⟨(R u65 Z1700 65),Z5256,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z6033,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3603,Z6914,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3882,Z7070,(R u65 Z206 65)⟩,⟨Z1125,(R (R Z4773 u78 78) u103 103),Z7827,Z1125⟩,⟨Z2002,Z5450,Z2002,Z2002⟩,⟨(R u57 Z2918 57),Z6340,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4190,Z7221,(R u65 Z421 65)⟩,⟨Z1311,(R (R Z4880 u78 78) u124 124),Z1311,Z1311⟩,⟨Z2358,(R Z5674 u107 107),Z2358,Z2358⟩,⟨Z3158,Z6666,Z3158,Z3158⟩⟩,⟨⟨Z670,Z4368,Z7360,Z670⟩,⟨Z1505,(R Z5159 u107 107),Z1505,Z1505⟩,⟨Z2634,Z5828,Z2634,Z2634⟩,⟨Z3470,Z6818,Z3470,Z3470⟩⟩,⟨⟨Z958,Z4642,Z7540,Z958⟩,⟨Z1782,Z5303,Z1782,Z1782⟩,⟨(R u117 Z2750 117),Z6086,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3686,Z6935,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z6942,(R u1 Z12 1)⟩,⟨Z968,Z4676,Z7568,Z968⟩,⟨(R (R Z1815 u100 100) u107 107),Z5309,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u53 Z2755 53),Z6102,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3889,Z7078,(R u65 Z214 65)⟩,⟨Z1130,(R Z4780 u78 78),Z7849,Z1130⟩,⟨(R Z2052 u48 48),(R Z5477 u107 107),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2926 57),Z6361,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,Z7228,(R u65 Z430 65)⟩,⟨Z1320,(R (R Z4891 u78 78) u124 124),Z1320,Z1320⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z5679 u107 107),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u64 Z3174 64),Z6713,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4390,Z7385,(R u15 Z706 15)⟩,⟨Z1510,Z5166,Z1510,Z1510⟩,⟨Z2646,(R Z5836 u124 124),Z2646,Z2646⟩,⟨Z3489,Z6826,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z6980,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4706,Z7636,(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R Z5337 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6174,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4016 u78 78) u107 107),Z7122,(R Z276 u78 78)⟩,⟨Z1178,(R Z4799 u78 78),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5505,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2943 121),Z6442,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4250,Z7268,(R (R Z540 u76 76) u79 79)⟩,⟨Z1365,(R Z5062 u103 103),Z1365,Z1365⟩,⟨Z2418,(R Z5706 u124 124),Z2418,Z2418⟩,⟨(R u64 Z3269 64),Z6740,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z760 15),Z4484,Z7421,(R u15 Z760 15)⟩,⟨(R Z1551 u78 78),(R Z5190 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2672,(R Z5869 u124 124),Z2672,Z2672⟩,⟨Z3543,Z6870,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3805,Z7023,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4723 u124 124),Z7676,(R u117 Z1058 117)⟩,⟨Z1948,Z5395,Z1948,Z1948⟩,⟨(R u117 Z2836 117),Z6236,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4048 u78 78),Z7173,(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R Z4822 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2207,(R Z5555 u107 107),Z2207,Z2207⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z613 15),Z4306,Z7297,(R u15 Z613 15)⟩,⟨Z1387,Z5087,Z1387,Z1387⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z5742 u103 103),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3355,Z6764,Z3355,Z3355⟩⟩,⟨⟨Z885,(R Z4536 u103 103),Z7451,Z885⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5230,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2716 u100 100) u124 124),Z5989,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3581,Z6899,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,Z7050,(R u68 Z160 68)⟩,⟨Z1108,(R Z4760 u78 78),Z7742,Z1108⟩,⟨Z1975,(R Z5420 u103 103),Z1975,Z1975⟩,⟨Z2901,Z6298,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z373 68),Z4167,Z7195,(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z5582,Z2330,Z2330⟩,⟨(R u64 Z3065 64),Z6606,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z659,Z4353,Z7339,Z659⟩,⟨(R Z1469 u31 31),(R Z5129 u107 107),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2599,(R (R Z5808 u107 107) u124 124),Z2599,Z2599⟩,⟨Z3418,Z6789,Z3418,Z3418⟩⟩,⟨⟨Z915,(R (R Z4611 u107 107) u124 124),Z7501,Z915⟩,⟨Z1735,(R Z5281 u107 107),Z1735,Z1735⟩,⟨(R u117 Z2738 117),Z6044,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3635,Z6920,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z6953,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4682 u124 124),Z7578,(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5313,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z6118,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,(R Z3980 u78 78),Z7085,Z228⟩,⟨(R Z1153 u31 31),(R Z4784 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 Z2070 112),Z5484,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2930 121),Z6386,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z452,Z4222,Z7236,Z452⟩,⟨Z1328,(R (R Z4895 u78 78) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2380 106),Z5686,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3207 u128 128),Z6719,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4402,Z7395,(R u15 Z712 15)⟩,⟨Z1520,Z5171,Z1520,Z1520⟩,⟨Z2658,(R Z5857 u124 124),Z2658,Z2658⟩,⟨Z3498,Z6833,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z6988,Z35⟩,⟨(R u68 Z1013 68),(R Z4711 u124 124),Z7641,(R u68 Z1013 68)⟩,⟨(R Z1919 u103 103),Z5359,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2807 53),Z6190,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R Z4020 u78 78),Z7131,Z281⟩,⟨(R Z1203 u32 32),(R Z4805 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5523 u107 107),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u57 Z2947 57),Z6456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4258,Z7275,(R u4 Z548 4)⟩,⟨Z1370,(R Z5070 u124 124),Z1370,Z1370⟩,⟨(R u112 Z2430 112),(R (R Z5720 u103 103) u107 107),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3317,Z6745,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4496,Z7430,(R u65 Z840 65)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5197 u103 103),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2677,Z5914,Z2677,Z2677⟩,⟨Z3550,Z6879,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,Z7032,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4727 u124 124),Z7689,(R u117 Z1069 117)⟩,⟨Z1959,(R Z5405 u124 124),Z1959,Z1959⟩,⟨(R Z2857 u103 103),Z6250,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z345 4),Z4132,Z7178,(R u4 Z345 4)⟩,⟨Z1224,(R (R Z4838 u78 78) u103 103),Z1224,Z1224⟩,⟨Z2215,Z5562,Z2215,Z2215⟩,⟨(R u57 Z3003 57),Z6538,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4312,Z7303,(R (R Z646 u78 78) u79 79)⟩,⟨Z1403,Z5096,Z1403,Z1403⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5749 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,Z6768,Z3373,Z3373⟩⟩,⟨⟨Z890,(R (R Z4544 u103 103) u124 124),Z7465,Z890⟩,⟨(R u96 Z1646 96),Z5234,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2722 53),Z6006,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,Z6905,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,Z7057,(R u68 Z169 68)⟩,⟨Z1115,(R (R Z4765 u78 78) u124 124),Z7763,Z1115⟩,⟨Z1984,Z5426,Z1984,Z1984⟩,⟨Z2908,Z6310,Z2908,Z2908⟩⟩,⟨⟨Z384,Z4175,Z7200,Z384⟩,⟨Z1288,(R (R Z4871 u78 78) u107 107),Z1288,Z1288⟩,⟨Z2344,Z5586,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6630,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,(R Z4357 u124 124),Z7349,Z663⟩,⟨(R Z1473 u31 31),Z5136,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2607,(R Z5813 u107 107),Z2607,Z2607⟩,⟨Z3456,Z6795,Z3456,Z3456⟩⟩,⟨⟨Z930,(R Z4620 u107 107),Z7509,Z930⟩,⟨(R u106 Z1746 106),Z5288,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2742 117),Z6058,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3647,Z6925,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z6961,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4690,Z7586,(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R Z5324 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6130,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,(R Z3987 u78 78),Z7103,Z250⟩,⟨Z1158,(R (R Z4790 u78 78) u107 107),Z1158,Z1158⟩,⟨(R (R Z2079 u100 100) u103 103),Z5495,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2934 121),Z6406,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4236,Z7244,(R Z466 u42 42)⟩,⟨Z1337,(R Z4899 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2391 106),Z5697,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u64 Z3216 64),Z6727,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4410 u124 124),Z7401,(R u15 Z720 15)⟩,⟨(R u96 Z1530 96),Z5181,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2663,(R Z5861 u124 124),Z2663,Z2663⟩,⟨Z3527,Z6840,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,Z6997,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4715,Z7649,Z1023⟩,⟨Z1931,(R Z5369 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z6206,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z297,(R Z4035 u78 78),Z7154,Z297⟩,⟨(R Z1208 u32 32),(R Z4811 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5531,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u57 Z2953 57),Z6478,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4278 u107 107),Z7281,(R u4 Z560 4)⟩,⟨Z1375,Z5076,Z1375,Z1375⟩,⟨(R u112 Z2484 112),(R (R Z5724 u103 103) u107 107),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3331,Z6751,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),(R Z4502 u124 124),Z7437,(R u65 Z851 65)⟩,⟨(R u95 Z1592 95),Z5208,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2689,Z5966,Z2689,Z2689⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,Z7039,(R u4 Z152 4)⟩,⟨Z1087,Z4732,Z7694,Z1087⟩,⟨Z1965,Z5410,Z1965,Z1965⟩,⟨(R u64 Z2876 64),Z6266,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4143,Z7184,(R u4 Z352 4)⟩,⟨Z1235,(R (R Z4846 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2316,Z5573,Z2316,Z2316⟩,⟨(R u57 Z3013 57),Z6546,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4324,Z7316,(R Z650 u78 78)⟩,⟨(R Z1419 u32 32),Z5101,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5792 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,Z6776,Z3380,Z3380⟩⟩,⟨⟨Z899,(R Z4548 u103 103),Z7475,Z899⟩,⟨(R u1 Z1668 1),Z5253,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2726 53),Z6020,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3594,Z6910,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3879,Z7065,(R u1 Z180 1)⟩,⟨Z1122,(R Z4769 u78 78),Z7806,Z1122⟩,⟨Z1996,Z5430,Z1996,Z1996⟩,⟨(R u57 Z2914 57),Z6334,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4184,Z7212,(R u1 Z398 1)⟩,⟨Z1302,(R (R Z4875 u78 78) u107 107),Z1302,Z1302⟩,⟨Z2348,(R Z5661 u103 103),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6647,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z667,Z4362,Z7356,Z667⟩,⟨(R u95 Z1487 95),(R Z5144 u103 103),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2611,Z5824,Z2611,Z2611⟩,⟨Z3464,Z6802,Z3464,Z3464⟩⟩,⟨⟨Z941,Z4634,Z7525,Z941⟩,⟨Z1770,Z5299,Z1770,Z1770⟩,⟨(R u117 Z2747 117),Z6070,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3682,Z6930,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,Z6972,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4698 u124 124),Z7621,(R u4 Z990 4)⟩,⟨(R u53 Z1883 53),(R Z5331 u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2783 117),Z6154,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z257,(R Z3994 u78 78),Z7114,Z257⟩,⟨Z1165,(R Z4795 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2099 57),Z5501,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2939 121),Z6422,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4242 u124 124),Z7253,(R u15 Z500 15)⟩,⟨Z1341,(R Z4903 u78 78),Z1341,Z1341⟩,⟨(R u15 Z2414 15),(R Z5702 u124 124),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u95 Z3257 95),Z6734,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4418,Z7411,(R (R u15 Z730 15) u31 31)⟩,⟨(R u96 Z1537 96),Z5186,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2668,Z5865,Z2668,Z2668⟩,⟨Z3538,Z6846,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,Z7013,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z4719,Z7665,(R u53 Z1041 53)⟩,⟨Z1938,(R (R Z5387 u107 107) u124 124),Z1938,Z1938⟩,⟨(R u53 Z2821 53),Z6222,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4042 u78 78),Z7160,(R (R Z329 u79 79) u103 103)⟩,⟨Z1215,(R (R Z4817 u78 78) u107 107),Z1215,Z1215⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5538 u103 103),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u121 Z2979 121),Z6493,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4298,Z7293,(R u15 Z603 15)⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z5730 u103 103),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3341,Z6758,Z3341,Z3341⟩⟩,⟨⟨Z871,Z4512,Z7445,Z871⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5224 u103 103),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2699,Z5974,Z2699,Z2699⟩,⟨Z3575,Z6894,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,Z7045,(R u4 Z156 4)⟩,⟨Z1098,(R Z4754 u78 78),Z7715,Z1098⟩,⟨Z1971,Z5414,Z1971,Z1971⟩,⟨Z2892,Z6282,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z366 68),Z4158,Z7190,(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),(R (R Z4851 u78 78) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2321,(R Z5578 u124 124),Z2321,Z2321⟩,⟨(R u121 Z3038 121),Z6558,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z655,Z4338,Z7329,Z655⟩,⟨(R u96 Z1425 96),Z5111,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2582,(R Z5803 u107 107),Z2582,Z2582⟩,⟨Z3412,Z6783,Z3412,Z3412⟩⟩,⟨⟨Z908,(R Z4606 u107 107),Z7484,Z908⟩,⟨Z1706,Z5257,Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6034,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3613,Z6915,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3883,Z7071,(R u65 Z207 65)⟩,⟨Z1126,(R (R Z4775 u78 78) u107 107),Z7830,Z1126⟩,⟨Z2003,Z5452,Z2003,Z2003⟩,⟨(R u57 Z2919 57),Z6342,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4194,Z7223,(R u65 Z422 65)⟩,⟨Z1313,(R Z4881 u78 78),Z1313,Z1313⟩,⟨Z2368,(R Z5675 u107 107),Z2368,Z2368⟩,⟨(R u64 Z3170 64),Z6690,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z671,Z4376,Z7373,Z671⟩,⟨Z1506,(R Z5161 u107 107),Z1506,Z1506⟩,⟨Z2635,(R Z5832 u124 124),Z2635,Z2635⟩,⟨Z3471,Z6819,Z3471,Z3471⟩⟩,⟨⟨Z961,Z4644,Z7543,Z961⟩,⟨Z1787,Z5305,Z1787,Z1787⟩,⟨(R u117 Z2751 117),Z6088,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3690,Z6936,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36317 ok36317)
