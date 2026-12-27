import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s36330 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195205) (lf 122059750539284) (lf 90119)) (node (lf 8191210140627843072142) (lf 1117010363385823239) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441185969377509408) (lf 1144013269855109172) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1663147) (lf 1022418280415428628) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 3359091) (lf 6789194540624220913696) (lf 1384601)) (node (lf 15637815465) (lf 783713201681711134) (lf 15637815465) (lf 15637815465)) (node (lf 12322920480632667160590) (lf 1116994970491748410) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 114361021259824) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 86869740339207) (lf 1153025969352065062) (lf 10134659219)) (node (lf 3288719377) (lf 1144001175227154462) (lf 3288719377) (lf 3288719377)) (node (lf 12691792317210438467608) (lf 1144039658134208590) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238713) (lf 6493920523659648335884) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671579275) (lf 102263641866298) (lf 140751985410136) (lf 10671579275)) (node (lf 1107986675349635222) (lf 1026916379263713326) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076870067985174806694) (lf 1117024657037197408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 7231952417295469838350) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3490127) (lf 936838892513165334) (lf 1597575)) (node (lf 12013854883) (lf 9060712538) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 102259816497210) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 1022435872735952918) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3391869) (lf 122058408460320) (lf 11476885643)) (node (lf 12550758563) (lf 810734800788160542) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 1117010363385823308) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 138001461510206) (lf 1859763) (lf 1859763))) (node (node (lf 1220755) (lf 963865986695086126) (lf 114361827196976) (lf 1220755)) (node (lf 3557187603) (lf 1080950780309930014) (lf 3557187603) (lf 3557187603)) (node (lf 12765696388194831515674) (lf 117656066408534) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 1153018271025725452) (lf 2089211) (lf 2089211))) (node (node (lf 1548443) (lf 117656670355532) (lf 140751448604740) (lf 1548443)) (node (lf 1116994424494424216) (lf 1080959576402952238) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66528037642313) (lf 9372026979807314968678) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162395) (lf 1153040261392826382) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3539291) (lf 122059750555670) (lf 1613957)) (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 102262903521338) (lf 4899528773) (lf 4899528773)) (node (lf 1657386792662171696) (lf 882793496149786656) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87420906365067) (lf 117656804573189) (lf 1153040262600785952) (lf 87420906365067)) (node (lf 1062952877562298508) (lf 9371783745845017919518) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 2007237) (lf 125352647884876) (lf 2007237) (lf 2007237)) (node (lf 2023543) (lf 124809469526084) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1144009971924451374) (lf 140752387964976) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 7896044228741662457902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1859779) (lf 1080981566635507798) (lf 1859779) (lf 1859779)) (node (lf 141304358756543) (lf 936830095883141134) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18144022421519) (lf 117656670355534) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548475) (lf 98962086920244) (lf 1548475) (lf 1548475)) (node (lf 136904835899561) (lf 1022418279878557708) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 6493992585651732906004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3211625) (lf 140750106083354) (lf 335897)) (node (lf 3825541159) (lf 1117024657909678192) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1026922976333529146) (lf 1663051) (lf 1663051)) (node (lf 141303419117745) (lf 140752723410980) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715087) (lf 963857190602063902) (lf 936856485638996004) (lf 10805715087)) (node (lf 105015240155303) (lf 86869740732446) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976631495) (lf 1117010363385823310) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 17181573219) (lf 2023639) (lf 2023639))) (node (node (lf 10805780629) (lf 1116991671687872519) (lf 1044949475108126776) (lf 10805780629)) (node (lf 12416606375) (lf 95663552053294) (lf 12416606375) (lf 12416606375)) (node (lf 9003056068993060733092) (lf 1117019159478976602) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260675) (lf 7010483402019495477262) (lf 3260675) (lf 3260675))) (node (node (lf 105014166282383) (lf 139646433083399) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911243935) (lf 8412679166894570913844) (lf 105015911243935) (lf 105015911243935)) (node (lf 811083) (lf 1022407284896333838) (lf 811083) (lf 811083)) (node (lf 3522869) (lf 7231952420594004721684) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 140752387735572) (lf 155659)) (node (lf 2214846481) (lf 117656804884566) (lf 2214846481) (lf 2214846481)) (node (lf 13356277955) (lf 1026919679409291316) (lf 13356277955) (lf 13356277955)) (node (lf 8389533805) (lf 1022425976996937748) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 3539315) (lf 8560081971703559094304) (lf 1138699)) (node (lf 3154468899) (lf 783713203023888414) (lf 3154468899) (lf 3154468899)) (node (lf 16107839688) (lf 6443089996) (lf 16107839688) (lf 16107839688)) (node (lf 2056437) (lf 140754334122032) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1144001175226662919) (lf 122059750686758) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 1116979577060327454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711885015) (lf 1144040757645852750) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 1153002877862707212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008776339) (lf 1080966174076698682) (lf 1153029269497610302) (lf 102815008776339)) (node (lf 3825639465) (lf 95665833852974) (lf 3825639465) (lf 3825639465)) (node (lf 57731273498697) (lf 1144050653250650208) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293455) (lf 1153022669206519822) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3473751) (lf 1153018271696814102) (lf 1335443)) (node (lf 55528894308389) (lf 139647037456474) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1026922976333365306) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735119) (lf 124807187480602) (lf 8523735119) (lf 8523735119))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 936853186835628064) (lf 1206973497100812292)) (node (lf 11879669901) (lf 810734802667208734) (lf 11879669901) (lf 11879669901)) (node (lf 1777875) (lf 125351037190220) (lf 1777875) (lf 1777875)) (node (lf 8389599349) (lf 15235530940) (lf 8389599349) (lf 8389599349))) (node (node (lf 1482901) (lf 95666437881902) (lf 140750106263600) (lf 1482901)) (node (lf 12148170915) (lf 1144001175227432990) (lf 12148170915) (lf 12148170915)) (node (lf 139652943757470) (lf 1080981565830070358) (lf 139652943757470) (lf 139652943757470)) (node (lf 208915598884980) (lf 1153022669072302092) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12684894349) (lf 125353251864652) (lf 1153040265150922822) (lf 12684894349)) (node (lf 11585104751532957909018) (lf 1144009971320455214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108807751488355205353373736) (lf 1117024657305698416) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408159) (lf 936831195797438484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 319495) (lf 3440993) (lf 846764701210902554) (lf 319495)) (node (lf 10847144907794660253702) (lf 1117018060974129252) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 132507192074449) (lf 1044959918857977888) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 711647915559436422) (lf 783713205506916382) (lf 936839992964333604) (lf 711647915559436422)) (node (lf 34637904994347) (lf 86867861667870) (lf 34637904994347) (lf 34637904994347)) (node (lf 1098997070428668052) (lf 1144040757645852748) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800679) (lf 124808530018374) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 98965106835508) (lf 122058408656952) (lf 3825410071)) (node (lf 103916265447589) (lf 8486340039101441851438) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731139018789) (lf 1144031961553010774) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099733975230) (lf 5903633721598635327502) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34636696870935) (lf 9060483150) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 1116991671688069172) (lf 4228341791) (lf 4228341791)) (node (lf 9150666052579048063144) (lf 1022425976460066828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 936838892378947604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1106053) (lf 3391851) (lf 1044949473094860826) (lf 1106053)) (node (lf 7046766629) (lf 1144046255204073477) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 102262903668794) (lf 6107553867) (lf 6107553867)) (node (lf 9445818464107209818288) (lf 1022424878693253158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456909) (lf 86870479028254) (lf 140751448342564) (lf 11879456909)) (node (lf 131403519221903) (lf 8412679154799943008286) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 126450683035726) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 124809469689944) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 1144013270459334708) (lf 882809993186279486) (lf 14563942553)) (node (lf 16577454265) (lf 1116988373153202222) (lf 16577454265) (lf 16577454265)) (node (lf 65427854647335) (lf 131949717749850) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 1153009475066789902) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 117656670437462) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325167) (lf 963869284625989684) (lf 17114325167) (lf 17114325167)) (node (lf 1958125) (lf 1022421578547707918) (lf 1958125) (lf 1958125)) (node (lf 3440955) (lf 855787293226024980) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 999883789738131478) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 6443188231) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 1035926878664048692) (lf 14161633475) (lf 14161633475)) (node (lf 8389501005) (lf 1044959918052671508) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885902347) (lf 3424633) (lf 7231952427191074488352) (lf 2885902347)) (node (lf 3959775243) (lf 9150368773764572102686) (lf 3959775243) (lf 3959775243)) (node (lf 131955422724240) (lf 136347495546956) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056439) (lf 114361558130744) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 837765192095219717) (lf 140752387883046) (lf 14161240211)) (node (lf 132503030849705) (lf 9150611968144450551838) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885001) (lf 136347764326478) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 846764700271378444) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797005) (lf 102263507877946) (lf 140751448555582) (lf 10805797005)) (node (lf 8120639529) (lf 1144009971320225838) (lf 8120639529) (lf 8120639529)) (node (lf 62129454243881) (lf 9371981942711529554020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 1153025967741452302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3227993) (lf 1153022669743390742) (lf 1089541)) (node (lf 10773348927599102173188) (lf 136348368306272) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 118210990497987) (lf 102262903504954) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114734831) (lf 140754333941786) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 3408255) (lf 1153025968949411872) (lf 1155211)) (node (lf 12685025421) (lf 7896044219945569435678) (lf 12685025421) (lf 12685025421)) (node (lf 1728661) (lf 8322236492) (lf 1728661) (lf 1728661)) (node (lf 8389566517) (lf 1022424880303865918) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 1080959577006932014) (lf 936856486444302384) (lf 10256777027746147745798)) (node (lf 1466515) (lf 7896017207143898185774) (lf 1466515) (lf 1466515)) (node (lf 193520556769312) (lf 8486529212276024311894) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832141422) (lf 936853185493450764) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1220749) (lf 136348368306252) (lf 140753059315816) (lf 1220749)) (node (lf 105016045559963) (lf 837768492777685044) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506789404873) (lf 1022395190134030348) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277089) (lf 8559982885914686996500) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1153009475872096282) (lf 1368199)) (node (lf 11745419427) (lf 1144039658738401380) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 9371909862027747311674) (lf 14564270279) (lf 14564270279)) (node (lf 141303419347177) (lf 1022413883442593828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 810734803271188510) (lf 1153018272636338212) (lf 1187857)) (node (lf 34637904994319) (lf 1144001175227039774) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104419557713788950) (lf 136347764326476) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 140752723689542) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 98965106933812) (lf 999903583229427768) (lf 5972893717)) (node (lf 103915996881045) (lf 9371783754641110941742) (lf 103915996881045) (lf 103915996881045)) (node (lf 107598678076773038304280612) (lf 136347495694426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304291852528) (lf 1153003977508569102) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 10551816850933027094542) (lf 131950321729614) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341855) (lf 98962086936628) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052578913616040) (lf 1044959917515800588) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522863) (lf 6789194534027151147028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646727) (lf 3285391) (lf 846766900636844064) (lf 1646727)) (node (lf 11342766245) (lf 136348368339064) (lf 11342766245) (lf 11342766245)) (node (lf 1495237412451287052) (lf 9371972912422530613306) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958563) (lf 1044959919260631078) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1026907585385365534) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 963857189998084126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 139646433181774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956300009) (lf 17181687907) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 32437673615379) (lf 102263641702458) (lf 1044939579771912254) (lf 32437673615379)) (node (lf 12013854871) (lf 963865984212058158) (lf 12013854871) (lf 12013854871)) (node (lf 131407277777063) (lf 139646433460314) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 1153011674090078222) (lf 3227913) (lf 3227913))) (node (node (lf 105014031999119) (lf 1026938371845161046) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228325425) (lf 1080962874132348980) (lf 4228325425) (lf 4228325425)) (node (lf 1941675) (lf 124808529559566) (lf 1941675) (lf 1941675)) (node (lf 3350935) (lf 1044938477575929876) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 7010483406417541988374) (lf 1597573)) (node (lf 88521290481808) (lf 131950455947354) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505183301) (lf 9372026952319524274228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 1022413882503069718) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3539321) (lf 1153022670414479392) (lf 13624254603)) (node (lf 1400971) (lf 810734799445983262) (lf 1400971) (lf 1400971)) (node (lf 5839151171) (lf 117654187327564) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 1044959920468590648) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 95666437718062) (lf 8560118009296671146032) (lf 10182836929063844724740)) (node (lf 1080961229026295952) (lf 9150620975343705309214) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547387064394) (lf 1026938369496268886) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1024123) (lf 936838891842076684) (lf 1024123) (lf 1024123))) (node (node (lf 12684845205) (lf 1144016568994218042) (lf 936857587298123844) (lf 12684845205)) (node (lf 12416622745) (lf 9371972905825460846638) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227529) (lf 1117018060235931748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211543) (lf 122059750490126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3391835) (lf 936853186164539414) (lf 565253)) (node (lf 12148088997) (lf 8322285575) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 102261024473146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718383) (lf 1022418281220735008) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863553039) (lf 3539327) (lf 122059750637600) (lf 43433863553039)) (node (lf 846773498378748044) (lf 8486340030305348829214) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1777813) (lf 8322285644) (lf 1777813) (lf 1777813)) (node (lf 16712114357) (lf 140754334236734) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 95665833492485) (lf 122059750768688) (lf 14429659287)) (node (lf 29140480991253) (lf 9150395804158429397038) (lf 29140480991253) (lf 29140480991253)) (node (lf 827491) (lf 9150621006130030886998) (lf 827491) (lf 827491)) (node (lf 14093884496544902529086) (lf 140751448145932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 8322121735) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 9150422829054728552500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136905372803301) (lf 1022405085738827788) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 936836693355659284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3359079) (lf 1153018271965249562) (lf 335877)) (node (lf 8486285992611741450374) (lf 126452763689062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1080966172667232314) (lf 15638012101) (lf 15638012101)) (node (lf 132507057660081) (lf 114360215953444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 86870344695838) (lf 114361827098660) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 1026907583170592798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 117654187327566) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 14899871843) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 1035926879268028468) (lf 936857586492817464) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 95663954690094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 128108474179749) (lf 1117018059967332442) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249009904) (lf 1153006176531857422) (lf 17249009904) (lf 17249009904))) (node (node (lf 122606352326811) (lf 8926494798) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216607263) (lf 98964368638004) (lf 69823216607263) (lf 69823216607263)) (node (lf 892971) (lf 1022399588314824718) (lf 892971) (lf 892971)) (node (lf 3375413) (lf 936845489448812564) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3457393) (lf 7305658338692754096160) (lf 1646725)) (node (lf 11879653541) (lf 139646903238780) (lf 11879653541) (lf 11879653541)) (node (lf 1495254455082844172) (lf 9371981919621785370682) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 974947) (lf 138001327194160) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1080950781048127518) (lf 8560118003799113007142) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 1035914782559649822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 8322285646) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 140754334580840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738707979) (lf 963872583899070522) (lf 140750777450566) (lf 50031738707979)) (node (lf 16577257623) (lf 9150548926545760272430) (lf 16577257623) (lf 16577257623)) (node (lf 9076870068535266394310) (lf 1144039658134208608) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 846773496498749454) (lf 3178765) (lf 3178765))) (node (node (lf 7010483411371519295630) (lf 1080981567239487574) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969377509408) (lf 1026919677798645812) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1958059) (lf 140752723230734) (lf 1958059) (lf 1958059)) (node (lf 3473729) (lf 1153025968144105492) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 1044949472692207636) (lf 155655)) (node (lf 8191210140077751713934) (lf 1117010364392734806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175925618933792) (lf 8486529193584326639668) (lf 175925618933792) (lf 175925618933792)) (node (lf 9224444023323630321834) (lf 124807187431444) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 3391859) (lf 846773497706709024) (lf 1646745)) (node (lf 15637881001) (lf 783713201815928862) (lf 15637881001) (lf 15637881001)) (node (lf 1504262753983479822) (lf 1144016568390221882) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 679987) (lf 124808529838128) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 86870479306782) (lf 936856485773213734) (lf 10403094675)) (node (lf 7583703087) (lf 1026907583170740254) (lf 7583703087) (lf 7583703087)) (node (lf 12691900403601495359512) (lf 1080990361923141710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 7231790286609372577804) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550660251) (lf 1026922978548154426) (lf 17181687996) (lf 12550660251)) (node (lf 1107989974287171734) (lf 1035923578652672046) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1908841) (lf 131949717749856) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 936849887092736014) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3539279) (lf 1153012774138593302) (lf 1204363)) (node (lf 8338730055520019054755) (lf 139646433181701) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 963872580610654266) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735143) (lf 124809469149206) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 3416479) (lf 1044938478381236256) (lf 13624369291)) (node (lf 12550758539) (lf 8412526032412612132894) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 117656066375756) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 124807724630084) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 963865983540641799) (lf 972880885416919088) (lf 12147925139)) (node (lf 3959840803) (lf 9372026940224896368670) (lf 3959840803) (lf 3959840803)) (node (lf 140202699579551) (lf 1144031961552732246) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056379) (lf 7231952416195958210572) (lf 2056379) (lf 2056379))) (node (node (lf 10805747853) (lf 117653516156935) (lf 140752388128836) (lf 10805747853)) (node (lf 1531963) (lf 9372026949020989390894) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 1117019159747559526) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195163) (lf 140752387686414) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3318163) (lf 140751448227862) (lf 1105927)) (node (lf 10846892702916925472774) (lf 1080989263820882020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 1144016568389845050) (lf 5973286983) (lf 5973286983)) (node (lf 1657386792662138928) (lf 1022425977802244128) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 96217938927759) (lf 117656670355463) (lf 1044957170078908448) (lf 96217938927759)) (node (lf 1062952877964951692) (lf 86866653708318) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1613973) (lf 1144039658134208588) (lf 1613973) (lf 1613973)) (node (lf 8523817079) (lf 1044959921273897028) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 837768495663366196) (lf 1153049059767681072) (lf 1253401)) (node (lf 11363716796102272647188) (lf 837765194242801710) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859747) (lf 9372026971011221946454) (lf 1859747) (lf 1859747)) (node (lf 140203773386943) (lf 999880490666328078) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 34636831121431) (lf 117656804573262) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548469) (lf 98962489573428) (lf 1548469) (lf 1548469)) (node (lf 136905372803273) (lf 124807187365900) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260711) (lf 6789140490831622602772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598041) (lf 3228009) (lf 936853186432974874) (lf 598041)) (node (lf 7046766631) (lf 1117024658043895920) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1035930175722487866) (lf 5302231115) (lf 5302231115)) (node (lf 9445818464107210014928) (lf 140754334023716) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456911) (lf 86867458637829) (lf 1153029267752779812) (lf 11879456911)) (node (lf 97318524477583) (lf 1144001175227056158) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 117656066375758) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 17181728976) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 98964972994612) (lf 140751448506424) (lf 12416393365)) (node (lf 12416606359) (lf 95663954706478) (lf 12416606359) (lf 12416606359)) (node (lf 9003074083391570215076) (lf 126452159529050) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293443) (lf 7305631307199385174030) (lf 3293443) (lf 3293443))) (node (node (lf 122606352326799) (lf 139647037456462) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866543) (lf 8486466143189543338036) (lf 140200551866543) (lf 140200551866543)) (node (lf 811051) (lf 1022408384407977998) (lf 811051) (lf 811051)) (node (lf 3309881) (lf 936849887495389204) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 1153049057888632852) (lf 286731)) (node (lf 53328528793617) (lf 1144031962022789206) (lf 53328528793617) (lf 53328528793617)) (node (lf 13624713411) (lf 9371972909123995729972) (lf 13624713411) (lf 13624713411)) (node (lf 7584194637) (lf 114359142211604) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 3252619) (lf 1153018272367902752) (lf 1006739467)) (node (lf 3959808043) (lf 8412499010814847860766) (lf 3959808043) (lf 3959808043)) (node (lf 14027391120) (lf 125351037091916) (lf 14027391120) (lf 14027391120)) (node (lf 2007267) (lf 124807187726392) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1144001175831429150) (lf 1044949473900167206) (lf 12013723795)) (node (lf 11879702697) (lf 86869740879902) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 1117024657037197390) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 936831195260567564) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008776331) (lf 1116994971095728186) (lf 1153030369009254462) (lf 102815008776331)) (node (lf 3825639449) (lf 1144009971320176686) (lf 3825639449) (lf 3825639449)) (node (lf 57731273498665) (lf 139646433460320) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178773) (lf 855787292823371790) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7231952421693516349462) (lf 1597587)) (node (lf 10773132748219717271556) (lf 125353251864672) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834057990211) (lf 1035930175722324026) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523735087) (lf 1022424877887946778) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 7969849211738563002400) (lf 9887797105876965343236)) (node (lf 12685025445) (lf 9371756724247253647390) (lf 12685025445) (lf 12685025445)) (node (lf 14564352197) (lf 126450683035724) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 127558584074344) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 936853187909369904) (lf 1237015)) (node (lf 12148170899) (lf 6862999539014284247086) (lf 12148170899) (lf 12148170899)) (node (lf 17047478430) (lf 1117010363385905238) (lf 17047478430) (lf 17047478430)) (node (lf 208915598884972) (lf 855787292689154060) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1319053) (lf 126452897726540) (lf 122060287901784) (lf 1319053)) (node (lf 11585104751532957843482) (lf 837768491838160948) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 132506789404901) (lf 9372063014101892137072) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490079) (lf 1153003977911222292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 581639) (lf 3473761) (lf 7010483408616565243930) (lf 581639)) (node (lf 11745435815) (lf 125353252061284) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 8855401027962940342330) (lf 7047159881) (lf 7047159881)) (node (lf 132507192074417) (lf 140752723378208) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783705509597364358) (lf 783713199668314119) (lf 6789194542823244169252) (lf 783705509597364358)) (node (lf 26941189349391) (lf 1080950779504328734) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1117024657037197388) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1022435875957178438) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 963869285229969460) (lf 140750106329144) (lf 5972893719)) (node (lf 103916265447573) (lf 8855274920576303972398) (lf 103916265447573) (lf 103916265447573)) (node (lf 59930162274341) (lf 125351037239386) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099197104318) (lf 7010438366023221690382) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 34636696870927) (lf 125353251864654) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 98964368621620) (lf 8523341883) (lf 8523341883)) (node (lf 8855486620552901755048) (lf 124808529543180) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440943) (lf 1153011674492731412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187975) (lf 3457387) (lf 140751448260634) (lf 1187975)) (node (lf 3825606697) (lf 1144046255673950320) (lf 3825606697) (lf 3825606697)) (node (lf 13624688778) (lf 1144016568389992506) (lf 13624688778) (lf 13624688778)) (node (lf 9445818464106941382832) (lf 1022425978204897318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14026940557) (lf 86867861291013) (lf 1153049058962374692) (lf 14026940557)) (node (lf 105015105904783) (lf 8486466131094915432478) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804116066455) (lf 131948912263246) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 140752723837016) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 102259682131973) (lf 114361961513022) (lf 14564139161)) (node (lf 12416508055) (lf 95665833754670) (lf 12416508055) (lf 12416508055)) (node (lf 108203214782563847118798918) (lf 1144046255204073562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 6789140487533087719438) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076311) (lf 117656804655190) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 98962489688116) (lf 17114325151) (lf 17114325151)) (node (lf 1941731) (lf 1022424877082640398) (lf 1941731) (lf 1941731)) (node (lf 3473723) (lf 882808890990297108) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1153006177068728342) (lf 1138821)) (node (lf 10625756950164884619280) (lf 9060483162) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 9371981916323250487348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 140752723279892) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 3449251) (lf 936849888300695584) (lf 9597722763)) (node (lf 1433771) (lf 783713204902936606) (lf 1433771) (lf 1433771)) (node (lf 131955422724240) (lf 8322138188) (lf 131955422724240) (lf 131955422724240)) (node (lf 2023651) (lf 124808529903672) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 837765197128482862) (lf 846777896827027504) (lf 7748434236364146507923)) (node (lf 132503030849681) (lf 1026907584781385758) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711884953) (lf 1144050653250650190) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 7010483400919983849484) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684894363) (lf 102262903357447) (lf 1153040264614051902) (lf 12684894363)) (node (lf 8120639513) (lf 8486529190285791756334) (lf 8120639513) (lf 8120639513)) (node (lf 66527500755017) (lf 9150666049822886068324) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293461) (lf 936856484162600974) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3277145) (lf 855787293360242710) (lf 106501)) (node (lf 12148056227) (lf 136348502524000) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 1144016568389828666) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194287) (lf 1022407286104293408) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 3441023) (lf 936856485370560544) (lf 1187981)) (node (lf 15906349233) (lf 837756398149779486) (lf 15906349233) (lf 15906349233)) (node (lf 14161584277) (lf 139646433181772) (lf 14161584277) (lf 14161584277)) (node (lf 7852564533) (lf 114361960783934) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777031044749778950) (lf 1116988374025961518) (lf 1153029268558086192) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 810743596478529582) (lf 12550824099) (lf 12550824099)) (node (lf 23623114784) (lf 9150611998930776129622) (lf 23623114784) (lf 23623114784)) (node (lf 14093884496544902529086) (lf 1153025967607234572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1548437) (lf 136348502523980) (lf 140752388292696) (lf 1548437)) (node (lf 9224227824150620029098) (lf 837768493180338228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789404841) (lf 1022398488668962828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 1153006176934510612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3391845) (lf 936838892781600794) (lf 1630343)) (node (lf 127005338427555) (lf 1080990363332509798) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 102261024571450) (lf 15638012103) (lf 15638012103)) (node (lf 132507057856689) (lf 1022418281489170468) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140973581) (lf 810734803405406238) (lf 936849888569131044) (lf 1140973581)) (node (lf 25841409253391) (lf 963857187447881758) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104419007622332438) (lf 1144050653250650188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 140754334302278) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 98964972765236) (lf 1153025970560024632) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 95662746730542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076771388835266596) (lf 8322285658) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304291852528) (lf 5903651735997144842254) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 88521357615255) (lf 131950455947342) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576082975) (lf 98962489589812) (lf 34638576082975) (lf 34638576082975)) (node (lf 909421) (lf 140752723214348) (lf 909421) (lf 909421)) (node (lf 3244337) (lf 846773496901402644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3375473) (lf 936838893184253984) (lf 1187973)) (node (lf 11879653543) (lf 136348502556792) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 8855473085556978401338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958547) (lf 140752723427366) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 1026907585519583262) (lf 1153018272770555942) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 9371909846634584522782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 126450683084878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956299993) (lf 17181728990) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 50029859659795) (lf 102263641718842) (lf 140750240579646) (lf 50029859659795)) (node (lf 12819161239) (lf 8412679163596036030510) (lf 12819161239) (lf 12819161239)) (node (lf 128108608413863) (lf 1080989262411497568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260681) (lf 846767998940528654) (lf 3260681) (lf 3260681))) (node (node (lf 122606218043535) (lf 1035945570965700694) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228325409) (lf 1116991671688183860) (lf 4228325409) (lf 4228325409)) (node (lf 1958115) (lf 1022435872199081998) (lf 1958115) (lf 1958115)) (node (lf 3375425) (lf 140750106034196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 936836693489877014) (lf 1138823)) (node (lf 2617548835) (lf 8322236421) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 1116991671956865076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211047) (lf 1022424877619511318) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 3187075) (lf 855787294031331360) (lf 10403045515)) (node (lf 11745452195) (lf 810734799580200990) (lf 11745452195) (lf 11745452195)) (node (lf 6107586627) (lf 1026938369496236108) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 140752723574840) (lf 2056403) (lf 2056403))) (node (node (lf 1243022085866012676) (lf 95666437734446) (lf 1153022671488221232) (lf 1243022085866012676)) (node (lf 1466419) (lf 1035914784036143134) (lf 1466419) (lf 1466419)) (node (lf 1558312547387064346) (lf 1035945568885227606) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1040507) (lf 1153011673955860492) (lf 1040507) (lf 1040507))) (node (node (lf 1269909) (lf 8926117964) (lf 999907982081310788) (lf 1269909)) (node (lf 16711622837) (lf 8855473078959908634670) (lf 16711622837) (lf 16711622837)) (node (lf 62129454227497) (lf 9372063007504822370404) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227927) (lf 1044949472289554446) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3440987) (lf 1153025968278323222) (lf 1155205)) (node (lf 15369314469) (lf 9060712544) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575462789254) (lf 1035930175722340410) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974385) (lf 124807187529760) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 86870478536709) (lf 1044949473497514016) (lf 43433863667727)) (node (lf 1062952877965000868) (lf 8855274911780210950174) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 16443449541) (lf 139646433230924) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 1022425980218163268) (lf 2007269) (lf 2007269))) (node (node (lf 10671546515) (lf 95666438111278) (lf 1044949474571255856) (lf 10671546515)) (node (lf 31339638464533) (lf 810743598760230958) (lf 31339638464533) (lf 31339638464533)) (node (lf 843875) (lf 1035945570361720918) (lf 843875) (lf 843875)) (node (lf 141304358953183) (lf 140752387670028) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 18144022454295) (lf 9060712524) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227823600260169882) (lf 837768495059386420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789388489) (lf 1022407284762116108) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 999887088138846228) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3408231) (lf 936849887898042394) (lf 204817)) (node (lf 1384489) (lf 126452897906790) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1116994970223067194) (lf 14564335817) (lf 14564335817)) (node (lf 141303419314385) (lf 124808529739812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288473613) (lf 86866653331461) (lf 122058408493092) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 1035914782559551518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653084887) (lf 1026938369496236110) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 15235530960) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 1035926879402246196) (lf 7969885253729721565240) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 95665833738286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074085041039229124) (lf 125352647884890) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162371) (lf 6051252710184853962766) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 8322138119) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 1144013269854961716) (lf 12819325103) (lf 12819325103)) (node (lf 909411) (lf 1022401787338113038) (lf 909411) (lf 909411)) (node (lf 3391797) (lf 1153018271562596372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253521) (lf 3482023) (lf 936839992695898144) (lf 1253521)) (node (lf 12416524453) (lf 139647037456508) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 9150666026733141884986) (lf 43435743043599) (lf 43435743043599)) (node (lf 974931) (lf 1022421580829409328) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1116979578067157022) (lf 1153022670817132582) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1080950779504443422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 139646433230926) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 6051171644292049518604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10404224882845061103626) (lf 102263641817146) (lf 14899871932) (lf 10404224882845061103626)) (node (lf 855785096216887446) (lf 963865986091106350) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076870068535266394278) (lf 1117019159478976608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 936845489046159374) (lf 3195149) (lf 3195149))) (node (node (lf 8191075032088930599054) (lf 1080981565829988359) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926021652528) (lf 1080962874132398132) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859787) (lf 140754333843470) (lf 1859787) (lf 1859787)) (node (lf 3522881) (lf 936856484565254164) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286727) (lf 3260741) (lf 140751448211476) (lf 286727)) (node (lf 1318945) (lf 117656670666838) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8855464075059188760628) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 1022421578950361108) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 3424627) (lf 936845490254118944) (lf 1646761)) (node (lf 8560118009301034123428) (lf 7895990176750040891422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1504262753983447054) (lf 117653516173388) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 111830139851395718072385586) (lf 1044959919931719728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1144001175226662917) (lf 1153029267886997542) (lf 12013707411)) (node (lf 7583703081) (lf 1035914782559698974) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449987383320) (lf 1117019159478976590) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956185273) (lf 936830095748923404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1035930177802911802) (lf 140753059151976) (lf 12550627475)) (node (lf 1107989973884518550) (lf 1080959575597465646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 62129454243941) (lf 1144046255204073568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211535) (lf 999900281875922958) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3408215) (lf 846773497035620374) (lf 1335435)) (node (lf 1351717) (lf 139646903238746) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 102260621803578) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1044959918186889238) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 140750106132512) (lf 7453250302387237781643)) (node (lf 11879669925) (lf 8855247890182446678046) (lf 11879669925) (lf 11879669925)) (node (lf 14430134467) (lf 1144031961552699468) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 15235416252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 963865986829303854) (lf 122058408591408) (lf 12147957909)) (node (lf 1482931) (lf 1116979577328959518) (lf 1482931) (lf 1482931)) (node (lf 17047478486) (lf 1026938369496318038) (lf 17047478486) (lf 17047478486)) (node (lf 1711436586065756268) (lf 936849886958518284) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894357) (lf 117656804573260) (lf 122059750948934) (lf 12684894357)) (node (lf 34638576050203) (lf 1116988373421981742) (lf 34638576050203) (lf 34638576050203)) (node (lf 108807751456828358694338600) (lf 9372063008604333998182) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244315) (lf 1153049057485979662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3375457) (lf 140752387751958) (lf 122887)) (node (lf 88859811084653856798556166) (lf 1117018060839911524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 963872580879171642) (lf 7047028807) (lf 7047028807)) (node (lf 1657386792527921200) (lf 124808529707040) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 96217938911371) (lf 8926494727) (lf 140752387833888) (lf 96217938911371)) (node (lf 1433647) (lf 963857187447865374) (lf 1433647) (lf 1433647)) (node (lf 2007189) (lf 1080990361923141708) (lf 2007189) (lf 2007189)) (node (lf 8121147495) (lf 140752723673156) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 98964972601396) (lf 855787295641944120) (lf 1677910037)) (node (lf 11363716797751741415444) (lf 837765194645454894) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1876069) (lf 1117010363654537302) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 1153002877996924942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 34636831121423) (lf 8926216270) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564735) (lf 1026919677798481972) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 1022421578413490188) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 846766899831537684) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3309929) (lf 1153025968546758682) (lf 598057)) (node (lf 3288670245) (lf 131950321827952) (lf 3288670245) (lf 3288670245)) (node (lf 5167996995) (lf 1080966172667281466) (lf 5167996995) (lf 5167996995)) (node (lf 9445818464107210014896) (lf 1022413883576811558) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940559) (lf 86870344810526) (lf 122059750670372) (lf 14026940559)) (node (lf 131403519221927) (lf 963857187716382750) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 1144031961552699470) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 17181573243) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 98965107212340) (lf 8560262128882793775160) (lf 14563877013)) (node (lf 12819308711) (lf 1035923578652573742) (lf 12819308711) (lf 12819308711)) (node (lf 1892455) (lf 1144040757645852762) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 936836692953006094) (lf 3416479) (lf 3416479))) (node (node (lf 122608365609119) (lf 117656670388310) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866527) (lf 8855401024664405458996) (lf 140200551866527) (lf 140200551866527)) (node (lf 614443) (lf 1022413881966198798) (lf 614443) (lf 614443)) (node (lf 3359035) (lf 8560117993903508357140) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 5903651740395191353366) (lf 286739)) (node (lf 6509830175) (lf 1144031962157006934) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 8855473082258443518004) (lf 13624729795) (lf 13624729795)) (node (lf 8389501029) (lf 124808529608724) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 3375481) (lf 846777895753285664) (lf 1812045835)) (node (lf 3154468875) (lf 8486285987109820284958) (lf 3154468875) (lf 3154468875)) (node (lf 131955422724240) (lf 126450682937420) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007251) (lf 1022424879901212728) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 140751448358950) (lf 14161207443)) (node (lf 11879702673) (lf 1144001175227203614) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043081) (lf 131949717749838) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812360888) (lf 1153003977374351372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 837756402512576650) (lf 1116994971229945914) (lf 972891881472720958) (lf 837756402512576650)) (node (lf 8120639541) (lf 1116988373153349678) (lf 8120639541) (lf 8120639541)) (node (lf 66528037642343) (lf 9150621013826612281444) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 140750105985038) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3178841) (lf 936849887629606934) (lf 1597603)) (node (lf 10773348921001831055364) (lf 125353386082400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687948871) (lf 1080966172667117626) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 124808529657882) (lf 7449731119) (lf 7449731119))) (node (node (lf 1207006482650996740) (lf 3359103) (lf 999903581618815008) (lf 1207006482650996740)) (node (lf 11879620749) (lf 837756397210255390) (lf 11879620749) (lf 11879620749)) (node (lf 14564352149) (lf 131948912263244) (lf 14564352149) (lf 14564352149)) (node (lf 8121131061) (lf 17181728956) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256524826167014998022) (lf 1035923580733145134) (lf 999903582692556848) (lf 10256524826167014998022)) (node (lf 1532083) (lf 810743595539005486) (lf 1532083) (lf 1532083)) (node (lf 139652943757470) (lf 117656066457686) (lf 139652943757470) (lf 139652943757470)) (node (lf 1711436586065756268) (lf 114361826902028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1548449) (lf 131950321729612) (lf 140751985573976) (lf 1548449)) (node (lf 11585104749883086422042) (lf 837768491972378676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904835916005) (lf 1144046255204171888) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211553) (lf 7231817312605183361044) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3490145) (lf 936836693758312474) (lf 1171591)) (node (lf 127005338443943) (lf 125353386279012) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 9150548933142830039098) (lf 13490512069) (lf 13490512069)) (node (lf 141303419363505) (lf 140754333990944) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 783713206245908614) (lf 783713205641134110) (lf 846773497975144484) (lf 783713206245908614)) (node (lf 34637904994343) (lf 1116979577060163614) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106488855) (lf 131949717749836) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 124809469542470) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 963869285364187188) (lf 7231979461982978293816) (lf 2214797333)) (node (lf 101716973625493) (lf 9150422825756193669166) (lf 101716973625493) (lf 101716973625493)) (node (lf 64328208785445) (lf 126450683084890) (lf 64328208785445) (lf 64328208785445)) (node (lf 9408965512754617893054) (lf 936831195394785294) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 34636696838159) (lf 125353386082382) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1144013269854945332) (lf 4228243487) (lf 4228243487)) (node (lf 9150634525732254580904) (lf 1022435872064864268) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457327) (lf 936839991890591764) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3506539) (lf 140752387784730) (lf 1253511)) (node (lf 7046832169) (lf 1144046255204073479) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818463007429755056) (lf 114360350171174) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11879587985) (lf 86867861291015) (lf 6789194543922755797030) (lf 11879587985)) (node (lf 131403384938639) (lf 8855401012569777553438) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 136347495645262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543862660726840) (lf 140754334449752) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576596) (lf 102263507484730) (lf 972881985733853246) (lf 7969822190145161576596)) (node (lf 16577405079) (lf 1144009971320078382) (lf 16577405079) (lf 16577405079)) (node (lf 108203214782563847118798886) (lf 136347764326490) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 936838891976294414) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 1026938371710943318) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551768223) (lf 1026919677798596660) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056429) (lf 1022425976594284558) (lf 2056429) (lf 2056429)) (node (lf 3506491) (lf 114361826967572) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 6789122477532624715798) (lf 1204357)) (node (lf 10805829785) (lf 126452897726554) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 1974509) (lf 140754333892628) (lf 1974509) (lf 1974509))) (node (node (lf 10403029131) (lf 3473785) (lf 999900283083882528) (lf 10403029131)) (node (lf 1400995) (lf 9371729702649489375262) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 139646433083468) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1022435875017654328) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 837765192095219719) (lf 936849889374437424) (lf 1220629)) (node (lf 16174686377) (lf 9371972897029367824414) (lf 16174686377) (lf 16174686377)) (node (lf 1117012018962432152) (lf 139646433460302) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445854496202495295672) (lf 936836692818788364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319067) (lf 102263642095674) (lf 140752388079678) (lf 1319067)) (node (lf 11511308765289616048152) (lf 8855464071760653877294) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66527500754985) (lf 1080989263216902244) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 1153029266276384782) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3342681) (lf 114361826983958) (lf 172037)) (node (lf 15369281699) (lf 8322285573) (lf 15369281699) (lf 15369281699)) (node (lf 963880284776317062) (lf 963872580610670650) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114718439) (lf 1022408385615937568) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 3473791) (lf 936857584882204704) (lf 1171471)) (node (lf 15906250893) (lf 837756398552432670) (lf 15906250893) (lf 15906250893)) (node (lf 1777861) (lf 131948912312396) (lf 1777861) (lf 1777861)) (node (lf 16712114405) (lf 138003609010238) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777031044682629126) (lf 1116988373152940039) (lf 936857585955946544) (lf 10256777031044682629126)) (node (lf 1482805) (lf 810743596881182766) (lf 1482805) (lf 1482805)) (node (lf 193520556769312) (lf 1026938371106963542) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832141374) (lf 936856484028383244) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1548429) (lf 8322121733) (lf 1153049062452035672) (lf 1548429)) (node (lf 9224227824150620029082) (lf 8412553066105004310580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835915977) (lf 1022399588180606988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 846764700808249364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3424613) (lf 846773497304055834) (lf 204807)) (node (lf 15503515811) (lf 1080990363466727526) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 1026922976333479994) (lf 14027399365) (lf 14027399365)) (node (lf 141303419347153) (lf 124807187562532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214731791) (lf 837756401035460638) (lf 8560118002699601379364) (lf 2214731791)) (node (lf 34637770743823) (lf 86867459031070) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610110882003) (lf 139646433460300) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040055) (lf 118761215254616) (lf 2040055) (lf 2040055))) (node (node (lf 5972959257) (lf 1026919680013271092) (lf 936856486981173304) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 963865983540887598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307766132901) (lf 139646433230938) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249059064) (lf 7010456380421731205134) (lf 17249059064) (lf 17249059064))) (node (node (lf 88521357615247) (lf 136348502523982) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 1080962874132250676) (lf 69823216705583) (lf 69823216705583)) (node (lf 893027) (lf 140754333827084) (lf 893027) (lf 893027)) (node (lf 3260721) (lf 7010555462912068419604) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3408241) (lf 1153011675298037792) (lf 1253509)) (node (lf 12416524455) (lf 1144050653720461432) (lf 12416524455) (lf 12416524455)) (node (lf 1495254455082893324) (lf 9150620990736868098106) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 958515) (lf 140754334040102) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1035914784774340638) (lf 7969822193439333613606) (lf 1204243)) (node (lf 8781442908838841073806) (lf 86867861782558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 131948912312398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956299961) (lf 17181925598) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738740763) (lf 963872580610506757) (lf 114362364166212) (lf 50031738740763)) (node (lf 16577454247) (lf 8486466139891008454702) (lf 16577454247) (lf 16577454247)) (node (lf 131407143297191) (lf 1117018059967332448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293449) (lf 936839991487938574) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592727) (lf 1035945571099918422) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228259873) (lf 98964368736308) (lf 4228259873) (lf 4228259873)) (node (lf 2056431) (lf 124809469083662) (lf 2056431) (lf 2056431)) (node (lf 3408193) (lf 7231979442191768993812) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 999887088273063958) (lf 1204359)) (node (lf 11208532131) (lf 8926494810) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 9372062981116543303732) (lf 13490495683) (lf 13490495683)) (node (lf 8523751535) (lf 1022425977131155478) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 3219847) (lf 891816091050360864) (lf 11476787339)) (node (lf 12550791339) (lf 7896017198347805163550) (lf 12550791339) (lf 12550791339)) (node (lf 6107586579) (lf 1035945568885194828) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 140754334187576) (lf 2056371) (lf 2056371))) (node (node (lf 1243022086067363844) (lf 95666571952174) (lf 855787295105073200) (lf 1243022086067363844)) (node (lf 3959857203) (lf 9371981904228622581790) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547386998810) (lf 1080981565830021206) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1007707) (lf 846773496364531724) (lf 1007707) (lf 1007707))) (node (node (lf 12684845197) (lf 9060335692) (lf 122059750932548) (lf 12684845197)) (node (lf 16711622825) (lf 1035923580129165358) (lf 16711622825) (lf 16711622825)) (node (lf 66527500738633) (lf 1144039658134405220) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277079) (lf 140751448162318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3473755) (lf 936857584211116054) (lf 1220741)) (node (lf 15369412773) (lf 139647037456480) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 1080966172667134010) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171752) (lf 138001327063072) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81604190059559036492267526) (lf 98965106622469) (lf 140751448309792) (lf 81604190059559036492267526)) (node (lf 1062946280492531852) (lf 9150422816960100646942) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14564237461) (lf 1080989262411497548) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 124808530001988) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 95666572329006) (lf 140751448440880) (lf 14429642899)) (node (lf 11363716797751741530148) (lf 837765193303277614) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1876195) (lf 9371981935014948159574) (lf 1876195) (lf 1876195)) (node (lf 141304358953151) (lf 1153049057351761932) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 18144022454287) (lf 139646903238732) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 98961281613876) (lf 12685107381) (lf 12685107381)) (node (lf 132506789388457) (lf 1022408384273760268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 8560009907512451268628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3424615) (lf 855787293628678170) (lf 335889)) (node (lf 2751782949) (lf 1144040758115811430) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 102262903619642) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314353) (lf 114360216150052) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 86866653331463) (lf 140750106165284) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 1080950779504345118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 1035945568885194830) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 16846143696) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1080962875541815348) (lf 1153030368606601272) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 1144009971320061998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003074085041039229092) (lf 1144039658134208602) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195139) (lf 6789122473134578204686) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282391) (lf 9060712526) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 963869282344288308) (lf 12819325087) (lf 12819325087)) (node (lf 909387) (lf 1022405085873045518) (lf 909387) (lf 909387)) (node (lf 3424565) (lf 846777894947979284) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3506545) (lf 999890387479085088) (lf 1384593)) (node (lf 15637749925) (lf 6641611579735509680158) (lf 15637749925) (lf 15637749925)) (node (lf 1504262753983479878) (lf 1080966173472718906) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 974899) (lf 1022424879364341808) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 86869740339205) (lf 855787294433984550) (lf 3422740499)) (node (lf 1450033) (lf 1116979577060278302) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1117018059967332430) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283609) (lf 936826797213990924) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10404368998033136959498) (lf 102263507648570) (lf 127557309005928) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 9371909855430677545006) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8781695141208057757862) (lf 126452159529056) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244301) (lf 1153018271159943182) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 1080981567373705302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926021652512) (lf 1116991671688233012) (lf 175926021652512) (lf 175926021652512)) (node (lf 1859755) (lf 1022399588717477908) (lf 1859755) (lf 1859755)) (node (lf 3547567) (lf 1153029266679037972) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3293509) (lf 1153040261795479572) (lf 548871)) (node (lf 2214846489) (lf 117656066375687) (lf 2214846489) (lf 2214846489)) (node (lf 5570617411) (lf 9150611980239078457396) (lf 5570617411) (lf 5570617411)) (node (lf 7584194661) (lf 1022424877485293588) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 999895885037305888) (lf 7379454317793767374980)) (node (lf 1400875) (lf 783713202621235230) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 6040436812) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023669) (lf 140752723509296) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1144001175697211422) (lf 1153030367398641702) (lf 14161191059)) (node (lf 7583703057) (lf 1080950779504492574) (lf 7583703057) (lf 7583703057)) (node (lf 14564384969) (lf 126452159529038) (lf 14564384969) (lf 14564384969)) (node (lf 141303956054201) (lf 8559955859918876213260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 1035930177937129530) (lf 936856487383826494) (lf 12550627467)) (node (lf 1515577) (lf 1116988373153300526) (lf 1515577) (lf 1515577)) (node (lf 66527500755045) (lf 136347764326496) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244303) (lf 8560117990604973473806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3424599) (lf 936845489583030294) (lf 1597579)) (node (lf 55528894275619) (lf 139646433181703) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 102261024456762) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927727) (lf 140754333909014) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3473789) (lf 7231979448788838760480) (lf 1155085)) (node (lf 12685025451) (lf 9150395795362336374814) (lf 12685025451) (lf 12685025451)) (node (lf 14430134419) (lf 6443188300) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 124809066807384) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 95666572050478) (lf 1044938479454978096) (lf 1253525)) (node (lf 12550840499) (lf 9372062969021915398174) (lf 12550840499) (lf 12550840499)) (node (lf 14967029918) (lf 1035945568885276758) (lf 14967029918) (lf 14967029918)) (node (lf 1711436586065756268) (lf 8560117989505461846028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1319061) (lf 8926216268) (lf 140751448621126) (lf 1319061)) (node (lf 11585104751532957909034) (lf 9372062977818008420398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108807751488355205487591464) (lf 1144040757646032998) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277083) (lf 5903633724897170210836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3408225) (lf 1153049058022850582) (lf 188423)) (node (lf 10847144904496058220550) (lf 1117018059967332359) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 963872581281824826) (lf 5973286981) (lf 5973286981)) (node (lf 141303419363561) (lf 1022435873407041568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6420178585566483398790) (lf 783713199668314117) (lf 1153049058693939232) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 86867459014686) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443285653) (lf 126452159529036) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 140754334285892) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 98964972617780) (lf 114361827262520) (lf 2214797335)) (node (lf 101716973740197) (lf 8412553062806469427246) (lf 101716973740197) (lf 101716973740197)) (node (lf 59930430971941) (lf 9372062999808240975958) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106302) (lf 5682272792713718054926) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 17044242358287) (lf 9060433998) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 1080962874132234292) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579048063176) (lf 1022424876948422668) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359023) (lf 7231862348601457147924) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 122059750588442) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 131950456045680) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1116994970223116346) (lf 6107537483) (lf 6107537483)) (node (lf 8892402629997261095088) (lf 1022418281623388198) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715085) (lf 86867458637831) (lf 1044949473765949476) (lf 10805715085)) (node (lf 105015240155279) (lf 963857188119035934) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653068487) (lf 6443188302) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 17181925584) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 140752388030520) (lf 12416458905)) (node (lf 12819308695) (lf 1080959575597367342) (lf 12819308695) (lf 12819308695)) (node (lf 57731273252903) (lf 1117024657037197402) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 999887087736193038) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 117656804606038) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9150548929844295155764) (lf 12819226783) (lf 12819226783)) (node (lf 109412288176133264657432618) (lf 1022418280012775438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391803) (lf 1153022669609173012) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 7010456384819777716246) (lf 548883)) (node (lf 6509830169) (lf 6443188229) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 9150620987438333214772) (lf 14161600707) (lf 14161600707)) (node (lf 7315693645) (lf 124809469132820) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 3408249) (lf 7010591498306157215776) (lf 1812062219)) (node (lf 3959775267) (lf 8855220868584682405918) (lf 3959775267) (lf 3959775267)) (node (lf 16107839632) (lf 131948912164940) (lf 16107839632) (lf 16107839632)) (node (lf 2007219) (lf 1022425979412856888) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 810743599498428462) (lf 1153040263003439142) (lf 12013756563)) (node (lf 16174686383) (lf 8486529181489698734110) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043033) (lf 1144046255204073550) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812229816) (lf 6051252709085342334988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805797013) (lf 102262903357445) (lf 122059750883390) (lf 10805797013)) (node (lf 66524279119913) (lf 95665833902126) (lf 66524279119913) (lf 66524279119913)) (node (lf 62129454243913) (lf 1035953266943115364) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227925) (lf 936853185627668494) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 8560117995003019984918) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 126452897726560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1116994970222952506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 140752723329050) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 3383707) (lf 8560145022098342395936) (lf 9731940491)) (node (lf 15906250917) (lf 837756397344473118) (lf 15906250917) (lf 15906250917)) (node (lf 1728709) (lf 136347495645260) (lf 1728709) (lf 1728709)) (node (lf 8389566565) (lf 17181925564) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 1035923580867362862) (lf 1153025970023153712) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 810743595673223214) (lf 1466531) (lf 1466531)) (node (lf 23623114840) (lf 1144031961552781398) (lf 23623114840) (lf 23623114840)) (node (lf 2089087) (lf 140750105968652) (lf 2089087) (lf 2089087))) (node (node (lf 12684796045) (lf 131950455947340) (lf 17181688016) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 7896044232040197341236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136905372803303) (lf 1144050653250683000) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244321) (lf 936833394820726804) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3514795) (lf 999887088541499418) (lf 1237127)) (node (lf 15503532199) (lf 1144039658604183652) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 963872583160873018) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 1022408385884373028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783713206178758790) (lf 810734797835190277) (lf 8560081973902582349860) (lf 783713206178758790)) (node (lf 26941189316623) (lf 86869740716062) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788998) (lf 1144046255204073548) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114800375) (lf 1044959921408114758) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 98964972716084) (lf 936853188446240824) (lf 3825410069)) (node (lf 134702591025317) (lf 837765196524503086) (lf 134702591025317) (lf 134702591025317)) (node (lf 107598678076773038304280644) (lf 131948912312410) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358969585) (lf 999881590177972238) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10551816850933027127310) (lf 126452897726542) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341871) (lf 963869282075787316) (lf 8523341871) (lf 8523341871)) (node (lf 9150666052579047833768) (lf 124809469067276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506479) (lf 1153012774004375572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384583) (lf 3539307) (lf 6789140497428692369440) (lf 1384583)) (node (lf 7046897705) (lf 1144046255808168048) (lf 7046897705) (lf 7046897705)) (node (lf 1495254455082893380) (lf 1026922977944174650) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 974965) (lf 124808529756198) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 86870479077406) (lf 846773498109362214) (lf 14027071633)) (node (lf 131404458745999) (lf 9150548917749667250206) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191327264458147414166) (lf 8322236494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496542763149099064) (lf 127558584352872) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 102259682131975) (lf 122058542907454) (lf 1269787)) (node (lf 12819259543) (lf 963865983809404974) (lf 12819259543) (lf 12819259543)) (node (lf 108203214782563297027211302) (lf 1144050653250650202) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 999889286759481358) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592731) (lf 1026938369496236039) (lf 122608365592731) (lf 122608365592731)) (node (lf 1144019321196232862) (lf 1035926877187555380) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1941707) (lf 114358739558414) (lf 1941707) (lf 1941707)) (node (lf 3522875) (lf 122058408362004) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 846764700942467094) (lf 1335429)) (node (lf 10805829777) (lf 131950321729626) (lf 10805829777) (lf 10805829777)) (node (lf 55530505150531) (lf 1080962874937835572) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941733) (lf 1022405086409916438) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 3506553) (lf 8560118000500578123808) (lf 11476770955)) (node (lf 1532075) (lf 6862999530218191224862) (lf 1532075) (lf 1532075)) (node (lf 6107619411) (lf 117653784674380) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 124809469427768) (lf 2023603) (lf 2023603))) (node (node (lf 1243006692703223812) (lf 837765197262700590) (lf 999900284157624368) (lf 1243006692703223812)) (node (lf 16174686353) (lf 8855473070163815612446) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 117654187360342) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1153009474932572172) (lf 2056315) (lf 2056315))) (node (node (lf 10403094669) (lf 1144016568860000314) (lf 1153049060707205182) (lf 10403094669)) (node (lf 12416622761) (lf 1026916380874407982) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642341) (lf 9372026978707803340900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162391) (lf 1153030365788028942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3359067) (lf 140750106050582) (lf 303109)) (node (lf 125906229436579) (lf 8926494816) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 102260621819962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 1022413883174158368) (lf 16040911023) (lf 16040911023))) (node (node (lf 43432789811215) (lf 3506559) (lf 1153030366995988512) (lf 43432789811215)) (node (lf 12684927117) (lf 8412553054010376405022) (lf 12684927117) (lf 12684927117)) (node (lf 2007257) (lf 136347495694412) (lf 2007257) (lf 2007257)) (node (lf 2040053) (lf 140752723623998) (lf 2040053) (lf 2040053))) (node (node (lf 10671562903) (lf 1116988374160179246) (lf 1153030368069730352) (lf 10671562903)) (node (lf 31339638579237) (lf 8486313017503677579310) (lf 31339638579237) (lf 31339638579237)) (node (lf 1859683) (lf 9371972927815693402198) (lf 1859683) (lf 1859683)) (node (lf 1720444884832075838) (lf 1044949472155336716) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 846764701211852940) (lf 8926494796) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 8486340042399976734772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835915945) (lf 1022401787203895308) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 7231844334202947633172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335879) (lf 3457381) (lf 936845489851465754) (lf 335879)) (node (lf 15503581351) (lf 1117019160485757030) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 1035930175722438714) (lf 14564270277) (lf 14564270277)) (node (lf 141303419347121) (lf 1022424878559035428) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473615) (lf 837756401169678366) (lf 855787294299766820) (lf 3288473615)) (node (lf 34637770711055) (lf 86867861684254) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 117653784674382) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 124809066971224) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 1026919677798285319) (lf 8560172056890246201400) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 95663552036910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705812644005) (lf 1080989262411497562) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249059056) (lf 999883789201260558) (lf 17249059056) (lf 17249059056))) (node (node (lf 105014166282395) (lf 8322138117) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 1116991671688085556) (lf 69823216705567) (lf 69823216705567)) (node (lf 893003) (lf 1022398488803180558) (lf 893003) (lf 893003)) (node (lf 3309873) (lf 7231916391796985692180) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3441009) (lf 846768000148488224) (lf 1384581)) (node (lf 15637749927) (lf 1144050653250650119) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 1035930177198932026) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007735) (lf 124807187660848) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 1080950780913909790) (lf 999900283486535718) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 1026907583170691102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 136347495694414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 140753059471464) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738707987) (lf 963872580610506759) (lf 140750643232836) (lf 50031738707987)) (node (lf 16577454231) (lf 8855401021365870575662) (lf 16577454231) (lf 16577454231)) (node (lf 135805189808295) (lf 125352647884896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326217) (lf 1153012773601722382) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592719) (lf 1080981565829988357) (lf 122608365592719) (lf 122608365592719)) (node (lf 3825606689) (lf 1144013269855060020) (lf 3825606689) (lf 3825606689)) (node (lf 1958091) (lf 1044959917650018318) (lf 1958091) (lf 1958091)) (node (lf 3440961) (lf 936853186030321684) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1153009475603660822) (lf 1335431)) (node (lf 12013838499) (lf 8322236423) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1144013269855338548) (lf 15369543875) (lf 15369543875)) (node (lf 7584211023) (lf 124808529625110) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3375485) (lf 972880884343177248) (lf 13624270987)) (node (lf 11745452171) (lf 810734800385507358) (lf 11745452171) (lf 11745452171)) (node (lf 1761491) (lf 1080981565829988428) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 124807321976894) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 963865983540641797) (lf 891816092124102704) (lf 12147925139)) (node (lf 3557187619) (lf 9150666011339979096094) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388194831515674) (lf 1117010363385856086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 936845488911941644) (lf 1007675) (lf 1007675))) (node (node (lf 1269901) (lf 117653516156933) (lf 1044949475913433156) (lf 1269901)) (node (lf 16711622809) (lf 9150666020136072118318) (lf 16711622809) (lf 16711622809)) (node (lf 66527500738601) (lf 1080990362728530022) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326231) (lf 999917874062229518) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3490139) (lf 1153030366324899862) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1035953267547095140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1116994970222968890) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510992432) (lf 1022424878290599968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370651179753903570950) (lf 98964972404743) (lf 999917875270189088) (lf 81605370651179753903570950)) (node (lf 1062952877965000844) (lf 837756400431480862) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16443449493) (lf 1117018059967332428) (lf 16443449493) (lf 16443449493)) (node (lf 2007221) (lf 1022435875822960708) (lf 2007221) (lf 2007221))) (node (node (lf 14429708439) (lf 1144009971790233646) (lf 1153040263674527792) (lf 14429708439)) (node (lf 11363716797751741530132) (lf 837765193437495342) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1892579) (lf 9150666042126304673878) (lf 1892579) (lf 1892579)) (node (lf 141304358887647) (lf 5903624714399380570126) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 34636831121435) (lf 139647037456460) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 963869282075770932) (lf 12685107381) (lf 12685107381)) (node (lf 136904835899593) (lf 1022413881831981068) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 1153009475469443092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3457383) (lf 114361827016730) (lf 598033)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1144016568389943354) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 1044959919126413348) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956877) (lf 86870478929950) (lf 936853187104063524) (lf 9731956877)) (node (lf 97318524510351) (lf 1116979577060179998) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 1080981565829988430) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 127558584238184) (lf 2023655) (lf 2023655))) (node (node (lf 14563877015) (lf 1116991672560844852) (lf 122059750834232) (lf 14563877015)) (node (lf 12819308723) (lf 963865983540903982) (lf 12819308723) (lf 12819308723)) (node (lf 8707908163813707907236) (lf 1080990361923141722) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227907) (lf 846764700405596174) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326807) (lf 139646903238734) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 963869282746941492) (lf 17114325179) (lf 17114325179)) (node (lf 909355) (lf 720654013959503886) (lf 909355) (lf 909355)) (node (lf 3473717) (lf 7010591491709087449108) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646737) (lf 3539313) (lf 1153012774809681952) (lf 1646737)) (node (lf 12416589993) (lf 6862972508620426952734) (lf 12416589993) (lf 12416589993)) (node (lf 1504245711217672206) (lf 9372026955618059157562) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 811091) (lf 1022425978875985968) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 86870345089054) (lf 140750106181670) (lf 5570256915)) (node (lf 3288719401) (lf 86869740830750) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769369) (lf 125352647884878) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283577) (lf 1152999579327774732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10671579283) (lf 102261024309255) (lf 17181573308) (lf 10671579283)) (node (lf 1107989974287270038) (lf 95663954804782) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076843046387410583718) (lf 1144040757645852768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 7010591488410552565774) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104910) (lf 1117010363385823237) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926021586976) (lf 98964368785460) (lf 175926021586976) (lf 175926021586976)) (node (lf 2056363) (lf 1022401787740766228) (lf 2056363) (lf 2056363)) (node (lf 3178821) (lf 1153030366190682132) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bfe77c8e750ace3b4a97ec6910bea1a242e1866325f7116c38552f981660afa3dac7b51d5d4bde34886890e1605ac38647b58f6a4bd634486910e1e1c8428492f38a4a3bd2516ca2b145a021a978c067045a4bae90d876e8f6b1ed497592f325ea4bc474452f584be099473a8e6306920d72979c7b50e12170c97592f325ea06b472652f59d12037477681550366385401a8eed0d361a2426480410846102476981a10096110c718806701f21dce3b9811710e21e42282c505246f019c91b8832a5e71ed4978c65f1dcd1ed697587210d2217d4344863b0dc61994331870b04fe03c422d816b25da3be418782b105563754731803304d24bc42d48861113a1ed4116821b1cea0d949108eb9079e24aa978c44508923b4c76380530082021a977c5ff0bea4884043804d05f51ede44587b6a5db293c5288086a5d71a642fa86890b721994155855ca5d3039404352e7862e021a972c1b5057946fe8df83faa5c722d442f92b4a5c305ac04352df861e4b7631982f68a430eac96c8520a5b703bc10c808309210ede0c183c1076d4b663f787fd10814b5e39086d70c6a1d1a96ac53323fb47f441b52d381da0862413c893104d4b468d0854921d121a630f85e710d211f2410c84f10414b3e0b5827f259b03c404352cb8ffa1fba42fc87b10bd49262f392490fd54b2645687e50e671c6c399867d074d4b1e900889ea58b18fc17e82f2a4171c7c1e48175257e0ea42f2920aa587125c28c52c18e3e05d428e52bf8792470295ec8a3108d4aee44f8819915e2062927c53b249d4ae636486230e614ade07180c8a56b10b42b552738ed649ca959c27f07414ac627483848f43226c3d052afa46e019a956c27d0b9d21a643488a310351f8e42187e2a557187439852a990d6179a953c6310e894a9636c8744a5471c6436587348ecb1d9445052a1865a495a8e5c7232395499638e84670c22499294fc29d0c054a4e0c19292a53b22bc41b52738e3a147428d85dd24e51cde38d8736a5370834299520f8c521cda426c8a111461fd23b5c719115a22c43b58765113e20e490747678ece213294cc49f09e14a5e151818b24e94a560c1927587ba1c8c93a52938e460cb41ee83b4a5231284251802ea51f1b8409f838489eb1b841c244ef89ea1a54277528d8e361c943e8928b8e361b2431187328adf14ec2b7528987d21d1a943c27704e21572942c53f0a860962433c76b10ce179a941c5e7113e22bc433483f8ece20fa940c61124ff1c6c93d872524fb227c3b58837115a47ba93dc4690c521c6c33786730e62123c28c5279914620e2247c48f107149de92a88b2a4eb0cb41dd52738cf61cc2938c5410a8600ba937c6cb0e6149b6453881590f62052935c8a1114621d2934c49f09e5499e233871b24cb22c43b28839115a1dac44f87250ce61462931c61d24c31c6c399523f865a1c8c1ee829d247d497e1ee925aa4bb0f0415d525b852e0cb4391923ea4b314f430b9222a4af1b8409f837e8fa348ec45647698ed21f4292ac89310b9494e14582d8a4a30f041d951c9a392179a927c42d0add493616080e90631492e2f3883d249321ec43552478bb2179432082cb090549162f284828e631c6c39852438a3211d441b88af102149060b583a0a47f060c1dd523d906e48ee457889ea47321ec3e6523790e21dca91ac3310d4a04341bf4571881210da172c0510ae20b9412c435d807e09c410e823e86a70d4c347835c8f5b1e34083c89d0f59041608381050d49016602e8059011a02a2919c327076548c63708140a3730c941bf50898dbe46e2840d231210209bc844523184d609b484b522f807a058c043522d8d7e0d5a913c053244d48ae0288293052a0962914c27304e20aea912d2252175489e2068434a44b112485952238e460a5c301522180a209d404344e789ce1384352521f889e1242863c05308a6021a861d0c30e82431a7ddcfbf0e823eea90ec45d0e0a196c2e7521b913a1ed290cc1670431485e07480eb2109202e44d880aa42b1c64908851d075220dc33a92138ed6227c39652118e321f943f6876b0ece227c41f920f8a36147433985d70e5948361e980bb039d482e341851ea4130a5c160819f0771481e22e8086a40b4814396889f0ed61f9444083a70bc61a12902c5d50bb2480e34283a7110a224c3f45201915e1f928ffd1e50a5d47f64578844891f1d944584489891201fc24751f988c611d2681cda123f2227c3b58837115a357c8f78d02a3f3367c6d0871b23f147ee193835aa3f33314308872aa3ef02d40fc51f583fa0b9c0fd51f38a7a156a8f8c6e10d4947be38d862908d21cc433d8518a3db0ffc8f5c7690ff547a622b870aa3cf05d41d751e5a37a21128f1c72b0bb20e9a8f0c239010d477e39182970771477614b91db8e460cb41d951d98e3647628e9c71b23a61dac44f91cf0fce1d9445891d98e6a1cdc33785d30e4d473e1d48675239d475e45891d591461f9a8e9c71b0fca22b41d4867d0e69474618e83a6a39f0eac2ec8726a39b1c6c41b88390ed61d9444f88b10e4a174c39843b7852e0eda8e5c29707820cb41dc51c9914621a28e3c6a90c221c9a8e2c4fb0d8e470e356838d0dd5470638e8175075546fe3f991bd915e22b28ddc12906ad46e629f863704ae16028dbc6db0e991726231842d08f9171e2e380850b91) (ReplayFast.packedGroup 6 0x1d1c53c807700d2005c12c893b14b24a3c50293390f971b2431382db0f96224c42e92b513b113861af934d092a1a9216ec0412636292c3fb86b72682258c11486d50a9a152c38b893b268a22b42d78a590c4e14e4039803d0076004c034803f0c92197c9a182bd05861fac3f487ef050e0a5c43d88930ffa26443e6886b110a22e438f82db05ba179c1808e4109c2032c7ae833b1e7d15a6143862707d6480c53c867b0e7113869a0896313220c7436a893b268a16bc52c88c5007600c41c38709265e138478990ab08da054422380ac89c3264418e871f127601cc009806906be1a9424a934d0d0a031c1f786cd0ad24a9c50284e11ec539069458a790e8e0fac9a847f78e2e24ec9a2807700d222b42d7801704b22964020931b14964cfc8cd934b0fee441416791308fef24ec17e93410fee1acc4b147f78b0614e401e80410daa4d044b18ff5230e3edc72090a7264e4cdc19c835f14f21fdc35286c91126125497f4ff5a682258c36a803d00821c3c9a48ff5067645329a4c9630a724d4c18d832d13221c7c1459348a6a701d400a80690d4a0e0424a84d7269a05028c3d34112c61b548c3835f0d4a12549a6935191fe4d3e1068a36a30f01048c3534d87ba480c1458990a4070f741f5899114f21c7c18e86c924054d2e8cd80412636292c9a089630d664d2c49d519b80ee01a445685af002e096449d86870d1e1c041be838114b201a400c804100f2276421b80bb11fe04fc0fa8a05085a466a9a5c717268a22b42c180412636292c29c803b007e197c15e8287052e264438f831d26930e9c3f288af10a2153c9a3c60f136d4d0601e803f26814cae9958668a6830c949a05345879e4ccc3678a788f8f22bc3e35343807a00ec01f82bd050e0a5c4c8871f074e0c6c18e896326830e6c1ac533f808201cc009806901963e5299ec25d1ce14bce9798066915b1adc456533b85be0b9c1dd40ad80ce4bcc0565339807600fc143828b262e0b0299bc33b07f14cd601f804121c54c5e1e089909e1f0a5c98b4efb9e1e00ec01f8efb01b23d6a787c03b007e3c3a999c3c5079e29e4998c6310e8d4cbe1e0833f13221f6438f828b115e1f941d3532d807600fc332932b8bf20af2787c0d501a63c3a994d2a725ae13641b28712a12f18bc2bd50918a464a9a837c03f008241bc84b8549212122b638b88ad14f21b3c318870d0cca1d1c17e8a3707d623fc1069327878a0e1c1ef83e90736264449d89630e3e0a2c18e83f9074e4c9690087f2915b22b44ec5323807a010426484f90a5d20de41b88af108a14ba456c8ad0c664c869908662915b24ec38d86d50e1a0e1c1e7920f115a22bc3f993210cda0bf41fd532180e601e4245531b8a7a4c6a39cc71b050e0a5c4c883d50e720c7445891d5074d4c7e42e889310394c76196837ca6371ad42dc855aa63300fc98bc3c105814c5610690c48e2f1c5c7734e6387964a3238bc717007600fc73185ff0cbe0af2989c50909d94c4643d8856a617188c2b5477191161dc403352eb80ce4bac11552fd8d5e183429c8359044a1c9639285509ddb215444988a48e2f1c5c7734ed382ba021a763c2e104b13a761cf80869ceb20b43cbc89b0f2d220e42f883c8f6b059c763477b9146220c34247178f6a1dec73185c50b064bf432f8e9d261639d434886890e1e1abc30685390e2e1a6c91784c9082a153c392c8551126229439247738ee6019a73aceed1d121a6c34885ff0bea013c026805100a6389c6fd8e7505ea3b4c279930f859e1334492530d905e1e3644e878ca6174bf43da8e630ef63a7432f858301a203ac07780e50d5e183429c87171d123bb47268dd51bf60554019808b008a1c94453887b10ae15442a78265088e4bd603380a925e74c043b74e9d8cbe1c2497980ef1d3a4bd474452f38e12197c2e28e9d1d124bcc043816925eb0fdc72652f380a2013c348869d07014b8e07b812e8ef74b8c97a4107820e1dea971c5f525c619a473185c525fa17fc97983c526160e7c04380e505ee1c843919303a606320c1e78b4ea6070f2c981530b878a1a743489309809e01441c252f39cc61c242fa92e30cd216bc2e287b50a8a4bf42ff839f261203ac15f92f305794c2638485390e421c5c34d86910e46021c863804f144229ec4ca8a5b09e6188c3648a09092e0e6c39c896511660c74983c6b3260b224c97fc8850d094bce390869b0d220d2411f802d003e3ae421b836709e64bca3edc8a30fb520c6418888b0f5d4b8e73187b525fa1a4434492ff0e1e0e7c97152ef8d92188c27984250e7249dc2b552e38b8a16bc34886890e1e4c142c185390e2e1a6c983831325de021c86383c5009e296c27986230d924b8c50453078b8a16bc34886890e1e4c141cd85830a721c5c34d86910e460c5c04390c7009e265452d893d12ca13cc31186c9079e0a2c18e8a0913ba0e9c95a885f0fd54c163908a7b073e4b9a981c3c717514b8e39c92e313b94c0644e877aa5ff398c38492f4a5ef07d41c04ef9827e0e02763c0ed010d398e3da92fd0d321a442fa86890cca198c38692f704fe03c47638e63010e4884029857b25fe296a763d3011cc700fc0208ef91cc61524763530181e21a24348870d04fe0bf497b8087244217d434c86910af6014c357860d0d121c341c387210e2e1c8c97f898714be0f2c1fd884d0e4d)) (q (ReplayFast.packedGroup 6 0x1c5c3f393311e26265c1e3886b149d3c4e1e78eb68fcf01a42fe803f0076390416e82bd05fa1ac438c8041263600f41e28e131cc20cec1fd87f5114622843f387270fca18344c14e4180d20f042fe8649807600fc160406985ba010498d87170c9201a43e583b710c7235438c8955121a250c30686af1e2501a6020931b0daa0edc4aa89670c1a1abc99883c507d601a44318dde80d318c436a8069003201e42d7857b0af24ca421a4ddf802601cc03480c711a2243438c801700ee09644a9820d0e4e3da445088a30fea41fc16783fe90a31e840bd47298e321ca23f2c28b23a11f362d786d1212d192616e871900824c6c36a864910a21f2c3f2892b130623543e647e5840a0b7430686b10e3200ec01f88d512fa1c9c44f88a1115e228c3f287f507fe0bf415e87fb050e47444c248518e2e1b54324886300824c6c52787170c921b54428886380ea01cc953933103ca0862428c2dd0f96377a324c6d505ba1c64020931b0e2e19244958851149e0f3c3e687cb13051f36315804126360a2c18e83a70fd61fbc43d87fd0f9a22e49458a3f0b5e425c3fd885784820bf416c48518e3200f401f93310e4a0f141f5898311e20a2c18e83a70fca22bc3f98a2b041a3eec1fe833b20e91fee2d7862f0cc91c961ef93308c930b7437186490f961c9446a860d0a721ac438c803d007600c401f80410c7625f483a90e31f963c6c393814d01b2229c450887b1146215c3fa85510b06112499682fd07f60e242d3886310ca222c421877d0eea02a400080668e4b1c5c16e86490f961b543929331127e265c1e387fa8e4b0f1416e86490f961b543fd860d0a721ac438c88510b061c92428c63126411fee30685390d621c6449f899705160c741d387e5115e21443ec8551067a160c1c3872d8d6e1c32324c2dd0e2e1cb436a93310c1a1ac438c8e410ff619242d78a5d125a26141e78f138c560a2c787c72724764b22324c7190082192446a8f0e8c934cb417e9331127e265c1e38648918b23148b84f0fa32e15248c4481f90f6207a720c6d52662183435887fb12fa377e49f8997078e21aa4bed28d11ab0f3c1e58912918b15248b447fb865a0a5c928472d85ba18343588719078a1fec2d7872d125a1f2c46289848e5b01dc03480170ff616bc12c83c505ba1834358871900e600f4009928d0f9621ac1f580c71bbe3c3c14382a71c821cb444f88a1115e228c3f287f511aa3f6c7a28fb31f763f3c0de82cf1191235638c833b06720e9c4be88d5041a0ff2787c3c50c1a1ac438c803d007600fc15e82fd0cbe1cb445088a30fea401419d83fa92fb25f4494828b074d390600a80130319377e01e803b002a004c0c681b690d718343588719132e231449f47fb85ba21ac2a4932d05fa0f14306803d0d621c643fd900a918b0a2c18e83a7115b484c3f2486ba65a0bf41e2860d007a010435887191ffa1fee393833b0fef22ac8f583fa8c93265c52e893f05160c741d390970fd6090443d89df0f9a18b416c42dd8a9a0b722a5c70909910b7616e8693115a16bc52c80412636292c38b893b26660edc4b1893b0c4e17f42c1803b007e0af4160865f136e4c5c30786b30a721c7c145831d074e1f943f588af10f62144435854f0bce11b46e542dd8a9a0b721fcc31d06790b7616e80412636292c4568583127614e438b9345076e258c35987cb13221c7c145831d074e1f944578851268e154216ec3b705ba00ec01f87cb07f206b416143f98e2e24ec9a289910e3e0a2c4b1831d074e1fac43d886b0fca22bc3f980412636292c35988ad0b5e2964313807700d2005c12c82dd040a160c29c803b05fa192c32f83f9070e1adc7fa854b0c911f2e01d803f1e1d15a619383bf06b50b7616e854d807600fc187829305790b7616e84e192c60ede35c934085bb010498d8a4b12760b743598717268a00fc1db86b709c243441fb907489c300ec01f82bd26860a5c3f28991115e0c743ec833c876f010498d8a4b0d661c5c49d934505ba01dc03488ad0b5e005c12c8a5905fa197c35b84e1266a4d1c1db44e18daa1acc49d86270a7200fc4628e410a9a138486f454d80e6004c034803f11fe031c9a78f5a85bb0b74020931b14961fdc2a6854b007600fc35b8569076e4caa39cc5f90cd10ede35b85690e2e24ec9a288ad0b5e2964313807700d2005c12c80412636292c29c803b0c960edc720831b065a264438f828b074e1fac43d886b0c93179c2308603136e0a9c2368f2c876f4d044b186d514b214e4324874714f224ec3e58a590d921c6c49d86270e72180c23083b713220a2c18e9249074d19269a089630daa24ec29c87fa8ad34d044b186d50e2e24ec9a288ad0b5e296431380412636292c29c803b007e192432f82bd1bbe24ec2b487ca9bbf1d1c53c86c90e711fee27087cb91fe02ec4ec42dd807600fc16e932b00824c6c52587f70d6e153438b893b268a22b42d78a590c4e01dc034801704b214e417e864b118a39043e590b10daa24ec313934112c62314352849500e600f4009806909c24c9c0638a791e7e377c364933706721fec34287fd111139069a089630daa1c3c9a9837c918b0c6c1968991110b1c7c14583a705b6217691c87ea8f974d044b186d5127629642c185390e124d3c47f84e10e8e29e438d885d0d460d8c19692ef1322281414587ca90bb) (q (ReplayFast.packedGroup 6 0x46f428c937b8bba1cc29bcc5830e154dde2c19375884a15e29b9c4f90dcd4dc63e88726a6df18dc2bc536d81ca0bda9b5c40908694da699692fda5fa22a29b3c72726cb4b1c1d453638c6a1b5c228845f0af14d860dd903aa6bf22a439350b7a4f21462402c805111916fe86090b7099a407a2adc5bf0ab54d763bd88b0a6b70e1c1aa486d907e21b29acc09b018d4d5e35b85110e1d4d563b2888ea6a70a0c2e553518d56161c374534f8506173a9a6c85510754d2e35b870aa693209c41d534784c61dc29a2c29d07654d0e990851c8fdf0f5c3f792dea6830c741d4533f8136033a99dc23d06a9464e81d84cd23254ce6137826111214cde35c8356a66b04c4999c7970ec14cc635d91f2a65f026c064532d8c221c9a995d23d0e514ca635493278c224bdc990d23d0e4d4c6e07280cca617207c41e52ff837a14ca97ec7670a5d4bde24b92ef88ce1462971cf6903863d42961c20d0a614ad614085caa55311a428c528988ce1472933c4fb0dcd491e14583aea487207441384cea477038c06651a9a21e159c8d450f5a1ea159c8ad5209881210e2902c5870dcd479e38d92ee815b00cc05651e38e324bf2290c71f0a4121a62318868a39f18b492351898e3a490a848c723241141fe38c92049d8f1c648f148c9809a48ea457c53d20fd228e38c91ce8ab714f42ad489d8d9a4ad244dc60924cd224e38f91e68b9318942e448918a764622445c69511911c96390872491131c8494448878e464cea3f2c71f0fc9220602392e290f714ec98548798e424242438c0511d8d1ed613f87b490b31c74961485388b6122a1d5c71f0755153e29c854e8ad714ec2b5422d806e08b2117c037045d08ae01b822a883700e420d40a9806602a2055c033015504c60238130825f011c0974135808e04d2099c047026504b6023812c823300d408c40bd808a02f205fc045017d09160248244848f012412342438092090a08ec035023908c601b823084930124124411b806a046a08bc035022d10be025842e8e6b1c6c39a456d8a7615b2409c8a31025213e45188528eef22bc3bb4805915e2162008c8710021200e43888048f8721c43e147b990e21ee23bfc8710efd1f5643887d48ebf222c3af47fd9116200a3e0c88b0f811e6e445879a8f1f222c3c747e18ffa1f82415c84f1055205e42788168f57213c3d5486f90f64aa2432c87b10f1215644988908fbb224c3ee4809912621523f8c7f1101120d63f88834901f1fc44074843908621923ebc8430fad1f1642187c48f77210c3dd475d913a1d72400c89d10011e8e44e87a28eb7226c3ad47bd91361ef2342c8890d0921b644386848eef220434245e790de179a3bac86d0bcd019e3bb80668edf1dd4033476d8ede019a3b0c76d00cd00463b080108ec71d8c008475f8ebe00423aec75d00211fbe3f787fd1172498296fc3d702ea0ea4341871b0756179433e85df24c220e645888a31072147a907c71b241d0e9e38f83a6875f1c7c1d743a98e3e0ea21d6c71f07591cae38c872aa38f1c648e3451d8e3a147228cc71d0a31146e38e851a8a3f1c7428f45518a7215422a9c5390aa51036029840c85bb1c8416e52c98e424cc295bc04d256d425e29f9096a57b0a4c96f52a78e424a9a952c721254948c6027923085cb09cc17252878a7a4a1a2b8c0530ae148ce314926ea42f1c8c91940e781ce485a90ec2832439096602882588873014c21c443d80a610f221bc053086d10d602984348877014c21d47498e421d223a3c7210e8d1d2e390874a8e8b1c843a2474d8e421d328dbc721236d0eee39183ba8447150c11144138a82104a065c04d0195033e02680ce8b0314fc2c04141809e0502066c04d0199031e02680c681930134064455d8a7a15722b0c53d0ac115fe29f857e8afb14fc2be457b8a7e15ea2bcc53f0af108fe01f823e8847010421143b38e460eca1dac72307690ee639183b88abf14f42af45638a7a158a8b4c04d22d1441638c9104a1571c648554e41807e3902942c6132635153630a854ca4a30144942475b8eb60042924c0dd212548ee063809d2427027c30152038872150420786a4a3d31a9408991d0894f17f415182a10d4a129625284a7005d47462fe85fb014a49c28cdd2f706f9465e852914b07ee44a28c4c6230ad945a60729168881b103421b51878d161a4c3855169813e0322866d0cd07ea41c28a6c04d00a20bd23e6c53f04ae1f32882c71d0e3e3172880c6b50b721c2a871c32d07ba4a3a855c71d0e3635c2853c05309dd41fe2a185fd047e0af27fec46309053fd636486cb1a753f3e7c882cf22013c4e1cf8f128ab71ad48f4855a9f971b4c35b8fbb8a121c3a7b1c62b0c462e7238ac49f09911c4e38986870e293d6e0af815d0e1d3c6e35b84af0d493c4e1ce80869e1f1b542e2839d0e193906037801f047d377e35b85110e1522b638c88ac92fb0a2c1ea897c91434af4450497d8c5624a638c8f0e91931a3426b870e90d71abc30687278e321c9a431c53f0f991f9e14b82bc85bb1b3c99840698a9a0b74020931b0e2e01a472087e70d2614fc03a8073076e2554486894310c6183435783c712ce4cc41f582191bbd1f9e16e86b11c8201a4349853f00824c6c03a80730e2e1f9c495892d0c1a25f449f933107d6232410c8929041a392a3f3c2dd1c8201a434980412636) (ReplayFast.packedGroup 6 0x13410145a78b4e210c3c9552b892e147aa94c3df236d538ea71888caa4f14fc36e93e7893e4f9aa92c6cb092e4e22a91c51f107e22dc919466d892e48f2335c66d0bd219aa44ec53b113954860ad8140a47b1c9c91e92a8aa3f1b1c27d872726aa1b9a97fc4690c3e182439388a7113e22a440f929d0ece120c97f851ca6bf20fc304935e848b09a4122551da10a42a41f89092aa37229c432863caa331b549f5551788c611f2a8ac5830c794fae39193eaa8cf0a5414c9466aa271b9c402856aaa2349842ef83a6aa1f0e341fc550d8b5618bc331550b871a0c743bd888f0dd154262169233116a541e40f847caa0b4aa441f88a90e55540e0ba9340aa034c941fd54ff8e421b6ca7ec3250d4953ee30e860b0c7953e62c182fd0c7d4d6e45a88b3262221542a886e9044a4d6aa74d4e9116953de11e86170575213e4278874912f225c45954f5893e1452a79c84f111d53c607782189137187444d8730a9df0cac08f8356a9130b0c15f8233291153b60948352a9d716142a754e990ca18faa73c6950e21539636a839b2371538e8de8730a783185c9e054e187d60502a6fc5c500d2021aa6ec2d70485536e19d822a8df31c2437c836b0af55366086810b0d49535e31b82f2a9ab185c2ae54d3858a031aa68c0d90066011c07b8772a99f1c141d054cd8c2617323ebc80f0f3d1ece31a874c8b331dbc3eb8308848b012401b821b25e209143de87b30ec2166411654cb81021452a64c0f1092546d603d8514a35346a48da54c781d61242a07c081281d5316096800d0485530e22d8490a94b1edc3e0821b294953063c29301015152fe18c827f05021c4aa5ec1ad230552ee229843a8e9718e41f6874aa9731fc43ca54b782d21452a5ad20129671fcc1fe54b1857652be0d482bca5e300dc2c7858525e152b631d8488a957021403e8490a9531c242e754a78c7612248d754a5845a161412354a3888a1dc2a50c0f10922527e0428318a93b1824a4dc6b10e4d5266192945287071b7c31b82570af50dee1c1869706f5525e141845f0e121742a4ac15101ee133409843958dca0e52117c21b00b601743e287e30f76091c1ca8587045d524e28a86b70da21a92255c4ab09761a92a48c0eb0915523e3c78786821f043c352548d805610d2a45c0f7022d522614c802ea90f1e3c3e94781843e08fa032c5590ba1018e031805f00ca08ac3dd87930f02521608c8009015151ee031805f00160034a3d54838f7208b2a40c36d06c61a92a3fc3710d4951f63be80a8a8f702a4a3cd411022d51de10d822ca8eb03e408b5473a6021efaa38c4e9086951be440879928db1e3408b546b8f761e4aa34c119284204baa33c32b005d519607d817d025e1e6c3d25463811a02a40be87a10ef1518604980df01911cce8de92010e65517e35086930701517638f945b10de1fac45a8732a8b719e43409459a4c2515e8eb83a6a8ab09e411f54538daa0df2a28c0ed2431510e0e08147288603ec3c3879b025d225e42a86e8905720ac44b544f8d8e13ec267544d8d7e4a44264544b8cfa0e9aa24c36906ca425aa23c0fb025951160b1834b0741510e04780bea8831e6c0964fc7806a00e401b8fc6a87f0a4c17a543d84be0922a1dc6df0b0150e63dd876ea86f1dbc42185a8a86b4d5439454338d924a2c93b887a85b70a2c16d5209889a4822a18c6c925164d4442a88b2a85f086c1154401841a1002a16c6b117d950ae39b91e5a3ca14caa14c42509a5509e391832d23e15036196940ca84b03840665423823250863c68798a83f18ac930541d838e3d82a0dc7dd067d506640c8810a82f0e1c1fe5217853a485aa0ac269255d504e3548728a7df0cb41ef93ed27dd50463bf8790a81f01ec18c540d87b60a741dd5407a55e501aa05ce750a0550263618734a80f20cc28144a7894e0eca9edc6d527b5501619683db27a1500e12b8384a7e305d49f854018c221caa9ffc10902814ff633d85dd0a314f4614e93d126894fee19693f8a66f0e6c99b53f9852e4f129fbc8b7115247629fac66f0e4d4fce0ba83c911454afe14592bea7e30f249d553ef8db60f7c3a353ed8bf20eea9f5c32d0d494fa627c9378a7b71ae49ed53e78d7e1a929f1c841107e4b2c45b93e2a7cb17941d753e387ae1cdc39a85df0cfa0eba9f0c3d927bf18ac39b5337864a4cda444c6db0c7222229eec32f04b1224e1e9828b11254f6e1cd870ea77f4efc1d653d985260afa9ebc29305ed4f5611e835aa42f0efc90b43b5877e0ed29e9c12924594f460d083baa79f119c96053cd8d624cb299dc6bd26754f2e39387d10e694f262f08518a78f184465a53c5877606841d953c38d9e1d229e0c23d0ab90ed619383b4a77f179428e53bd8d7e04a42645349a5ee4d2426853bb816a0bda9dcc6b10e514ede05d862d05b54ed63bb889ea7671dc43c353b1817618b47fe53af8c020afa9d6c469017618b424153aba4220ea29d4c07f04314e9e91e851ca74b1d9c44b53a380f6124a9d0c32706ad4e7e1e8920ea3bf0f048ef539d847a4e6e30b8562a73321543f45397914214c29cac83f116e1cd29c9c6c30d524e229c8c09d019d4e3e14b9216a71b0a841519290a7171b5c31a8744a713473428c85d70bba4e1e39387d10e614e161e88734a70713ec2985381908e21143b291bd0e4e4dfe2e98730a6fb)))) (q (q (ReplayFast.packedGroup 6 0x2b5c2918cd8abdb22e439b55eb865a4d12a75c60729d557a63549386abcf18bc2bc556981ee55a2af2c145291548c6918958f0d49578e2748140abc3184c2ae55df810201f410c41118f0e5602087c111021d575616b95d4abbb086c12155db810a122aaecc1df0431575e0f994608f634abc3d88212abab159c12446fd8dfa1bcca6c42c388a205a426c949308710ae615c85f10585574e0258772aba301143b9544d8046007400a80292899573e09895cd8fae10baadfc4052b7e5252a36c50328da20baae5c5590b9957262278434ab8f05acad655c588a610e2ae1c45f0a29570607080c8ab7f1e64400841aab7b29dc11f45578d7e155aa37c0f7028a132ca3755bb8f1e045a055c08d015556e61418086aad30514ab455b783b2086205fc08b01a602faadac5b90c261992ad9d4d902810dde1b783770d4955a608b878b0f2e55a216ec74f05b956c608081f1028156be1b4835f0d49242e4858907010d56b614183a0a947012ca51559f802a0074043434f8026006c0434347869e0d1c35254f583d6567aa42d301290901ee03d807f29e956ae22d95a981de122aad3c40b0845216e3bd885b0add569614185ccab470534a3a4097812e0264301559f89ba567aad0c2d701791dce01a8772a8171854a05559f82be4ffaacec49f09ed566e1e387e485d31aa439342df85be0ba4301559983d64ffaacbc4cd025d20c607c833b0231103622985730819019622c80648a03084c41885008aaf155c1ae559582be13740a05593809211142b3876f048f1f14123559181f24c360a88117261a1402ac7c4e3021a0502a5bc43b087a01fc01380caa75305a49d494b6ab1b0a0c13d855cab17127c28486b7099103f607d80fd10da147a04ec09d05be032a3d6c2130f5a045aac4c44d26d5561e37f83a0a40f03c4903558585c6096401280caab0700e422392aeab03023c05e557f87e63a7a73bc3f51ced55f6914887106fd55ee73b83f71d1555e604d9270a8870354a21556d8bfa55b2abbc39b2a8155d6027805128bd55ce026806b05f60c62ab8d5571d1555be2fe81ab2adb0b04a2a82beaad70514ab4c0f70259559e34986a1070a4c2409d91d0aaab1a4c35081e103b60e12601c53d0a7e300c603858d18094cf6aaa8ede9c9f393c99e8e5eaacb19742e355638bfa192434f86a10a7a1a2c028835d24e20d5c1b58112aac31e4408b555f81b2557604680a8a8ab14f42a19454aab7035c6f8555983c60beaaa2d545181d555e701833b1ca9393e13482631c9d55562248ebca5d7086c975554faa9e1db2aa9c0d91b9555463b8876d0efa52163c69484aa9f1e3408e554d81c60b9c18c554b869a5502742c093019539c6aa58e8504be39c2aa5c26d04c639929abc45126ad382632f93529bfb38242668dfc820f03640468106aa9301f403d83a0aa8f020c04283a09ceb04bc73a8500aa8b161460a41078152041c10955438a7a14fc14185cd01060e82aa0c53d0a8625823ecd2010fb154fe2a48e3eaa7b051c0974e1d8096011c70e553b82ba54e6349869f0a7e150421b84f29dd73bdc77586e51d3554de34986a10a7e150c12c83e906fd54d629e854304fa08faa3fc4970a35502e18b8668915f01cc03e80eb01e222ba9e0c53d0a7e4d4c95a8934a5f74bec71a53578a7e150426c8438a5f7159c721523788aa108a37cc03d0df13ba645891d507513b360ed837e9d333a641fb8e849ca7394c2a48e8c9c4705ac043827f04f60af2523c6930d16117497d496184f608fa4abc6b30a920cf249ace4b1d360fdc74348339d9a3ba42668e228fc70c3c33244658c1e105c23284768df3040c04a92708aef14f429f80830102172a2bac45d0cbe5322275c61d0d864982255c6bd27810e561d086e3281604c202bc04700ae3d421bcd2370a01015e02580491f2e3ddc1bc85730aea15dc3f180570e161be438640579bf237ec0248f7700963e5c1bc85770fc615cc02b83951f420dc42558a76872b01247bb836b1f120de41b98f9125ae13aa02bc05700923ddc1b58f891bf237ec0258f9706f215dc3f185731f4a0d747b883951f4220cc372896106763d14259947e872b01247bb805706ba3dc46fc8dfb00963e5c1bc85770fc615cc7d283710d4a12ac25683948fc7012c7cb80491eee0de42b98fa50aee015c6fd8df90d1e1aec1b5835d1f123dc43f18fa1095612fc1cacf95126a3d121bcc05700923ddc0258f97009e37ec6fc837906e20dac7c4839509be13947e58fa10d760d745238f710fc63e921cacf8900923ddc0258f9724123e549ab86b70d760d747b88a471f4a1f8c2a48fa112ae12fc1ca4a4784ee291a9abc04b1f2e48247c480491eee37ec901845108a64d5c7d088332a670d7453bc61723e520ce7d28f951ee215844194a4788a617323f1c6bb0d6e20cc3728f9512c2131c1cac33b1e89015e0248f7700963e5c6fd8df90d7e015c1b884e480af015c35f80491eee012c7cb8dfb1bf20de41b886a5094210d202bc12900963e5c2298fa508a23e8419a80491eee000c02a80571e8a04643c987e306d60e547c448338dca15245234803900620ca49ac33b0a92255a275c0491eee012c7cb857304ae3e943728a77079e24d2272c4e509d61a92a98d23128fd54be16b90eea89f125ca2743b386660a841d9552d8dea1bfc3524843809e) (ReplayFast.packedGroup 6 0x4b22b7dd6c50ef5540e1e49502adf316ac33343e3864e0efc1f1452188d205d41e48520adef0fac8db56f5886611aab79c3eb0a4646dab4ec0f7028a5a72b78c12b09a14d1614b960a87c70f8c9a24125864a04941cc8356addf18d42bc56ed878e0e34a5a959aadbb1b6431c96dcadd7219442556e9878e21d4439887f23aa1f1c8f582daadcb0c0cb7256e7871a58dab6ec5232db95b96310864087cb0f941da56e3840a06dab70c6d909d9496e1f2925aadbf18e4b6ec3ed0e99216e312842d10b55b6e1f5813f0a460802b6cc3c9078e2a52b6bc32526755b5617e86bcada714ec312846910dd5b462d583829df31b8477c418b8fc222aa0c4c693065a0f7493a818b2612062493856cf82ba4acab66c4ab0cba1af21dac18307691ec613687b0ad974804b6256c987ce4b12b63cb8b04ae359299dc3c326755b162f18681074d1de63ad8778a9f304ac120838484a7094ca7c46b98daa1ae41cd8710a9cf1a34a7356c38b0610548f956c18da215e2b5fc68f0d2e1c42b5ed67b17095aee231886ead7318b443756b78b060e0ab5ac05100a61602b59c60105795ac62b0892a8f87090c3e1879c85b70c0c310969105b606f41ff56af8f321e8c0bd56ad88ce11d2b55c16f28195aa61e693b6ad4f08741c056a5843a0962b51c6c50ad95a861ef938ead3f0f7c9fc569da84604b2b4dcc6d09562edab4cc58d2d2f1b1437453ed865a0f7c9f69528acc30f7cb305695816a1202b41c53b2d051d8e3e28762a5b34b649a0569387ce500a92bc3e724ad5a461e3828b0755563642f889ca45f14ec312886e8d7b0f0c35e939d095608f490b933b2b1a116415c80b3245d5a3e198802e8aff1b7c2bf568d8bca0eaab45c61f0c795a2612b837cad0f1b7c12b8380acab0e0cb2a9088909f213c31e56858bc24c12b41c6cd26090ca62c184aa84470ca411156818c6a1b5c2bd567f8e3e20ec42093052596178c1d74223852a088ab3ec03f00760ae2b3dc63907d246dab3cc60b0c0e33029ead3d5157e0f1c549402b80560632b3bc10f03194f561e483cd169d485e35e93d487c30f8490b567581763e120cbc1970581102e205846aace72c841818a92a71f0ef49c756718c3e1902b37c5971b450d061128340acdb1b4c278566b8da215eaaf5c3db2bd559a60298433005d599e13a8258a9af095ca6b54038dbe500ab32c58d1b21598e027804d04014ade17992b705f54a1e9438258acc3476c2fc91b6900b1b1430d858d0ada2014374565faa5217e494a565d90be15ba951c3d12545596e14e83e1077559661e88736a16f49bc24b90b71161595e4338872acab0a0c22985d0aca7185433448578c5e199c42b9096aca305740a0564f84ae1b7c1c1837d0b060e1c37454f98c6e0bcca7c857aa9d30c0ca74564d82020502b25c60d0d5e15428dac6212369088e1198222ac93060cb23c32723bd591614b82ba912f225c27554e98c3a181c275859729d14b1631b838304ae160c96256438c660a4c187861505e60d7415d562f913e177cb17564185261854301563f82ea1cdc39a85df0bba19ec290563da1120e0cb1dc45308694d0e2339342a6e34dc49305639a9364b1c3f2556f8bd655ba42dc53b10b503f624e80fca5e3164497854df8b86537aa49c53f2925129e39184a6a3cf14ec8f342c3a6ae0b0aa36c15128d9564e1319592aae701bcab955638bd6558a3d6c14d0f59529613794a4a407014c90148698c1621a28c4c4672311200e2218802a36b18248da55d584c65752adfc4432b7d57a636195e8a9a3051ca6855098c525422a2dc5db28b558a636c9628ac4f052cb135615829e5852b08c4552c2120c60a78830ab2f052cacb558581c65612b0cc14d022d536e13394daa9530a0ca5453518d8a4d42263c27d098d513613e96188247048ca2655b182b256c2032c27d00c950be12e942e915f17ac457556d8bd655b2a4cc39b29312276312889caa1b184ca865471889e51c299cc6c926712246364889091030514440487b8d9221ea43cc6d910f121c613988708e4b1b6c3924057808a015a742c0df1d091ece36b87b2a73b1af49ce47178bda1c5a2b8c44d0ae158de1819500ac6b0c0c3fb949cac170f7c8ed432b8656582aa87c6ad2a1d54061e395012b354f6618793d8ac674b2c4558728ac071b3cb015631842e0854043562fa4020e9ab16c85f0ad958ae2e985d928b158a631a87b309d21602958d08904ae4ac2970c27f25c1200e0a58405099a106c40185028ac31aec2b055cb889e10ea263c4592b9512ce25984c70d49589e26680fb026158960f9931aac47011c0a58770ac43098c2a49476ac3f1ad42ae409d81c6032c04e921285db0a7c1769212ac3b0394b0dc1ed265d58662ac823eac2f1854333547ba8f6018ab0ac33b0239584e0de9580ac23010407580870042108ab07c0e50195481e14092068143028c0508602ac1b1aecaf0560b865200bab04c0e509151f6618e959b0fb20cfab03c61108ce11bab02c6d92591580e3a792a6ac0318e41f68746abff0e34435935526a157f68ef92232bf7061c0c29270abf30b7c464c0e3119157de231846eabeb49ac32051b5860618fa33bc44f086d0be603f91b485e30be42fc82f08bcf19e433b85e6abe714ec30d8866abe336bc6d38ba91b3a57be2d68382974f2e9c8448da495af)) (q (ReplayFast.packedGroup 6 0x10b43129512a4cf1b1c93353d98c2a4f62ba0c71f2e815f7eb4383eeafbb44cc2a490d0a17f03347b34f9fa17e50947cf57db8b061094b7757d987964dc2a89c5872a25494e120925287b318ac1ec537da53a4df2bebc2572eb95f56314862b167d5f4e1c18b7aa70b1b0c9c257d18796512abe7c62b079e1cdabe6c7d10e6d512e39b87350bbe512aa7cd4f909a55f2e14596b8af93146c34193f0acff59fc28f48c5918a435aa11c0f7028a508ab2ed65d09a55f1e32083f50a655f1630e8736af5f503c969569baf824cb2b44c5852f0556d6ac6883ca7ef5a4496382e888a7114c13e85d0a7e722a49f953218d1e1a1cb4446538ca6180a929c2fd24a52146428878aa5ff5d7430a830f04961994334845d0b994b3e31487309b3311a4b4d4c79914e21948da4c778b1a16146cc4c758d6e1c3a639c6b50c621b3c2ad4c6388a210e262bc3032ef930ee3698710930b261462b4c2b834e132255cc6110cf619bc99092ee930b261463c8c2b10ce2ae41e88c77169349949fb8735107e19ec977498598c6219c55c8b49187631d43a78c7718e60834b3b8984987730ac61d97af108d30ee4338ab92536318a5a4cc3b10ce2ae4631820d185614cc425881f27622d22880c6b125fd156e30985b92b6a44042ad8663259e1c32b3bc8a10a654be630a92f881430284b3b57c3a8225792be0d26b2dc95efe08497bd813606325a4c889169156e622e95b8af770e3435686e8ad3718a485b4c6d89f6470a624c6cb2555261e36a871090cf31dc615861110ce227c43589850e4e471c6368c730d6231d42dc969a90cf261c63c8867189246f49198c3aaf73182429788a10e4d261e4c38c76ae4f0facb934987930e31d43548867189230ec62b8bb7a6565e724c3c98718e61d3cb7e49878c125ee24c2c985130e52744358bb6af73219c6248c3b18ae5ede24b9504976f2edca338c6caf6b1b0c398486790ce31dabd9c1150689219e61597b318f2219c31896f2af6730ec9408c56af631aec2ae57af8eca471c63b57a986060ffa433c3eb187631cc61584890c16118c2918c3b2dba2d24bd496e510e6315c40c871d231e3b6424182d510cd5eb624f850909e15eae3398726af531864bd48b490c565bcc63c57a9adba31e43148c3aaf4f1b3c3a652eb84ba4baaa62c79b0f825312bd2c08b01795e8e10d9592a2a70fd48a9486d8e3a4bdc24b886c8f4f00443d3817aaf431afc1ad579f870e0efe1df93a182521afc9d0579d892e4aa2bcdc5831ddb592c776886aac0f1124b035799888e581abc7d2f32abd519e1e18129273a5e3c90b841f28cd5e5e07b8772a9ef0a4c18783c329ed5e56233886eaf274d54435579187ae4b7ab9fc53d2e7d4a7e391929ea9d30f3ca7456c38c265b0a2b7c6c90add5c0636c9700831317f40c456798c1259e2a54c45f29510e560a58394a6b71aac9ad578f8c2e0f0c094939d047a0b0490b841f01620caaa79c58729e64d42bc6c14d0ee55e2e41087ecaddf1b5cb7745e39076210498292cb0bc60eb2bc4d27910b15e1e2d5855eaf0b211c29757838c3618f23e7c8210f9d51960479464af032c6c2c68b20a8d303dca34577f85160e9abbec60b2ce14d969b28728aecf112c1bc54f3a9e65d9abbdceed0e4d5de61879616aeef102421153e5a3aa49e49f257758d7629daaacc1e52ab11f8e30a86330fc551960e39464aee719fc97757718ce64bbabb7c60b0c815be630e863cad8718bcb7c4e75829639d2239c63d2d8611ca9f2d3e50a3d5aee30896baaedb14e4307976b8e3e18ac145886eae9b5d343f4576990aa516ab85d70b2eb15d9e355860f0aa15d961e18b3aaec715c4279563f89f614ba96fd2df23ae58fabb0d2612ebf4a2c3148d06aebb0a4c319830f05e55d6e96588b90fda20fc24b92610bba147abacc62924c10abe3159758854b0a941578602aeb318a45b5457d8c5e15f2babc42508f95d56b159370aea70a2c45657518c2a1992456c8ad074d5cde3179736ae9f58e4550574d8fba0cf2ba5d6690b015d263048726a76b14e49da886aae8f013c02681f8a837506c452574588c64dde31e937708f94f26452889f260a4a749e4565dacba20a2129c29b04a55cde3099736ae871174245574185165cd2937c6c32555123e247926eae7f14fc2e38ef6ae7b0c741a143d987b24982b9dc31d0d8651661ea862b05165162b9cc0b505f55cde2d58664ae6b18b42318866ad7311a4b5c57338db61d262938748ae6317e415f572f8c2647cab96c615057954468de92012a215cae30a82be8adf188c2b7541f87aa507ab94c31d276a526ab93c6db2e2d56161399584ae4b02840db572387a658e2b90c21f0d495a3e197968ea3a70f2c8e9571fa3024614372914aae3b1b64352571ba3aa5b148e457178e925c5c3a65719807e00f41ad57178c621d62b26c1592c995c561e7941eac870f9cb2146858e361a12b7dd6fb111d5c4e2129088adf71c7c8ea96faae231b7c84b570f84e20962b84c62b2e115c3630e860926e15c2e24792a8a8b71fa4b854685a8b61a1498292cb2e1722cca88545b8bc6516ab82d70518d60f3c5a257098c522d8ab83d6330fc94a7e319929eac8318ccb20570587960f1c5c85703884a5bbaa4fc07f293d5c062918748ac6b0e34b1a484d8e5221341fe56ff8db61d1ab7ec6db07d6) (q (ReplayFast.packedGroup 6 0x5fdc60c4a69870e36b419a85892ada29bc535869f0d42150c2a080b1005e067c7148a690362044c1d283671d3d29a629e8d970c1a0c74359869f0d4229a419f811517fa044c1e4813b164529a629e8d970c1a1f7445287268b135fd4bfc839b2aee0e7c29e8d970a7e368472f85890b16306418e97f905620e1c5348a6d1b5a18342c186b3035a068439396cb114a1f744ab978f096a1d5c8c3578f9c7e371c71580d9029a5e3a72fcc19056209fc1c38a6f14d61a7c34597fb010e10fc72f845908be06cc2644e5f8a7a365c359831d070e36b43068a6914da374472f8229035a3924b659801829a03643b897ffa55e1df43c880a900125862bfdc2fd061a54045d157f98a7a365c29f8da10e96161cbfc57f58a7a365c29f8da12fea5ffc3a585872ff55ffebfa95772ffb17f42f592e4aff717f42f597fb2a824b92bfdc39b2ff31d4cb9f57f58a7a365c29f8da12fea5fde1cd874b0b0e171c75557f58bfa17acaa082baafdf02c49385579821255e2be4c70d0e96161c77b57b58d2614f429f868b0b8e09dc387845f0b955d6e2f985fd04960bd21c7c38f0ed9509e29e942698273074605858718255ce65938b232dab163458e42a3adaa438c1515427893e1aeca13456f89e610942b752e988b64ba22b7d2b924ee15bab6ad0e303122e7a950c02d04aa10da5cfc49f173d438e03a803d0082438c1ee92a104ea5924ac583a08547438c1ee92a104ea1b841969309027e59240c195472a92596c1dd96310546032c0fc56cba8361c9ab4ac5090e1547c6b4791f0a77721d440d861f2efa3ff417e93baad1b125c9c956878c221aa42c69655aa364cb2a2bc5c30b8a021a9f2c5832e5d4e7e48b80bb11ad4a0e03680712c061454927c6d9093e13da902c9812f0925c64b889729b274ae44c24981a4f21d949778673265925c64c084f912e226546c986730cde14244bc852f1092211441391bd099e48cc21689991ace26124b8c98d12e21aa44ca4971930213e44b889949b571b149024da98c525ed26c9c98109f225c69b489709acf18d436b96b49a1716bcb60418b83160d0a665d2bd18f702d424144f7809e014c27b4c1593a627440174b9f8d6e509a58fc3f522e51d2e3a58d6694c70904b9c488388d221644418b0894c30574acc474b94c230546d4875914c6332c44f929d240235d463d97c92b362c7c5cf8d0b0e9535d614b83c12c15298e6d58a631aea0f2c63d4d518e3a541433f96b89a7f125cb414a639b5635443e88cca94c30f0c530816f2c8e31ec0ba8b1f14c636a43ac8ccb2306227c94e91bd1aa236ac685c5231a7e5e746854a6394c205bcb238c7b07960f1c3ac8a631b5529865308da894c722245cf4a6194c2298c927851d107e22a443594671b25493e2348d0aa3835a3490a4521851614826c4c62b1251361e1be81e90701332e665872a9b0311a4bce930b090d35ee36b9600999718446654d759aea0f3c5cf4d7587a248fc58f4d51a41e342a1d7c4972eb64f941d788b10bbe4982695d28b24ee224265bc7dd28b5319e227843897fb0c7435888ac971b1b2c9304b098d9a493a1adc35b1aa1217614593b710ba47021adc35b1b0d25f61e3912e86b725f41ad8cb694631c7c39388a7113e5b2cbe544798a721834941886a86b7119cbf7883f06b6319c23c92c1161111e623c86b10d5e2ff45188d7488f318441ad8c670e4e227c90084790d06125c69585230db25b74b8b8b8d078a5dfa23cc4672fde20fc28c447188f2175c2384cf78a7e14f42e64a338c225ab24bed7fb1b120d6c63383cb1b1225f43148cf692fb25f46c08d8906b6319c49482870bca0a2c5c6830f1466227c6c491bd251635ec31997ef1042422412b842505ea5a5467b4a3386b6319c1458b8d29365fe2494c929146619d4a2b4a33a4c219bc494497d9b1218241ad8c6714662ff4a4e86b1114e227c4be8865237a2e34149861d0c120d6c63383cb251635ec96283e719ee4e7c5844a339b1218743048a33064a5fd445388652caa185c25585832daa18fab2ac6091b1218ec3a897f5113e46f419286bf0c3a0f0c6ba86af06b6319c1e597d91d5e3ab44be928b0d962e346bd8d2b2caa42242729686afeb28c4bfb57ef9b0e22a4bf78d8110d635d4a4e8bfd146328cc5189466afdf361c3f688a906b6319cbfa886b1aea5ff45c694f717fa0c7435883a707965fbc6c457fd86b6319c45487ed078e5dfc33a87272ff7184465b57f586b6319c1458b8d11525fd4bfccbfd29ee5fde4358d74afeb1764454949aafe714e430784630ee95fc641f88b710824b2cbe857ef86b6319cb3d8cb71aa218449a1932702ea34ac2918b0886670c743f286b12e990a8619982a107755fb67c5909b038240cabf5d03703823e32927c625249d5966364938686b7361c14b925f16120cb41e095eb268a0ee45c68d8902de18ac6a8876b2cb10616b238187030a49c41de938f064e1afc39183bf02520d6c11992912b5d025604a802ea72b4e5428e57e98d0619ec3399755879658beb1597552c5e1c9abf3c89f0e4d5f9635f803f007a0d6235ec6170d7901563c7875f00aa0462bf1c5230eb24e2a975c04925d5224e38f8892af9305d4be457e1892e05d428f489382ea11a4be587eb107a224c923c6830a3d48360ba8469241a1ea493c91d50a3e1a0c92355138d8e) (ReplayFast.packedGroup 6 0x16a433287070a6e3a7c333869f0d1621ac7878ecd007a1322766c5a9073655dc44f92011d9a17ac2f985fd12d245344a0959b24ba2662766cecd0b0617ac2bb85f30b52199438386671e2603ac072869f0d1613240cd812123a13b3674f853710d6229c40a85770be617ac2c185a90cce115403f86650e0e0e6cabb868b0a6e3a7c30683870d3e3b3490c818f245233ec65d95f70a9213240d98e54a45322a43b39229041a2b8c4548767114a1f7445388150d5e183434f868b253657dc55585492f661322914d29b15a13b3645388150aee17cc2f585830b52199c22a86650e0e0e6cabb868b0a6e3a7c357860d070e1a7c0c492371d9a2f349148c32a46f1a7c3458bdb188648a6264831d022a5b2a766c60d0bfa17ac8fc80a705793a7e2c185eb0aee17cc2d486650cce14dc74f839b0e0e3b34787c53d0a8248da766c53d18161ac452783870d3e17f4350868b099204540cd8729114a22ac3ee91eb067e0c74638818907763adc1e283fc9d3f160c2f585770be616a474ec7550cc916a62d48e9d0aee160c2f585f30cc63ab429e8541055639842a492371d893a762bb85830bd617cc2d4866304fe14f429f85431b223a7476885671ce61f8c12c4e9d8a7a294452780f104fe1a4c35086990a7e1a2c22792ed25c254ec90145a98eaa0bf41c385370aee1a7c2f5868b1c6616a4020803d00d21c1c2644e338d261a8429e8a5126120f143fbc7f710d516a61cd95770aee160c371827f05fa0e1c31d853d1d3a01fc21f830f24a2393c74f8c0b173216a4a80886118e2486c0c48eb7243238cca3b8e349d3f09fc2bb85370b060e6c5238661061e49441c385f30bf61a842f5860d0d5e57f42bb830f05fa3a7c6008c6b2a022e4274fc2fd0d261a847668727115647ac20183fb1d4a083476d83c505622b040d08e9f07093b362bb830f05fa1a4c3508727115647ac20183fb1d4a083476d83c5078e0ac40d08385152a3a7e0f995669d3b15dc18b8f12948f17cc2f58663148e03c478945378b0615dc34985f30a7a17ac29f868b1b3a29ec53c8da70b0e36bc29b86630cca3c3c3868a4701e23a72743c6930d4214fc2a1837f10e2517a29bc5770b0614f46ce853f1b4e161c6d78537183e29ec53c8a6d878605920c7d53f1c65059635c839b0d161a4c350853f0a860d5c1aa8165031e09e4156830f14da0c5c12c8101010e0df428695b1300659320c7c6a10d160d5c6d08e8729de068c0c791d08a6f14f46ce853f1b4e161c6d785830bfa17ac19a85371d3e550415d85770cc23a9274fc68b0d261c4474f833528aa55c46c586930d4214fc2a18ecd1d1638ec106957f1d522ca4438919a9d9b0cd40d1956c9d3f29e453d85770d2617cc2fe86a10bd6199c22d8da102d23a1c077808704325d6c0c48ba919060f1c74f922910db2ff41c045378a7a3674359853f1b4e161c6d7868b0b0629e453d86930be617ec35085370bd63b3438895fd19060c7466a8d710a123524366886caafb1a4c2fe86a10bd60af48c3830f062a0e041f7957d278304ec0f891d0a30f17f42f582bd061e0c549284ecd8aee461c0da8ecca30f29e453d8a689d9b0cd4aa083870bfa17ac64182bd05fa0c3ca808ba89b4b5dec2a74ba78c36187c68445778eae15da2c4c07900e21a4c34f86a10d321a2c0d3819523d115de2bb853d0a7e16249a9845d1dc516262bb85891dee36948c385890a7a2e9c6d2839b14a2293c76685111e253b364578ee2974f3694abb8e610a9212d476245778d261a8429e853f0d162e9c2e385771d9a1d5c38797b508be0df41c08bfd278152967308e9b0676384a0ebc6930d3e1a8434c868b03ba075c8f44ecd8a7a14fc03f807d0b95369629f8da49d6f35e41068b149d0f05a407086930d4208640f08ecc9b4b3a1c2cb85851b493a1e29e853f2cca366a5d3c6930d165fd45d385fd0bd61d4cbc78e870576069449a4e87974e1d4cbc797f72aea00f408092710bfa17ac74380b1034a0b02743c53f0ea6162477b8ba72f1e5fdcaba8e87027e5ce401e810124e2022474d8e611d5a392c158820907e6374c75b80a906e61df4a528e729d0f040401e8e9b2c9a3a1cbfd8ead1c960ac41f98eb72b62600e0f491d0aff7074c0ed91d105623ab2743ce9b126a3a1c0ee83f11d6d5fde34985fd0d4217ac29f854306fe517c43882bb035e0af2bc7c6a10d160d6429e853f1dee398474d8e130676304a5d3c6930d421a6429e853f0a861a2cbc7823f06ba02141be83812ff6042409e813b24065fdc3a991df07de3bdc74d8e731da20b145d357fb807e55d493880b1007e55d493885430a7a5e3c34986a106ba0e041be823f010a515429f85412ada5f248e881f12fee1d4cbfd82c5086e3bdc74d8e731da22e9e609838d0ace2e9abfdc5f30bf61a842f597f9abfa0fbabfbc6930d165fd63ab870caf931a84349837d0762026c6c3975b07dd5e3e1e187571d5955f634986a10a7e150c12c837d1b0e0fba536c6930bfa1a842f5853f0a8629b272fc6a10d160f0c1ab85fd0bd60afc0d18da1aaf638ea2c4ca6b0b1231fc5378a698be617ec35085eb2bf9162629e853f0d261a8434585890eae29a42e385772f6a1c3c1be838108be172c9e0807d17fb077410c4a6daafa517a534c53d1b2e14fc6d086930d165f222c4c53d1b2e14fc6d0858914d2))))) (q (q (q (ReplayFast.packedGroup 6 0x38fa74cc049008e39a41b58e1a9d1f14f429f8ec50e0a5592745c0f10cc2124273fc43f1826111426f8eba86af1a8434582ab06ae5152739c1a51d45399e0d48ea29ccb053408c4e6187ee39f26f2c0d501ba379272fd57f1d15394e2c385850e953926026805105f538ce31f926b2e913896a4f92b49c235f944b34e09807a150c2a0809b020600ba6cdd79b0ccd361e35793269a6f34dc7644d019a02390a69fcedf08963b5a69bcedf0ace39ba680ce350ace39225fecbfd1ded304e224844b1d7d2ff673985671da129b677b8ec50a9239824b4c53d0a7e1174704457783c2486229bc45f098f0a0467b40af871a5402040c4c70362131c05785370aee25a40da808092d314f429f8283182515de29b84c7015e15dc29e8541073a0e7cb088969056202044ccc459084525a62f985eb0cce1c1433445378a6e02040da84c68a971a7c34584c88a6f02bc141869f0a7a14fc3458a6d015e1a7c345854a898f02bc29f8bfd0a6e25a41cb8999069a34dc2638d009a6f02bc5fe853712d226641a4808181023aaa680c69f0a7a14fc3458a6d94da1732609c4590b9926665fe853712d217f42f583c3058125a605780810aee1a4c2fe86a10bd65504aa182c1057a461c13f92b3061e51140ae8e11070a38941f781b92ad114de2bb80af17fa55dc1cd8c13070e17f42f582bd05fa0c3c29b8d0119062ea4a808c1e8a6f02bc1cd80810aee1a4c34f85eb0a7e1c2429b804f00a625a452f8941133213ccacd89e3141a56343f54d01815e17ac2fe95770aee0af417e83871c66291c33080811dbd291e2f58069148d304e18b886c97fb17f42f59319010217f429e85eb17fa0ef4b2382c1044a57ec5288eed14f52ff61e0956c94db117c2644537873e1c14a6f418f86920afa057c18f0a6e36840da80ae94d31b14aff40af815e14dc436c5fd0bd60af22d4c27704b114de04085770a6e0f0435086930aee02bc158918706fa0f141878e870a7e45341f797e514f2259c52e893f132e04fc38c86b10fca0c7450587e91a7e28921aac27324a1063e2bb853f0a86063c6c383548a6f3aac32e8eac86ab063c74380af2aea15dc34985f30bf617f435085eb06fa07741aa853707de1924afe45378aee0c3c0c743559d0e0774aba81a90326472c1f7854d2af90d462f585fd0575063e2f580af0bfa0aec0578d3682cb1834b1c40af8aee02bc0b294552a6a3a720b2c03f2aea15dc34985f30bf61a842f58e5f1d0e09e4187925106fa340409f97f8823f11a428e40af8d261a2c0b287112a6a02bc1e1868b024902be2bb86930d16059438787110cba170ca9a803f2aea1a841e18357023e02ba0b2c18f007e55d42bb85f30bd60d443339455055605921a8c03f2aea1a4c2f985eb0d16170c2e28703281619a40438f5b1d0d063e2bb835110da063a1a8c6930d161c4432d870e831f15dc04083510d261a2c0c7870d0cc23a621a8ce49031f197c32d893481031a4c29f868b0b0614dc2d483550e2213e45348c13031e0d440408d7f272e21aa436c03f08b655d434986a101de05a4043827110da0df2040c5770d16160c349871106a200fcaba8a6d08b61a4c350853d0a8608fc1ae88af01020df41c084df17fa4bea1a8c6930b061a2c388845b0aee1c3433086a10a7a150c1a8823f06ba0e0426f86930d420e041be8205007e55d429f8da11ca60adc6cd8d7f041a4f0458e43518d26160c34585770e1a198435083511cab0f0c1ab4e539ca60fdc73f85671cc9394e73385671d1d366e34986a1070255d42a185412f9204240174351840a0d446d0418f831e1a4c2c185a90d160d542bb870d182619842fe85eb057634de2fe85eb295d063e2bb86930d16160c2d483550e1a304c3308a690e2212d4729818f07ee39442a48e7c982729a41aa85770d261a2c2c185a90e2255d42f9853d0bd615043338e8702be34dc6c884231825364601f827925cd361e139830f04b1137e29f854109be10e269bc6930b0616a434583550a221c42680c53f0a8621c474395750d261a84345945505560ab41ab81012c9a56c46c391d09827396c2a48ebc94d314dc2d4853d06aa1a4c34585831af21c4453484f90a5e13e429e8849108e209c8ea87650a1234dc394853f0a7a36443668a4f031231c434986a10ce619d4268812b06fe0f141f3977f173129a629e83550d261a2c2c185a91af214fc6c8871109f214dc75b8a690ce619bc2848d370a6a212441384cf085a3402534c6930b061a2c388853d1af23adc29e84f90a6a211c3b2932d19850d562c185771d3a29a429e83550aee16a45278d9b2aea17cc2fd86a10bd6304c3728e8b055657f48a64c138aee14f429f8e951d4e0e34155914d077a304a534c53d06aa15dc2c185a91d0e057c5348e55062e4bb272ac5f30bd6116c3aa866294d30c542bb43558b523a7c350868b06aa515415591ba86ab0d5472a85a91d3e14fc7668577229a16a429f8ecd2aea29a21aac5a92aea0d5429f8ecd14d10d5611285a91d3e14fc7438ecd2aea15dc1aa914daaea1a4c350830f062a0ac4928957d06f90d56112853f1d9a17f4350853d0bd61a2c1aa8e8b1826555c08097ef05813a7e74f85769d9b29742c38a74815f49c42f58541291202bc8f04e9f8b063a762f585f31d3916a62c185770be617ac2d486650eaa160c2f585770be6) (ReplayFast.packedGroup 6 0xd43b680670f1a203c72b8df51c5a003c0cf8dca801f3b24b0c94d1001e387c217836b1a6d108e0308f0f1ca9084e6e380611e1e34fc26f8e1d0b1205541c3853d0a82108c26180831cd2380c6e0877106f21ebc2658e291bfa383cacc8dff042606fc7024e299c3a05541c38dc10a0a1b8c3b6878d023a0cd4aa34e0380c23c3c69f84df1cd2130c6e38e1d0b12067c0da8e291c0538161b38e049c5305546fa8e289cd3018478785891c42554a6e0c035006e00cc6e08db29c3b38fc1b58e1c9caf132c2c4815500c23c3c764804b099a3b6c70f815d2b3238b46fa8e558986383226fc4df00c1371e0308dc71e1e372c710c1b51d4937d607c87729b8f16246fa80611e1e34fc29f8edb1dbe39547068dc71d2a09bc72b8ecb241213a4a688e209caf09bc2c480d90066012ca5197fe9b8f16240308f0f1dbe39547068edb01b200cc6fa8d3f1d261b941378dc71cae3b24025876d00ce1e3441a95e50a06387c2658e6783d6149a72bc58900c214fc90484e929a2387a6e3c58900c23c3c06c853f1c5a371c07c95d29cab130c0304e538be617f429f854304ea0964910836501e24db26e0cdbb2a963702704c04f1c1136fe06e80d91b7d38fe02580491cd537d60aa8c6782a63a52606c6610eb1162663380611e1e162472a80831be9300e29f8c031cae394c2cb8c0c9beb038410c81e31db516266338e3f00c206ac72a807f0106162410c81df1be9399607d8e7498cf319c0304e618796261272bc53f2a8a300a72ac53d0a82108a263c5f30a7a17ac29f85c7098e19a271fc06118ce018471f8edb016a14f42a081ab0846162403f80832bb138fe78780609c570514a344e1b825208fa703c77f0151371e2b88ec89b4b0734ab447c5828a5e5a3c4c7c50f11197e29e853f0cbd319e7878e448cbf197c95a49998a7a15044cc47bf8e8214aa2fdc60d0d5e4a3226fc53f0ae107561ea808082071abc3068da4812b013c08480948203114426f406180c2381c29f8ec102021efc75f810309d23aec02584430336069c0d88e2b1c7e371c0aa803301b2557c3be87711d7a3b140ea8e8d2a960dac90e8e4e82b3013c02984f28203018470381012c9a040e70d80611c0e066c0d38e2b1c7e319c72a41019d820184703803d0bf617f4081804f02b20404acc81f324e202940d78ea28207386c0818e571c55040e76080611c0e00f434986a1020606040f7930924e1395e0308e071ce606e471f8e55828e03ec0308e070362371caaf94410ef937ae22d851498cf018470381bb038238ac6338dea9c1304049384d91825255b2633c04d1c11304e29f854118cd1efe03084b91c0d0466980955c80c3018475e40958a86150401d809480c709cc171925080c3018408a86a10d1639540308e8d182638fc7308c131c7e018c71580f900c23a340a787bf02321e443dc811506ae395c29f854307e63ac4438942f1cd1304e03080ef18263a1c0ad821903be3b02609c0631c5603e40308e8d029e1efc08c87910efe39f47338a471b8d1efe0318e2b00c23a340ea814f022a00d429e853f0a86150419d8e571d460d5c11f9535056e39f40428ec31b8e036caae877d294610dc75d406380c6065471f406380c603546f5961d1d81018e0308e8d029e00d429f854307e60fdc7518eb11cfa0aac0ce88711cae371c734833b0436018c97541d58a7a14fc12d826f04d63b0c73e865f08ba172a0a1c88f0dcd018608a869f0d1613243df8e3f028639f406e8ebd00c24c040ea885292d309b4a5141d581d603940ea8dc68f7f06543df41438f7e050c6e3819d1d45050e030930112d2050c0eac2c31bd5050e4b481430f7e01840ea8e3f029a52120eac16703aa4b4a4b4cebd01e21efc06c80d31c7e37ac0ea932e82871efc751814301b2064c71f4143866a018498080a90012050c95989690e0e3b124b4c3352a82395c75e89691d8609a474c8ebf182605443b9414380c21e340a181168f7f3af403093011c5636446e38a471cfa39944b487bf1d8539960308e2b01f21e3408d47bf80c24c047158d911b8e291c3df8e7c948f036caae47bf8f7e38fc19a85831d7a03bc0b38e2b1b22371c030930104fe4accaae80d31bd60134523831905c655549694a478cc2291a6c8ce671c7e1efe715806108531e34ad142c3811602a2124c0f91cc901863cc806106d60d9470d8eb12ad6070c0e48e3f032a38aa030ce6908520184760424383ce4d62030c3671d621efc34f86a10d3214f429f8541048601840a681511c7e3afc16181df2b2a3aec01182491d861c2422f95a4849357542b38deb04920384a69424386ce3ac43df80351b2239fc121821b1cae55041a48ea2848753741218deb058a07cc0664e7f84be098c73e8e8f1d8536460ae804f0a7a14fc03f8e7f04ba097c1318e571cfa3b0c6c893529cff034403f83671d6201243df853d0a7e1db473f8ec32b4a55dc72b821b29ba3af40728dea885339a402487bf0f3200d434986a10d3214fc3458e1b070a051407b956b0262132c74e8e7d04be3b047558e9f00fe034475392030eda37ac75d82cf085250f274fc1b91d3e08646f581c11c7d3aae0a280f70262132c34986a10d3214fc345808302d6480c75f94951d753a9e0728ebc9d3f06e410c8e3f0376586c7154e9d83723a746f582e724753a760dc81c128a2)) (q (ReplayFast.packedGroup 6 0x1744020803d2b1621ac4f9c6f9113e46f495c8a5313e534de14992c494a70064b1e49f38df227cc2a68c4914a53406120886291c300fc020939b11c11f1602387c4961f1abc996455f8c26157a521c467216d27a6023933493971d9443545d18df21cbc4e5854d0a8a01cc01f804100ee01e42e884930ea24b448d849cb807e01044e589e91489272e01f8041139627a635d939a93971be44d48a4b238e227c8de8da9139521861c18a588df321844de8861144a1be4430854d14d627a453a8a790d52290c233932d114a227c42a929d161e19ec28c4b0f92ce1afc01e80410dce1ba427c838709921a8c70846f990c2153453589e914ea29e43548a4300ee01e45128467265a229444f8855253a1be435d8a4f0ba214641c1867b2bfe2972521c07500e600fc020807700f2160c2cb856125d91be643089e914ea1aa401e80410a32125433d86f8943b00fc02086bb0c26158a4f4c861008200f4ac58a0b144a0edc4b389bd25ee20fc45493cd14f1271629c930690c3218458749a789f61b1c37548e18a9a290a430c63910c20fb416e88e093374b5497b48e1808200f4ac588e1140a28744ec8a65136e4bdc93c82932775238647089c50526285c4cd83b7129d266ea4e87652776269a470c6b7008200f4ac588e1133626844d6849711cb1824a8248e18c22119c395889f11524a743b392f70a3227a424a932290c321844728041007a562c47086b711fe218401f80411a0221ac9cd88f09a03218444f929d25ee2362609c6090e552e4e30893429623071c80e486190c22c3e444854d0eb12186020803d2b1621824ccd04b0e82413a430c1b91063149cb3d480da096507480c480784d21f5e22494d08f871ad49cd47af8d52547a3a9c08b01a65304bd246f9a6e6132232fc6bf064a5c62300c051009e1a8c34a83848b4b014402686010bee0bea2a5c44d2eed137ea6d946b1061091e0e5958083ab0f441e48b50812b12b425f86a480b7556c741400d801a018402d81b51c75016e0d5800d80c2003c20a869f0d16025406d84df001a30ac71b400d89be02540698061001e105434f868b001a018c6158ddc801b3a1c2a5842309be0754609809501a6018402d805f00ba034400785a50cbe391c71a8d011c861014266842f2b9e203400682468cbf486432f95551bf1197e90c827f0d2617cc2fe866106325564b6f87568b4b3a1c04a80d300c2034434986a11c2e16946ec41d58d261a7c0ea84f289bf137c2a5c09501b63a0c0698df100c6018472280d10d261a842a585a58aee0e122a5c09501b63a1c74144dfab56116c04a80db00c2034471b84910cc2392a0eac44f2a71048e00784150a9502560308db9035a370a030c05f001e036406a8061012a554c6d8842300c637446de85891b9210142b381231b6a197c6db80fb0376075426f842f0fae54f226fc5891b92133425c8dcc83ab025406c81231b6a017caa980d51b6201840318dbd084637442c48dc90ace197c6db81bb03aa003c202804d01a236cc2d284cd1b9a116c26f465fac3a373a2d2d5cd1101048e06c809500c2554c2118dd101aa36c40318dbd0b1237242b381d5009a55e409141d5801e14f429f803f03aa28fa091c09501b2048c6e141d58a9236ea091c123007a382404a80d900c203546d880631b7a554c2118dd10b1237242b3800f0a7a14fc1558dbb0a9207540f88209161d07566db86930be617f4350853d0a7e37141dd81bf130a2c3c0f980c50e9a07545c9412381b202546db80612dc60aac04a80d900c203546d880631b7a36ec0079553084637442a485891b92159c29e853f024637140df8b0f03e6373a091c2e72c4a373a04ac09500c20ac475240958a86018429e82ad01aa003c349853f0d16108c0918df71bc215242c48ded0cbe37cc2d2805110e237a437c809506d6376c3888de70f8606fc3728cfd162210b409f8d328df337a46f98ded040a003c349869f0a7a376427984cd2b7e070c6eb8ae90df207e22d2c0d50246197c2c48ded001e01842118df7055a37842a4805f00ba03446f185670f861d4c2d287af10c11d4e13f85f30bfa1b8c6fc866106320bec1f487528f8737cc6fb86930a7a14fc34587111bce1b946c6465f81aa048c2c48ded001e01842118df70a7a0ab46f085490076034429f845b0f86197c6f185671482137a3e1c45b001e035409185891bda101403084231bee0ab46f085490076017c068804f02be021c1398de30ace1f0c403841a8f87086c02e82468f5f486cb10465f80a2137e9708e868247067c026803b012649c426f869f0d42048a2c4c53f0a8219da26fc0612bae0ac4754442388ba197a096c7c30259018606e869f0d4237946df8e83009a024c01d927100c204ac0cf81238362044a030ce19009a00ec0499271001e10542fe85eb036a55ec15d815d04f655049748122801f018425a800e81570364ad194110155084e07c81bd0f59063e22292ae801f01844cc800f1b8e01847878589042609b4134818f08460d9472d9541055a0d2473b8e7a884739c41568e4e831f003c109826300c23c3c737800f042609a46e3825b04da063c0308f0f0a7e150c12c8ee31cb60aacabb93d90eb1063e2fe85eb1ca2063caa0421380c23c3c76f400f801e01847878ed6801f162410982110b12371c0308f0f1a7e137c70e81550846) (q (ReplayFast.packedGroup 6 0x1534486807500e6254c933894b2de6234410c83cd041a430c857406988060edc0348966802b0edc2018967002a1386034895e802b100c4b18583087225541db89670c621534486807500ee1b8c2c383a112b21b5cb7786f911a221ac44f9201002a250c95f894e802b01d400a855e88070edc2a6807500e601dc03c84e1080624fc53c87e70b0610e4976886b113e1854900959b0f96265a3f3c3b714ea1f9c5278a5311aa10e23f3c3b714f20e34358854d127e21ac452889f0c2a215490086e92b361b1c4cb8a0b0fce0a8c17e8907079a1fda3f3c03b007e1f9a2afc3df2a520cb4af1837e887300fc020855e880700fc02084390abe138403b80750742215c201843910ce005c2a682591266291430688c3131623661e3963891871b6c1ef931c90cf1534499863100f214fc52986d70af22914435889f2402566c4c5861524460f7ca94832d244e13a41bf443989c2153403b80750742215c2018933007600fc50e8a4510d6227c30a92012b36262c14b87250cba0af2201c6b10c7601dc03c838d08721514306886b114e229445593110fba21548f588670b061734374964b0a9e1bbc33d867d0d8e08a4223833f02a2230c32d88d907fa100c1e287b311e2148c4e0950513c923c62a6807500e600c400980c704323d74924804505a2166246cc03111b200ec79248d981b26004000800301525044b0c48c390d622ac8f5803b00623ca49c592d7078a0ff4a6898012062012c46184e922b9219e1c6843910d6229442a9351113e48043ee86b10a9a01d4039803d007600c4009803f0082219c063821920de236486a8f2722ae3f947c386ef04520114223980091b30e3401e803b006201042cf859d11b23f847918f81029a0364022808b25e923662ce859f071a00f401f854912ae3f0c7b58efb06420534ae848678a9a1be4496959b24b6219a21cc03f008223642af88d9071a18c42a68075002e006403b8079145623c437c8259147e5bcc21c851513da13ec87a916491e328ac2a6892b00ea01cc10c88f1079a083484783fd0fea4754acd83df1305236603a807300ee01e446c8a1d14592366358858311b228744f6943524cd23661c686312de601d4039821911aa294c478820d2132196c84948d580ee01e450e85cc90af215c50e8a4a90af1384538838d0d5a153449d8db113220f1cacd87e910aa48043f9863126a20ff451b8a59041a23fc37c858324ce5bcc50246f98dae18c400c80790af25bcc21a465f863a5d34acd44e1876e13840348a7889c3138403483b71379138627080698e9e185403444e189c2010401e958b076e282c52e83b70d621ca4453881f0b92277a270c041007a562c35b86b1076e11b45058729113e4a7497b8a2488db218c2d786d50e9e0b741b2870c876f0edc270854d00e600fc03b846d0632197c868446d88da1384532830311a90ede23684e114ca2354181865f08da138453288d50a9a01cc01e803f008201dc42b8319079e3f6c1db896306760fec2e887f91496219430397dd0df1215e32f885708da29c403a80772cfa23644c883bd12c60e841c6911a90af13842a6807300ee0c6232fc4e10e5e1d5a324c31d28b1138646a846d12261384538967d0c2a0bf4324865f052e258c057899089c3244c236967d0c2a01a4324865d0cc2138414b899089c311b427088d505160f54315846d063a566ca2c87eb0d821b2491c885714b1244e46a862b08da244c53883cf12420edc4b187e5128b4b2caf6492188da4c5a489c61511aa11b401d803f0d8623644c88297077a0af44b183cf2e2a0bf41c691be91b31b0c46a846d28b20c741e1896291ab1534236893a8ad30f546e0446d8ad2153401e804108da235444f91bd123231244d0958b13621b0c27583d907aa2364871896c91ab11b42b4974910d61ac402089a9273a2512236c041122611b445391c7265a2c3c6df939d148911b603980790ad218ec249803b0e5e244c3a88f3900824684236803f21d23b8430e88d50c121c6c2a6886510de18f432085830a921584522892b059213aa489c56911aa3124304854d007a0104ac58921076e252c358969a91ab18243e1c8b10eca1caa2b4c5690f861d2c3548dc3265a227c8de8da913a11f0e2a68569126218ac6e1803d0082562c4fc8a43142d15a601e803f1b6a1afc2b48db500824e7430a8dc30c2215343e18913130618ac1e786af26e21b0c1db898a8f87370c308854d11aa0f0c020939d0a9a19243e182871b1224aa6dacdc71b6e370c3088727113e36c46da4dc78d5e1ac46de4db79b8e153450e892b10d6227c8de8db70a9a00f402086c30d9624ccac589209b8f0f2c30a854d079e1f2c4894dc58d964e1a6e1c9ad143a26a42a6891910d6227c8de97ce9a1718bc6854dc1851636226dfc6a90d62257a6deca1d12a9294e3098a529b6f4984314891a9b6b46f42a688d527bd36ce1e1865e9b6318543e54d3f87aa1f92529c03f00825e1a4f9c3c12cf923863e8974890c322d443296f88f8700f401f967d06a60bf41c387f68df3187431f45d1807e01043e1454d8ba21be401e80412b16238450286cb13e622d44328a530a9a299430e86070c7a160c2c2886094a7238402085d10d6e00fc9cd8a4a93e7174437c92b90e62296430e87cd14c9238652980410ba200f4ac586b711c218244f9872a94a7) (ReplayFast.packedGroup 6 0x4c2524a1d802647a250bc01323a1282e0098f128f6b004c3da4a0580264a424fcc01324e127ce009922093db004c863402f802600ba043c013010d028e051846a910f1c84b8e42df853a1c8c95b82fb05e6026c04f8657110e1a8416f4185802606124f2d7cd2e91277e31c863504b12766009845b2599274697181cd038a407a02ac03500a923de0b388f688f31c6423c43af8d960eba42ec3d310b927061e9920c937b00dc97549b78d56544a4d8c71d2f95262e357898a8aef1ac41fc40e181c215da46ac63911a926b612e95dc93530354b0941258d7e04924d0c6bf29dd265e35f94fe85b70f4c16d49918d7e4d6a4c5c7192769262638e93c89307184cb6640fd8e3a03f24b6c6bf23c5259e38c96ba92c71ac4b83495f8e3a5ae244bc6c3112d257636f92b092b30144ab949558c1657da4a9d0a507e6452a4a7c76523aa0c74a4d85d9074d252e1f4863927ad251e0099647077a1afc094818723f608cc94849438d965d5249fc6db027e1424291929891ab0cbc1f5829b04a2235417d42a180261adc0c49297030654641509290927717f41dd410d870a0df40869650926705d49f192c09263014c02786d30a1249a2496c5b914a124ae0e281cd20352486343868d09e5246e36984f2923305540a986ea816f118c05b8482922713348d5490d80da01ac10c4907841a42e247fd2f72616172216fc2df24750dbe1b786a489bf086c26f43598d7e0d6247bd549043123c60ae958f29012356b3d86db03e60e12468c0132d1e4a3a461c82110f9215e1928856917f125cb854867802656e242bc6e127cd1f9e0dd812e8427035410947cb84ca0b34aee46f9880a110420d45d183be48c22e5c38d023915ae06c8f388abf127c369931289db1b8427684f3027e14aa2a7c42d289d153603f807d0b9d139e2b5931f08f913861bd93dd06fd10e610691e52f8910d637a86ff021d100e22d8e8a8647187c432881f2e890c061f497d68593118c30f847c858f1b4c35b96948503185415f82b90bf208946cd4079a5ee4a74422963e80ef01dc85883f1213101de1fb915280eb00dca0a40738bae1caa020d29d2402482a01fc013010e4b84140870c807b004c078920725c21c32018c6130b72587a00cc013009e3b4a00ac5e90bf20b02009cdb3002626dc0098015135a153448c860900625f04a4e401798f25272009c54d0026246c00a89d10c4227643088031293a0c0cafa40138a9a005400989310c3e24ec308846300e601e424683010062005c01f8077058e00649e688a7103e219423e863d084a160c16496ef04b224b42b390c8803300541808031007a00fc020807700f243847fd833b22aa0c8c00c807525ae172c2e885ce80eb01d403b94ce80330c040208031007e438401e8ffb06764554191800f0e4201d400c807700f2467c20196ef2d024b5c21a83612b0e139a201c54d002e0064020807700f2096421b892d2206159c8cc432380821d048d042c98a9a00fc02085830a925ac2163c54d002a004c498861f1276184401886b100e601e42468075007a00fc0208077233a4004872833b0e4e457c45388650742174431e85491255004e00a82c714ca184401886b10e3218b40398079091a0c04009854d019601dc1918def265a229c44f96bb2e820c644c48f7b07be0b247c74323858e0054532861100621ac438c807300f2123405d88f706460b4416a84032e6a5f9a201c0150a9a01cc03b83191d010c8e00a8a650c220c04018963924b62622163c07300f20054246830100261534065803f058e0c8c72c8e5d1eda02ec47f83b707d6437a1dbc60b05a20b54bbe973510e50c8e00a83230a9a01cc01e807706320c0c7ec4323806200542a6807300ee0cec191831906064452191c323002a153403a807300ee0c641d083030ba244f452587050a9244ea191c0150a9a01cc020807706320c0c89842c78c1600c438c86b10e4e182c316846300e601e400a848d0602004c2a680cb0062005c03b88a7113e207c43286410c7a160c19184811bde1094b9a96ef058e09647ba43238c1600f401f82d105960b3cb9a8e6d1d66382c72c836506763a42180c3b7002a29ac2a6803100e601dc18c83b70a9a24fc53c949d113e4804acd89f3132d01a630497228077160cb404031802a25742a6890d060601cc03b83190c42258c3048719076e259c01e80130032010403c80cb128e1244b728f7b227a3a0443a87592b1610d489a913908f61d048e482d52255005620183b712ce13842018963087201a401d865d05fa100c2a6890d1b62250c1e389630d52005445f83b712ce00c417488a7114a227c455931110aa48048f58dbd2efe0fec1ff964b0a9e19f41918393072208acb7e86e70f76234422382090edd00ee201854d121a36c44a183c712c61aa400a88bf006200ec17f83010abe0ba445388a5113e4c4442a92012efe19f419186e90dce0e4c6de964b0a9e08ac22394388abf100c21c89628077100c4b1803b087318346de403b9b62100c2a6890d12860f1c4b186a9002a22fc01e803b006200fc02082e927ee229c452889f11564c4442a920123d65dfc1fd83ff0cfa0c8c1c983910dce10e47eb8fc11e02111c11580d9287110e600a840312c6137cb258dbc80d3100c4b1843912aa5e4c201896300d2257c21c89550d5e00541db89670c62)))) (q (q (ReplayFast.packedGroup 6 0x2f1a269c4951bfa4df444f940086732f9c5f98bc91c0a290c44d86af0c461d2c6038df7181d0cde6fe8df12156127c35184950d620cdc7018e05195e184499693cb114a227c1e291bd0e62176c3159305170e0c749e88c5a866f37f485584a9095e127c34a84950d1a0cdc19c86c90d96134c55c8c9d1c12326a269cd1b1c12346219cc6b127120ce41ec84d3265a229444f91bd25721cc42ed862b260a0c743bc85531aae57bc5c24553a50a16bc1c18b8089a732a49428cac87b3238462443398d624e2464b8d19265a4a1444f8d1d237a4aaa19bcdfd10d60cdc31d88a710ca183425486950d1a382a19bcdfd10d6227c90091bd253a22943ee86b119fa12a4257849f094212c434a86a3092a1a3419b867d0d960ce41ec85af0e220e1c19e84d30aa64bbc6f083cb0782308a2a9c38307822dbc62283cf2efd134e11284d3070651245b783cf1189134e435889f237a4a749778de1078a0f2c8ee8c2287b31b2c3648d1b25de327219ccd1d25de327a19bc86b113e46f445288270a8a1ac49c4898b063a0cdc388838707b24ae42a987310c3218ac3bc85790af610941ae84d3067214a40dc95691fd63fc42a48fc48673436c19c8fee8aa721ac44f91bd2572183435893cb13160c749c488a5104e1f740da81ad0342154c1a28dc50c3218ac3bc8579084a134cab481b90392070c294904e8ef32e0ca02898487b30f6462245538642183435883390ef215247db8f030aa63eb23bccf071f623ef42a9c0d928c606fc9e5433793160c8418e831f10d6229c98885530b063bb40818339066e387c0da81ad03421de41e08c588ef316bcae28e231ffe3c247df8fb30096101406c955d011a1de2711c7050cb63f8a70fcff30e0a3f72704d2850b5a382270cc6b927b616bc3ab4cfd9bfa37c467e84b11c2d380e33786cb1c0a347a67ec4af093e12549ce8e0319fa1abc702d3892a4a2ae46504cfd895e4e7467e4e039a3e32bc6ac86cb0c221abc9e583d107962bf4b248c5a99fb356465f928119f937f624f8df11bfa32c46518e031c0a20fcbce8c929c230c744e24e03893e37f46518cb1199a187485b8469192537f634684950d2a127c2548df11bfa380c70892ef107a20fc94e8865116e376c4228e19189248cc6864e199a82182c30e97c69c2334846b68d690d96182c95588b510ca382eb7c85831c131d5c3854e038d1a12543518695093e12a48558df11bfa12bc2588e05107e1eac9778d211ada1b2c9428d5b0a72183c70188b5116622c47048e0b1ac6188c8e48e111c2f0f0c99b4e119ab642ac5fa89c5063a3174a028b890c2a4fe48ef83c1078a0f740b7819521222bfc294835d041a073c169907c9c1714e42d788630f9a1c445c483652ed64fe462e4e099be21254702883f25de118c6774e05893e22dc7028e038d964dec7014e05916e4ae46a28d3b1bb616bc1e797d29c074ae436587310c56380c6b68d630f9a2e22701c6cb0e6a1cc495c88591076209c70192331a21380e1e2862b0c321a8c7018f6327a23982701c3c50d961a5435184951a165ad421284d30256380c51293c49c070f14a0183cb169d37f61ad8d2d1aa632e42338dff107e22dc85b92b90c3a18ac6be8d830f9a2e3a6fbc5ab2e5d37c66f88495093e37dc25484b11bfa22c445b92790ece58fc6ffcd5325de32e26fed23319f248cc67786c30e62177439a84fb0dc64df428c8845111a20ec298882709a2070c8e187552d3a401a6fbc6c31a42328c977883f116e4b3c6714df1893e37c46fb8c97238e227c8de8da919ad37de257868d1bee1aa445988b110aa1d94435932d2e92329c6548cad27ca499a6fbcdf72466339a6fbc6a90d8613ec6f9d3810a5d0f666f98ae507b250145b74df38306596cb8a8b6e9be312549c94def87864f4a040c3c30eaa3abc04088570a4a460a6f4d0372d3a3fca02ac3cb24c2475c9a040078a120d6a002c27f04f60ae2001c007000a000c000805528f9379e01980db255d3796023962708864cca434c53b085a21a26f1c1cb0ea537866ed87350e6e20fc9fe412d8c2e587a004c25f298a1e1c05e8009001604b26eec44f2c11376e45b94091bb622a490787350e6e19bc2e987271a21376e45b97c51152377490787350e6e19bc2e987271bb634326eec8b70e6e22dc45485d31bba4fd439a4ddd916e5d7a6edc7cd055d3766371875894630f1c5184dd78cea5d226e7c13f1b9b1b84bd64dcb84e25a9205fc0bf011653026e4c24f0b665c423f2c3ff264a1f923b1c0490ec626b20cbc3bd2c8e0a5c19392170c2e08f40cb4dc78c125f043954dc38e3a5e52639c6b118e537062dc86629b7f54543854dbdabee50642e444778c2211da2a9c037007218342a94db78d9e1c3a6dac5b90955123622a848c9b670f2c93088b123aa36c63b287290cea3b1a6cdd26d0e4d362644e9277246531e624f91e688ef00cc01c846708ed31ce01b80352e79154e357855294f3036c12f92f3148d29d6366842d0c4a11a424b924308f9004e0098e5294e3004c97441d78026075a535c01328ad2996009963094bb004c8f84a59802631ca2adc0130ab5294e009946694a3004cba54a4f80265a3a0c4c0130311292e00996688657004c1954a4580264b8251fc013240d28de0099566945b004c7114a2b80265222512c0132719129e00984a6894b) (q (ReplayFast.packedGroup 6 0x52b40008ec520d63b1c80280f902361e443bf8ea88493014c226808680030654a568129066a000476890bd01ba3b4c8358ec7096a092413690051e7246840a68eec9da752b476890bd00023a7c0948ed71da604a4802814d1e7209b406e8335096a4684776c00308921e0a769d0bd066a45fc1a48ed29daf52b4768819d22fd3b4e06e8f3d2016053418280030f0651ec8754ed19d3e0004766c63b1d6d3b2e39094e10e7a5362000cec7295a3a7c09483350c763b0c85e80dd1d9641ac00082499e7a402c12487910efe557a765d4ad0c763a7c7638ec3217a037409483351d96000613690051e7246b40a680009d973a7c0d0863b1d864612763d4ad1d8a06d48bf4ec59d3e18ec761c39b0eb13b060f697bc9c0f01447034ebf82523af61e197a0826303dc09840cbadbe032a75dc2d10ea53ade38387589d63112c3e24eab811639da703c32b005e0874bd0418f8096063a000c44b023a1e0c3c880011c0d3aa679c8a4720d53a9622487c4891b03bc2464def8d4637ba246c493091a3a92753c3f11fed1bf637e81409d4b116c2644ea3864a4f4a74fc3251bdd3a7630b8e998d6a47ca74ad46f0a29220644094212bc93a4e0af85149d231d043aa4e8f8096012483c4e8d9d1a3a3c136825f21f13a3e74690ed04c64462746c26104de09ac8784e8ba1f6097c88d4e83a9721be22bcc44f0af13a0619d82ad1ed939fe807904b03823d5273ece7d039606fc0e48f489cfb20340de81bb1e950026167800886df135c1b74b119cf62c440dd8f4e9cf7413c5888f669cef5f0c0544e75829e1dca739c1c72ad11d163a281e50e8d301e89e8f391f3a4644603906a9cdf099c13590d09cdb337c1818b5e9cd71d4c8fc4e698a5e2124423885524f25dc43754e6189f620dcbce4e5d8e3e0a2c31096572dc9396630f846908fa4aecba44e5790ee5a2a2adc6b50ab524ce233893294b31d3c52c4e558d7e14fc36f94fc9ca710b42424e5182ce03bc4334e498526390e29e86170c0538d61e392cb2efd38a624f85070991388e38e84670c8221d493c9773239129c63658734901f013453840c7804604ec0634783806a55422acc0eb08aa122a280c1550a010b964078782854b087417284590ab2569c1524e1f899a03dca364e198e325ca2705c3c9258205d496c4943863a1ac44a147e5878e1f92588c1bd162138260a781531f4d07f629281fc9c0b038c0434e039e0a03647dc4dfd809e01441bd4df180a209dc0434dbfa3fe5f126cec6210c3e186c5b24cfdab16152c2af4c6d8be217a47244c0785a2378a5c1d01103823d5a5c0c549089250da175c2eb22d2180a521c4672ed9262e2eb86730a31251e6ed883f25dd23862c188a18d865eea3bcc84725351cc6a5a93408a43125c290468d863a0e9a33ec53311421caa2a9d1c30dd2112c13683788a37470c9cc93408673182c3224337913e1caa14ec637053a0f6c12b940d256e026c17d408181064e8a00bc51b06720cdc2a98cd525ee2104965883b107a219433e8c83002e12a425786950d1a0204398939d183d1cc62a288551b161cc4acd86e3250a1de4af840818a360ce419b855319aa4bdc41d867d1906005c85584951b3a02047088c1e918b0e1c6f74081866e12c41e193370101154e19c867d0a36005c19b84af092a23142ed8cc30c1a0cdc28d8339092a176c2a948c5a73a176c6198bcd0d620c744624339866e42ac00b851b1ae219f462f8d551966184439588a5113e48044708bf7095212bc25886a3273a357419c87551ade13ec1e1918091c3215435184950d620c74acd898b20fe5a0c5c58d5d078a3594b2795ef1add23164c487288f87182cbc147799b5a1d5c30d860b1b7d19f628d83370cfa362c65d8d550c224bdc41f88a90e56362a33ec337093e1a8c3e1867d137e289494a877915a11f0e19b849f0d4628a451292950ef22c0233ec51b066e4bdc41f88a90cfa500453d467d8a364bdc41d8855002e0cdc24f86a30cfa251c60f873105422ca43bcc529041a477c1e0819521410a861ee82a08e6331b46d7467d8a36176e97b883f1152500228dc49f066e348c6528d49092a134ea00889f253a4bba00bc017093e0cdc6528d231572352200bc3370d8e005c6b78cd3157236ba00bc6cd09a60cdc25486950d461a3400b8cd51ae2369c97b883d10822194965851b0e16160c2d78dad0c165a2c68a451b8eae16bc3e6871128922ea4acd93f91905005e36684d3066e12a4257849f09421a5435184950d1a146c38585830bb635942d78d6b002e58f45c545db8e161b342ed85af157233222edcab9199e18242a9d5051929146e366866f0eae4a142a98ab91992330c3e6886b16ba227c94e92010a36566c0b791df1865154e6598d65265a16bc431889f0e225124b6392012b364fe462f44d3866e12a424f855309a6348c5fb86c70d9a35bc70c8d648aa7352460f86c70d9a36bc70c8da689a7127c254833715722f3465286c70d9a334c70c8cc886731ae41cd858312d90cde24f8dfd19fa0cdc19c86cb177e2ae45ee4339866e37f467e8df1095e127c24a868d0672134c5ee8bc10aa62fb4357886b07b2227c5f891bd25721cc45f7862b10c6095c59945538c224a145f887c31891134e3468495093e12bc6f88dfd19fa0cdc19c93890d5e134c24a937d113e12bc5e292851826) (ReplayFast.packedGroup 6 0x1adc3818707044212d424984df0c76144407380d10fae15aa26fc26d04ca09ac26f47d78e0e1c0c31d88070fae11245fc94c301ca0fdc793902f178a3e1a5fcc3f722c11f5e3eb83f720551f5e31d87d7298603941fb8f231f022f160e083030ea5201e31d880709120fdc81648078c7612243e283f709723f8a3ebc3f722a915ae31d84b50e0615ac24492248ad71c0c38380e7092618ec28880d1044242043eb8807202a406ca6180e51b1a3d242b584b91c11201e840863b100e05242449092900f1f14023863b100e530c072856b09723cfa403c4b91f711f5e31d84891e2915ae045803325e9034606880dd01b6124478a4493897218ec11080e7096a1c0c3838511092612242b5449381a2124c78242b38a920aca073c1b101cd1ee62a186a48a9354cc74642b384ce09bc86740e784421c1c28887030c7612d407382b30a92531c7f145498c760fdca638fd8856718ec159854901ba1ee431d94c68f7345548169161089209b43e24549a98e4452159c63b07ee531c1599027033a37a4ab440e7896a088438385110e0618ec07394c71f71039e31d80e7210218ec18394c71d45039e84280e70925137e746953321a90ace1fb912084431bcc38186b7000218ec5e282a7044212e415986b70e06144437982a70e0e137ca64902d1fc645848aa90d3100e3c9226fc6b70a220a9c284936b299245648168fe322c2434c792844504d25342159c5110e0e0ac4a639146854f1c8425a84a91c2d08865e285130de61c1c28885090e061adc39084b9095212d42018fc717f21ee426f82731bf654dc7028f130d4a08843eb854920050886139822113be1c8415382b3061a180c783825889bf137c8be87d784ce3fb481a8f2d0fae45d226fc1a109bd1ee60a987b889bf054c701900320d2137c8854e0384ce08c47d48e031ff63f340238449287258825fcc1b5033e43647f6903520be0cec0dd969c8f7340847e48f1921c2439c02380f701b2112413787728a930cec785423184ce0cecb0a87910f7208c4a17854922052f1637987070e061adc39084f9000212e425484b50806385c2b08fb9212642ec83990b3067615245e28bf9181248145f64ea3a44a1f1480d4e17a8aa09e4b9095bc9b1b011c6c64dfb80a209cc0434de9a10a415c0dd902686a7422c7be81c120510cae84581bb2051000631d848900020cac89e863b1d861afc04481291c2e0d4a20ec9d11f2242c40e0903a86573a7c13f8089025218ec6f4819501da059ca2883191bf6013470281db018a0b8c1118a05277a1074017832b022537ee31d8e9f04fe37a4076831928a2022409486bf1bf6132434a80171d8658026fdc63b1d3e09fc6f480ed06320b14a2881b9032a06ac20a84af001e3b0c75186bf064a37ea751d4510d7e1a444cb94812b5e215c29282029bf71a946ea87531bf537a631d84891e3e3b1474f827f011204a435f863b1bd20d240db8e170992127c00b8889063208cc0358a050302149c8d74e17882a003c2578ec51dce265c42b8def8a4a46ba6f4c3251d7d36360228f488b37034c7ce4591806a553a1a9cdef09910d1ea4789a8811352b4044411d8252385c3ac4089811218ec08e8eb7000244f2044c63b023a3adc0448195035606b40b484a902524b4c0dc83472ad240121a3c3252f4218ec1a980ed063206e419a834706da37a21a3c3e7064a0b140dc8f290ea616440ed836b146e0d1a2c8c38505c63d421a3cdfb068d15ae7ec913b226244547529026823b02240d68ea28113000431d8e9f1d6e44f431d84b5273a3a7c75b83c3095204a478f81b7064a4cdcbd090bd200a18ec75b856b0d7e0cd40a6811d0f221dfc2c8804f02120db479480a901123b9c4fc94808b2318ec75b94971dce46848d88f392086395422494d10b46166c2c88d8c9e5337546e9834685873ce41618f9c9e3f04a41e182ad064a5e8211bcf691e2e022c11b4f0b82a604743c8877f1e1602a40458f9b1f263d3413787d69e173cdc79a8ea51e1538160268e049e270344780804d010d3c3e89d844922613a961378ea49e0f489cb774e7f9cfa39fc0e281c31e8d0d4e13c827f06a53c1684280d91e3d3c067808f049da33b447b24f059e2a034c7b24f0181b2035477e4e339c663f4277dd11507e644aa776d0511ed2071c80f4ed1925642a2763cf8307e63e3a75ecfe307e63fda719c3f31fa91d167ce81c12085191639081411d961b6c91a464381aa3e722aacfdb20523c8473b808b1ef9153632285d30c85114e30486a91c6510de88d908b07e644ba000ce9f0736000211bcf171f7e39dc80f406588b210242a585ad086d000603284a30d3e1a54351869b1d3e3b1c00081290d7e18ec00b845302ce06b4bd088890e8a171c2a68555046e486494383eb2e4e17441c24745893e1a5431a938b0e8a149a229c065095e000431d8453273a171a229c0651d3e3b1c000863b0786005c96b86350d2a1a8c09497a11da23af42aa845306ca160275ec69f0d36025cb924065864a019474f8ec7000212d47764065800204a431d93bd00ca0c9475e4eed82d6117c28a863b292e52a435f95270bda158c1a48eae9daf3f9c8188f291d563e22769d06b217a06ec8214ed19ace08cc5024ec78c76000474f87050eb13aa614f921305e93a9e7538fe2889b18ec3ac411b8e061d62000c129066a))) (q (ReplayFast.packedGroup 6 0x39c1508015069e49045fc80a481cf06b431d803f010206d45fc8089002a12d425b845703ea41ac85e815f0a2a10fc00a95c3069e490402b80f5056637d40734457835a18ec01f8081036a2fe40448015069e4904052408188b6020428a4413837a3e420e0ceed08263d640e090128543005477182a0882706f40dd8f508657410c8028e771e7108de1959058814b02942aa403f807e149a052c23707ee3b5a01fc0a507d61b3c00a96010a26144435b87470bd217e401f804d1d0a115a01fc0150d9e1d1c2fc85e92c02144c28886b708265d1c043803f073a1c3413e92e48827144c28886b70352115c31d848900de0c6460340a58d6e1b3c10b80b3095212d41f5806b002a1c843a392d70bf217dc2f9822f08261a9405280c1149d12462db8086814b5d1c0524457810e00fc51682bd04fa1c32004c149001111461f8908286e30dc417d41138d421a7c089416982d256da10ec21d13bd0ace15984df219609a488c42a182be0a821a7c085299503460b580d0856b17ac2fe82c085530aa415a8602854f17ac2fe82be85431c840a086db29b10a164cb9548849f17bc9d742318bd25cc20a1c6ad0ef6050a117c4510875087ea07949f0a29084e376866f0ddd027e04f80ce83b7076c1f883f72159076e89683f3210d074e30e8ba6802b18ec75b801502771424226410bab3e0d3c0c6405b8d76535200ac05b02d204ec0e980150e42000425b84a9096a06acbba956d089a1bcc10c92d30d4a01f43c082b8802b016c0b480150a4604ec08593631ace5a041278a648217016c0b480150e7e1d040f181d9042e06e4085863b0eb214442488213035a076c0d18807043e2f1475383f12ad240b210fcfd920ae3dec73990268427078c9eb82931bf655620edc9f906f609cc13882b8812717bcb59401583a6113402d80150de6042c1f5874d0bd217e404982be802b113437996df00b614443818217021605a431d82fd1bf60c64b408279025a074cb6f8205002a0f146ce96790c8247b443f40158e9a0054049c1910126080a0e9c1ad00b5042e085805b02d21c84000863b035a1d64284956f0df9042e02d81df03ba1ecc0ed81d3009e1c8422686b70a12144437997a70bf217dc2f9843b095212d40d586a5082602960528a4e82030c0c3f240d1aa8e145202dcecd00b5031e0178a050825016e068815f0002016c3a0873b09ba12d409d8101101a031caca810b06f9031e00080d100b6137408080f50d6e057c09d873b096a1d0440680c7054e06e40f9800102be04ec35b95bd0c7652aca8e811b1df63b1c15b830307ea1d4c798410181a2057c02d84dd027604020ffd6eb0c8104ee38195c2820312e4080411b9c06451a080c0d100b61cec26e84b50e82113429385110d6e13740af8721020210ec254968106e2524a080c13b03e653d40af804f0e4218ecb7781010236021c244814f816603ca08dc04f0c760a14a55837109521a947108a16820307cc2b084dd29ea057c02784f900020bf4080808713b259e41868d9d0c8221d443e87650ece0a84395852f0c8a041e6bb85851af9040617e81b90ac218ec13994ab2cf204041858d9d0c8208c443e87670a5e3af40a680f92b46084c08387ad0f263db47cd8f751f063bf4249822e820318eca5582731f8e41cc7b28fb9215242cc82690b520f6023c07c840504360b5c3b140f582be570c28a808508ae203407a802929c2031a07ad5bd0d7608fa063c21f0db60df202dc0d102be18ec0a7811b00b604842a494e080b718ec2a48001020218ec068814f03fe2034b40873d02be1c84a70802901ea128c0858d8d2cf61d6435b85110dfa56f470b92031c7e39c403e80c70912016a6c6c3eb029d016e99e805b1c1e39d474b45498a121d620a7c63b02021ecc2a484b9029d29e6a8e8d8d1df515263818e08829f1ecc08080d102be013c39080010c7612d440687590d6e142428886f32f4e0a9c2fb85f3087615241be86a30826293c05886fd0c7612245fc837d2f4e17dc3518413149e06040a78a791b1b0fdc1fa914e94f33c3c7ec91351cfe415a0a7cd8d1f7248947479093209a421483d8f15029e29e263bc2cb0ea519168b090e70676400a073c0e71c65040631d81010eb112ee304951b29390dbe63b966f1b1d07fe20a800f0976057c390873d06de3b2a080c0d102be1adc38185090de612d408097a70be607fc32242a1acf21cac72d41ff809e0a8428487b32f4e18e430c85f90bd2158427c80012cf207fc15e82fd0c8221d48ea87650e56383472d959b1cf908c682d8faf20a608c48344e5b97b230445fa8a7517d138365b58b7b173a29d45c441ff8126067c0ff41018e0612d428486b701a2057c31d8ecb29c20404090810909124cf472d8e451c5a383476f8ec904d2018473fc04b1beb05346fa4e7d930a313c6208a7518b9382622f92ac9b1b00d401c80331e051ee6ade87810f712fe66c68bf89c070fcc8b54de9838607047c742b389be0aca6c6c0dd1e092fe678280db1e2900ae013802a844339fc1104bc59fee55a481c49f98db61382089c11313f1032e06e87ac8127037c04980cb28c124ae83381bb20812036bba835c900f37ec1bd47d79e9a24ac81c456b95c22b6c56f8a9b14d22b62249c0d51e823a047c14221901a39f47a981cd2019039e1fb83f51fbd034631d87590002) (q (ReplayFast.packedGroup 6 0x53d412c4fb18cd653343344faf827600fa7ccc6e107013dce7b98f989f5b0b1c2d786d3093e562c28497629e2f099c13790ea8ae74a842b949b193621faa601d73f294a300a3e9c2a11df63c5a3e0c7c10fa53ea6427912f21e60b5c7be47398be21ce27aac6d30a123d522b9c5730b513e9e93c92a89ee70b347b9450fa1fa44741678f8a8a1b143c2868086892316d42484f7385a23dca7cdc70724813e66a978f789f274e64acd4f8f8d860e3418e83cb2a2252ca7c3c06f00da0e846fe4f83a3aa1a320ffc1ff0a65395e92a85d71cad3cc63518495085a1b3441392551e613e062c6974924d61bba3d7d2670f5e223c2eb97889ef75f6c9334f758d6e4de27b6c583084a5bbc4c24f6b930a0e0cbea4f6787aa2514bbf4f658b0a35727b1c497131137063098dc08aab181c2aa448f892e123a7aed40d16ed3d5e35486b117cd3d5635b87109e4b0cb47924b098c4a298e216881f10be121c5318b089e7b10b44538f3d11493d1e38e86251e8d3d4e31b96c09e9f1adc5029518980f14ec6034f4d88d23d027a5c28b07aa5172126c24d0b6e59aa7a4c6a90dcd3c968448f2528053d1e216853b092e4aa46c08f29107a02d4143885f1e260bea7a0d7f1248e3ba23e8cda90fa2504a79fc7eb1705050e18e81429e6f08940964ba7a4020f1cb629740962314e458848058c6e2e9a3b1c58d0d8a14ec38f86ad071a0c74bdd8f37100a223c24d849d23aa1f6c1d6833d05220a3c3b14f3d90be209c7984f378d5a542a79ac6bb2e5d3cc6a7c8b089e5b1a5c38745e38bc6147a794c46924965e72793c6b117253c9609594288777599c1c2418987ba0cb40c483bb0daa4c22191c60b06453c8e21684e6875f0c741d74f1fae861f8a2f1c71f0bc510de1f3830f17f210da78cc1f7287d3c5631786df0b62585c22795e69e2709045844e198d623862787c2fd27ad0966270825924820c941c24f0b8b06084a783d5c30cc53c16319830f2ca53ba61e58ee90e6d3c0e4a991729e033c04850493b87761a8449d4f01a2920fdc8924efd84c209ac8794efb8542034c7b443bb8d6e54641968a25077516f600282b9069a0e822ddc5bd0b76021a776c60114151966046808f1dfd193e8b486590c9e57e2773c0ef24313b7e35b8c2a9daf1b5475f4ed3864a48b2380c609278d1bde38086f70d493b3e1189616839741447b481cb2161114684d845121193b3637a86ff02ba56ca58fcb1f22513b2e33087569323165c4c8469d8d221a741bf4ec9892e11a4a9146898d121a443884ec58df61bc4352486190c25f12761c25706f53afe35f94fc9d7b0cbc1c04eb78d86538c3744ea78d561ba2247c61d091e147a708c71f1c212e061348b809d4b0a540174ea3a902261a74bd27b2a4920e623488392eb13a3e97b883f1bb53a3641f851e9c2f385c9a044c78be617ac26386629d0304fc1f3837a9cff1b0c1e5831d2ed2470a73ecaa116162c0c5348b049cf731941e58d849cef05ac9594e73a07e411c2b39022818f152cb6185708127024c15e8299018d10de14987e30c6610da72dc45f08b6199a719c45b2c113886007844908823b3a70bc7e90fba543a707c13f04960dea189c6232fb10c461888313010d38361e389629c130c5418b80869c070f241e38a8e9bf70fa4a724df1816a0814b6d4d8f8c2219f26c6c3cb079e29fa4c5c72b13161ca2603c71b0d924d7495c4bf98c662e9e06193d680e75fa41e58de12fe222c428c876500e52e0e1e3977e962321ac30689b1114d294693d927d0e5128b63119658942f22c46f049f997fa29024f2c38d1541277e1f9916693b31824afa8c12909f3f3c16682d11eed072642789d90392072c7a849d99eb20734809484f9f2240ec0e390648f271014220842e8e7b1cf45c18e7a8e8b0f0c1ae413b8c76122409d8745036a04ec79c81a1035a1e4a406d78116491bce07d880d0de51e4e85e84cb0f2641ac821814701f604bc406c7992602557a403c0fb0de51f9e19a8e2a8f273b4c3a2c4dd235d10e61e8843883c318744f2410d8d4604320ebc1e103ad1cf60b78b108dfb1c74b69400381b2000a379c1470fcd1bbe304968a8b83079cbdf4131828a04c2138c7092b8d08ee2e0823a843b09c410e44738c1611ca01ec45b00791bb631992fe89cf189427346dd8d625b2a322c61b2d0d17de36e8a5083ab0f340ea4561858a1d4a21bcdf105e501de03b84368aab213c2a84549879e0f2c59e41db83b6445c8a883f521290c2e186830b010d137e06a8f98847708ec096449381de530a246c6092bea5d2222bc14d028e3eaa01fc03f002a529a0ecd7eb214900fe01f819b03b10d3eaa582b48657222412c42b38d76185c05042a181aa036477f41d98c7612240ec421f8e8a42f20ecc527007e067c01f81ed03b23c0400a803f29ea3e7479c808b0655076601f81d90a4d03d634586a10d3e2872040c21b0ec5002689e910d22c6410c7ce80d7001100fe07a803f002a18ec040917e81eb144431d84b9007e087c0db94c701e9087e31d84b7097212a4246803f01eb00548bf40e7814a414480f81c9216100fe25c803e814b029483281c3202502960df9360811301c40368514807f022401f80150c76222410f4089807e18ec0408089035a0294293834f002a07dc9208077227902960d6863b007e02040da8089096e) (ReplayFast.packedGroup 6 0x265a2b0c00d2a31150e0068f1a820b00340824541801a48d229fc00d244514f600686028a6f0034352442f801a2e7a202c405085d13de3199778869f50041a744c7ab6a5e72240c6130ccd108e36283910b2a1ba2201caf9053a2a1a1ddc6290c462d9219bc041066d0dde05a93d6823f4d7c08f42239c0e088a1abd6d5164d0d560068ea2869f504c5664349801a0dda186c68f1e59072e1e281ca861718ac7a542df8c563d9a15ac46309010a9e186880484fb029c77d40bf81a602fa12cc3e71c1d09361878bf8821b1a5408640998132102a0ebc6370499048e9328ab92555044e3128e5281eb182c71140898c660b7a040c14b1bc9018e366965c80c305342e5403d8886387a009c0370101003e36688be801b003c009803d0d261a84006874126110036006800f0eaa00f60358071091600347e1805300a214f401e80011c820d5201ec071001a131c7e1805300a214fc1a44013801a3f0c029804f0d261a7c29e853f09ee02244198a0313e227d42c38eee801f003c0d98d90801f004c0078061035a065401e94511f8e075caaa8a368027004c2fe85eb057e01860d5800e802706b4007c013001e3bcc0068c0d1db5003e2fe85eb001e0afc0078da100c200342f985eb033e018c13d80b10166044c09180191cb61d62031c5fd0bd60aec007c1b50d3e17ac2f9806300c21d14333800f082a1a4c2fe86990a7a1a2c1e182bd0f7222bcaed4063801a14f429f806304fa173422f812280c7018c6d086a12f420034aa140638bfa17ac0da8fc9057901867798013854e004c0d381ad032a06ac07a4013854e004c031806103663ab2031c00d1819018612c82a706ae17ac1858013084616247108063001a17cc743806109ba37aa030c357061618ec7758c67001e00e420a8e4b1d363bdc53680611e2e50da12cc2b5069e0a9c12c8012856b004c15381b304b30d440914013802606b40d581a7054e065407ac2b528a200f2009c0f5002600347568e910e9903d61538013069e00347568e910eb209fc349853f0a8603d415681b727b2096409140f5801a1a84bd08e770245004e15380f503660aac0da83bb0d42003434980130eb23a448c3837c80271a841ac800d0be617ac00943bb801a14dc09140f5834206d415381b307863f1c13f800d0d2617cc35086990bd6550cb6780f5070a3a44331954c86a303c422d8a44854f0a9c1a885fd0bd606c415f435183660a9e1538541035a0a9e091800d0ac20d441dd82a70162100a1a8c3510e8b00343ac43518ac236843a285eb0be619942b0812326ae388470e8351054e02cc058819f2986558c71c8e711c251d162b08123001a14f429f845f2b4a36822b0c56102461d140d081b50246003434985f30d3e1a8434c85eb0d161d6433383bb1c6628723a2c1b51b7206849ab8e210a7a21b43a28e711c7e384a2b0c00d0246117c67b827d2ff90c2e00686a106b2300a009c663180500361858935001a1c1caba400d80260034ad5830a8027004c350800d10e206ac0d38959061624d4035804d00de00342f985eb0e12514433181b90632374c2b08df8926b004c006830b0d42069c0d58871126a2566916956c926b003428887b490e300342a0c1ab054d0c2e345800d001e105434f8c2a856b1a4c34c81e303be03d2009c1ad001b0c2caba801302520034ab680130a86150409080b1005d00f61ab82b48027391c009800f082a0c2c01e800d2b16144428983572ae21a841ac853d1c121d5c01f8bf1182e30145f28d87178d1d3672f8e3a8807067c0894355801e105429e853f14da27e21a4cbfd14a90c2e7238707002500f67238013001a1c1c6d040139d5a00360d98e470d261a2c0068013007a108c201870c807b391c009803d0e065ff4185807d10a50c2e00784150d261a7c34c853d0d160f0c3dc403d801a24d2009c00d1c8e1a4c2f9853f0a861504009850918c60d241ab80631bda00fc0d081b506161d34722887100c200f47278b808617004c72386930d16003438683490d4237b43a785f30bfa1d044ac85110a260c2c1aa94529703003c20a933d0dc600e43b693011c5a36ec5c08dd09bdb391c28485251db50d26349868b001a004c386853d06925ff43a28edb0d421d04a2943498bd617cc00986670d261a2c00697f4807b05340a98e008027391c3818ee2801b06847238709069205ac38386930a7e15043458ded08b6004c2848e4f18c6387471081b510da00f4027800d1c27392c7098df51c5d37b672387071dc5018e6f680631c7d391e0918e471b2306c46c8434f83620d3a723c1b302450d2600784150d261a7c34c853d0d1609ec1a487b89c6f09943b94db980c238dc06d8db89c5b55747164e3980c23912633ce3918ce391a6f6c04b008a37b27e4c3c32a693f1e349869900a2018c1b580f49c73055c0aa8e3886f746e4a76837b0dbe5c3a7e2c44b2c450eee2f985eb07753f0e038806f19ed09de13b83808a9315245ae83c718653f063708ebf09c646e27d8c6311f613e0658683cb15693c1e36d91b89bd7057c6f58f069dfb119c9ca46538d523e02325c64b0ca50eee26e83ba86eb0fbc1ba943e9d173bf47454fbd8c8e194404b41cb839607140df8f589d2708c415c824f24b208fa04fc09f0c050eee72d8e9286ff0eec1bf4fb981de487a7dbc44f2921139e21384e684b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c401680a2815b166c05649a5995e01cc66849a380021d2a467c3cd2f51062e31c8746806f00d401b88fd0316233a4d0c31b2efd267e7ad874c910b5d24453889f115648e490091eb05b50e4e48c839307f9164e2138593286521369cc97ba8fa3013c853476b878e221234ec4d5007d189e13280dd0612521cad145a1a40246f4be8450d851628c4338867512be3cfa206c00117a50f8e29183e3180209646c58cfb06b610343ab8d850c3e0b1c252c583097510361d1840d2e0a2e44b1c86111975103667d8d5508d228f41f387cd049a5d7495e8d7f04a2092c05a80c50c4a143425284ed084a15c424392851036272c6bc43e38a46096409f8cfb1aaa0d6ca7283e71722362c6e38b111b0a36d46bc42598c4e0f8c3b586c304b233e45e9831d2ea909663b586c307c6127c31386e30a4618a46d488b310aa1d543e8884d052616841878f050fc618cc22e85831d6e1b9c1c384f904b23a0409f83e729ae13b42e6840d0d3a39222d0c6e30eaa36a4458876523aa22cc42a86290d86132c0dc899f1aa62ffc6c1813f08d23d041e591c32f76168473283e72075267e1d19749270e39ec5fd85d90d1921365c78a5116fd1f4636186490fa22ffa3d4c60b2d151dae1f186270a4633ec6c58c011aaa11a437184cb03721d5409f876b2ad240dca0988a7114a227c40a8855253a146433d81ad036a470c80f8f0d19765e64522476b871a0c743ec833f17221f7c3ee83e7103e229417497490ba6332c6c246bd827e116435043e38dc6148c26581b9027e1a843aa8e27066a0f8a313c6e30a46132c0dc86a90d5a2ffc09f86a10eaa116671383e39c5604a470a43e181aa120a1dcc6a90d865c32199c1eb29c902be1f180af0666328c64b8ca5158a0f440398de10ed65aac611433387c632940578ac507722d549f088b124f20ccc6118ca32c8e325c0b79272815f0ee41f18ca519460f84b2480ae87c311641f08c2288b301cc64b43e3877232641f18459194602bc1f686270d523684650445987c62b141dc80af07860fa442643e387720f8c5aa8459194618c40cb96470c2a325c64d816f0a7e21ac23093a6877332641dc8ca51aea2efc65186b1133e308c0578627158a08341e4894f0f521fd440d884707d20ff41ff838d07120bf46428ca112960b7405a8c9f039e074430f83070a6a0204242462787da268c4cf8d87190a328439482dd114e327c43286090c3e5a2cbdc89d90cfa112c0aa80dd060a501a1dccbbf19461ac41dc8c23015e0c741e5962f129e1b243618875193a32841c187cd0b06327c3778c848773328c1e0829724be2b1419695eb07722d540b78c970ed64f8222ccca308b226845df4459993e188418186b10919114e1ef90b086670e8c057cc23194602bc64d8b550c1a1abc2b48d91194902be6518b55184629dc650833308a602bc5df44539942328c255858308b232742d58c9f0c42114a22cc4ab273a11642c183251942328c4d2862708a6327c99d86bd07323822199cca3184629dc6508b5505fa0c0c64f83330b0616ac64e86c51a020e1c1c696d7177d340635483c7134a1ba444791d5129e2e0c5df831b0d790cce1e384ab177e0e34199822500b529de5aa89a50d6a37446808303193e29dc2558a59177e329432486c9193a56246854d019ba20f1c6808387073654045df4dd18b0616e464f91b510ea34fe8ea87651bae2e0a680c6b50516261c6e88ca50ad218242558c9f1a0234fc5df4d018c561fac965923911724a2c16c8d01193937464d28a59007e327a6c3cd8724b6308a6c3c9a319461aa46428c971932361c2348bbf181a504c18e838d0cf6127445288a90fba21543b3950f067e470c374815109fa09a43b98dbb842214ca6c8cc850db60f1c3908c9708d2303424a8963100a2efa6c3c589190a12542348c0c909b21346c382dd1b2206e464c820d1b73426c96d916a909b21346d0c2dd1343000464f484d9b2206e464c820d213626841c382051942364465186a91099361e6c881b91b0e083464c4d9187920f3461195eb16a9361e84d8ca1177e0e3447b914493432684a908f06813f4e4404f4cf7a572340a633c6d30d6e318e24f85368ccb18bc84b92530cc930369958518980b18243364c03863a1ac4a0d949c83171ac4a4e831d03152ff60ba91d293f30a64752437186920dc239cc61113f10bd639c82f497f35a748044b9fac9a06da5c0c6110c1a32f2536cdcb0701297630a853e948b036428042ef8c260bba51bc6110c1a32a250ec5fd22d24af24fccba7113d27c6b3081a127d9265e35a8e2492b32e241818d68926b0c0c5b548f1893e5b82464c6cd1e450bbe143853c85d74c6c17782ea915f05d490a400d801a3f02325c00d0c95221e0068fbc813f003404f4871801a3d3a37bc00d0ded193e006864e90db00347664857801a3b5a419c00d1d890aa600682a8900b003475f47b9801a54b23a6c00d2b650ace00682b2850b00341424745801a3aa2175c00d05d50a9600682a48d4b003447846a1801a215a21ac00d08691a7e00694808d33003444345d1801a174204ac00d01291a4e0068a5c81430034050468b801a4a7a301c00d119117f6006964085db003417644b3801a12ca04ec00d0139025e0068096821f003408745f3801a56ba272c00d09c917ae00695308b9700349f54589801a) (ReplayFast.packedGroup 6 0x7041f482dd06b60c041878293257a39f4a3083c32e5507060518ab511de1aec52c835b0d52070455089e52826229444f87dd10aa4804a87959b044a2a24af096d10b065a5c58241c191de294a0d7c611159104f637092c504ae422431b8253053e10cc2fb8a4f027a500a0a0cb071616028c55a80011542527444f920115ea566c0a08ac9038206bc7c041c19592527445591eb113e480445287dd114e20540518ab5063a050430488ed11d622b41d485df05220a3c0bb81c113b20c1c18281f7067e0d0c1c5876d2602486c3ae8a4708ca08b20fbc7ad1cea0ff20e0d607097506be5448b0b160e5274453881f102a4c9c0d78ad72cf506be233861f031f120c3a98a3281470f040518b07031e4772051d1cb11de0a5c1e080a3033e5caa0ccc467091d063e5858141078a063c1ef8b0c831f5c341dc86cb06b610bc57341418d620004550412f89ca13d2040c04f1ea23e3409780811ed205047a281af03323d640e085570cb203ecb57414181023da40978f8d00a63e5c0278f5101ee07dc0e0841d076225c41068fa1099a110c986408181023e24035921903720502097cf8d035a04ba0a0cf8d009e3d440d295691e8904be7c680811f12014c7cb80511eee013c7a880571ed2051c0a0820b03ee3d141a581af03323bfc7ac818f0aae00cc097879d1ee20974957420b85420374158806083ef013cab48f508283013c1d1806d00d601bc03881b902160702098ce83022d04be7208545009e3d440a3812f09863e52097c0531f2e063c01980570df220043fe876d0efa01640cd8f588103013c7a88141010204c40978f44831f11042218f95097a3e82098c129010205040278053129a1b8424f84b909e502060fb8f7101020adc7c64081866a007c0fb8f71028201440278f7704c23d440a480531f2e015c77f803301023d14098879d1f1a0aac03080db1bce063c2208fa5289a3e52040ceff006601440278f7704c2014c7cb8f510972069c0cd8fa104fa02047ac41f786763d140d98f8c828305047ce415383ca24320a0c04f1ea2014c7cb84cd1f4201ac429413986320182097d4230261033e13089e880ef01249a34075898a06da030c379008b018402284b9227d01868a08fdb00ee011489f8061099613744409028808b44a40d98fdb00ea018402280cf034241645928afd159a03e41a785db114e51b440a9798819f06d479080d900c2033c81480f7110213ec3d640cf836a3c8406c8061019e1eb407c81a120b1033e8a084fd03424164ad180cf025e13a40259136825f06d479080d9006601d48a0804502a63a243c892af04b60e4488d86a502ba1afc1d040cfa28201de022852680eb068482c86e3228201140d98fdb01f244f4ad1878b0f2a1e5c41a80750996149a03ad141008a054c0308503025e14148144045808a3df410580451efa44f407280cf21160d4c79080d9046e4c0403b913f027240a40a38047037203ec6ee91370886565c3ce914103ee2c7cba1914300ea05021a9d13d008a3df406fc0df1d0a3c7c24442378f32033c8458139205201147be81b90aae082a03bd13d019e01147be8353101e05ac03b80451efa07dc8a041418282434209cc045046e3df2022c0cf2116011482c813903d240a406a819b033e3f6c7558f208273033c845804520b2068458f4045808a04a42144045819e04e426b816f016a07ec02283eb0a4901160b780b5019e135c0fd8523205203ec04781b92116132c40387990f4605ec09c85eb028e519421483531d121e148cb86e1051640a426588070f324c04a2184690c5a1e741e2849f008a0c6c1d387eb103e12e4bab84ec808b446c814814701aa011474484b30a6e050489984bf1cde560c89f478582c60e841af8c6689af04e42148e89098a12c41a441398bd605bc05a80cf225e04e40fc44298bd6023c0dc8fdb01f210a481484d70f161e848a0817b03ea25f2214cfdb019e422c3c284290f311e16067908b0372155a0a0c2b702811bde3c795a289af033c26b908a8bd744a4067908b13521e1498081b50281155e0a3944689af568c7ed4379819e422a1a9c07d010a122c89e423783e64502105d05903da45020a0d55f1e4104e616b90f306d601da067c1ad225101861028061046e0d4c8a0961d227901868a0820d0372033c89f8061099613a489b814120b2082c7ed803509ae110c025815302720de226bc0d901aa3c84aeb8f7c827306e403084e309ae3a2437b911b1d1609bc73791430aae04e42f546f780c2138c0dc8e8902ba1a941b583630d7e43cc13191430dee56b2105c2050332272a0a0c0cf00c213a489b84e309963a240df912f06ce05041058fdb098a0d22105d13f0886012c4f6820b1be927b689f84432b2105061b98e8a80c3135c0dc8141010644f4b0480cf227e44f428281b92c9a135c0a0815d1fb6015c7be80d5038a44bc1b98e8b041a0182282c447088644cc89b840928e1018688d80350372054c957879100c2141226bc10920b206f47be802303720324072913c819f06e48a094f52b2a137482c8023037a3df406788890a59054e744815502a6051c0a6913f223640a47ed964d06da0d8c25f84d70a6d272e8cb8367163d166e14189ec81470a5c1e091cb0306582c29583c12396028c8c1453f82721b8428584f081470a5c1e0960b030e185432687550a7e)) (q (ReplayFast.packedGroup 6 0x13e463c8a08815b0e1c1c696d712c90026044950d0216002452b86a900860e1c1c696d712b5010e314806d1d6e458c2c1866b09564aca004c6290216022402680810d9200247828937017623ec1ee8db3131900261e2920f1166215445a810b011201b40378f050012160c25583a122c6010c1c6890e8087013404080b90176014c02780510b0639cc2ca83c50b2646bc02186e5029246a41c688d3117a07941ee92af217a25c43ce855723a500260448f050b261aa4364853b10be18a43748d891e9234ac1c3933902ae13e405697bb001102b6028804f02b22492004c089009a02040288043009e02ec05c82d3001226f44b390e9015a0ab479c44bf878a2754a0488b10eca27744ea86a9265a2672085c089235e1cbc0854089897e02240858754876b0cb4984410b92621492044c4bf0216022449885268113042c25f80890e821d3c2918dfd0dfe1cec6b3806b009e01c41da89d3138e273c4e1860929ca3bb42e5853b0d9a125c4a48e1912e50ed608584bf01121d043a785231bfa1bfc1c381b90e76359c0358053009e01c41da8a19142a279ca728eed0b9610b44a8897b207a55a460143b59ace013c1da8a5513ea3014a7286b112b50ed61c3806b009a013c0388625046e27f4a728eed0b9625344bc86b12c6e123449282fd129508de216862508d25e74a83883c821712fc39d87410e4237f4036806f074218044024089897e08dc37187551bb2042c51d806d00d61d041da8219120608344818051011242a41e6893c876b359c52d8a3b0dc601b4029806f00e2148c1da8515141227744b283a109f610b41c6915a821728ec26f8d670e82296c510810b0a4628244ee84fb14e9042e036806b009a013c03780710432240c085822089bf1b8c3aa42df863a0b7a26bc8732edd08de26b84bf0eae359c3a08a5b144208dc481852313ba282447f89ba846f01b4035804d009e06e410c823689af014c539874f1a1629ec52d92b9116a207c4988a09137617244ee41599f321b843518158897f135c25f84df121a13944f8897289cb013c02688df0e7a007400d83a30319137e25f89dd09ae493c4e1965f12e6271c272816f28fe210441f92cb1152137c0ca966289bf0f1445144bf89ae12fc26f8a1909de3ebc8bd44ef80a64694027904109de46ac26689e689bf135c25f8a1309be1d3cb9344df91d201b40358219120d12fe26b8505097e46ac00a928300a6013c27989fc897f135c28284f5009a014c027904108d2359c02884f9029613bc50488c113ea14ec2f589fd0e9e280c35484fd0d8a03f40578981108e223c88491a50a6612fc26f80cf0dd117ae029804f09f213bc50484d71ace27d48208653234a00f480081b322f51416029804f2082132c282803f12264692282c4f51ace141452a88ff135d14166b3874f250646ac27d8a5711fe26ca27acd6700a628bc92789eb085a4692279c6d92b3913961f5884289af135c27284f509e63a5c029804f2082125c51e92a9107a20fc40a88a910d626fc30893292bee481440191a489e7139427a84f3147a28343e884f9240a26fa279c4e509ea135c2799281015d13d626b84f509e6282227acd9914f5139627284f392621d52272ca1309ae014c0278a2913ce410491988b7234a1d9c266852e89af272402989dd13c6013c26b89c709ca270c49887d12b3a275427c86c10d5237ca272d5252d1a1abc35889d5139a36d44a444d793ba278c4e98751000224c44a489c30d620f6225fc0510ace442225ec05300a218bca1d41398c7601ac03782c5060604e2259d2fd0e55119623486750d0630321a9c0bb06a5114e5a08b4326522cf2220cc2f189a32042ed8c5a885333446a292f71ad9104e426959a87730e3435486c7129e1fd4447839307f60ff48e297bb2386037422587b087635ba4b724379903e0c8c2e4898486a7315c461834f8c3e3ff21a5c293061e4f64a3092dc862717cc387422f845e52ec38542a19836094e5f98bc904a6176c5f34253979218441298bb905420cdc55342a1854230745eb8bc90c22094c5dc96dd0a1a2ce2150c25300e62ee2129c3c104a657ac59c425384a630741e78c1b17e62d245e4425384a6496c553425386b6094c10683cd08a606e4162825305421d2c18197af00c10a86392825385422ee41e0929317920c4c1298c1a862730741508d751771094e1508bb917e6499412942b78fd622d4a2542a198362fcc1508aa704fb05d4908827c85432f5c1508b390eaa1d643188bf3056e5bcc5f342b788d2125cbce8c0d108219d471a42a18eaa2fccb6e8be70bb62f2212ec46904b909f6905883f27e509760ba80410792227c45197490fda19cc7464253954e4f8495c8b39053a303a11bced11bd21f5a116c20d2dd9082e62d838d176107de858841320c907061e683c9169906be1b184f08283142401f40a381462ad40e08b0d02822a2458581af0ad105060e08b0d02822c2c0518ab5159218440fb8b030d5e3e042fd8727160a22943e6838310aa0d6c2c186c32f7658bc7538aa106360e1c094896c83ef2c2c56486110282070458681f706b6082c3e68b0484171b2429d80a3156a5fa470c94f7154107de564861101462ad435486c32da20c4c58241c1961605040e08b030c1a028c55a8ac903ee2a241e3974f0d5e1c843508ae7264e2bd20fbcb0b0282) (q (ReplayFast.packedGroup 6 0x2d4459f86a91cb2194c7b686ee871f2d1424f8b43071e21ac4548767113e4a744528855114e207c2548b51010e1aa429984df010e24544889351130a2cfc23492a90cf6147437586e9123213f42c1859f2dde109423f89a901aa4eca26fc087071a1624595438f810e2d1c26f88a510aa22a43b38b3d240a13f427f84f90c22227c94e88a7102a1aa448a8911093e2cfcafb92a923f21054299867b0936036479a93bd0836160c5958801071e1ba226fc087238e2cf2254cb430952499459e44a9810e36a459f408796862d345a784a9113e46f494e808716a247bc59f44a989be2d2c5a68b3d09524cb226fcb43169e2d340438b510c1249fc59f44a98d621abc5958db5168d021e0438b3e816312a49ed4087968a2d0c390808705ba580c3a780fd168e2d3c30686af0162148c3368b4081631adc293849f0be63f2a043cb431696021c53f8b4f2202000459540879696187c5a18469010e148c2af8425169e11f472c881b0ce63e9a043cb4b16862d0424b88e5169d009e24b8c068047009c01180b1010d0a361e483fc84d309a46fa4289a53647f49e7410f820a043c0db40f58c165b9443e876710ea49e4181862108ce03d4977851d25360a24146849b093a1e9a25ec60b0c3a42dc25e44bf87061c1476144bd9bb636fca158861107e205c0aa844b0a06084428e96ad023220ba255ca8f154a566c55d42c1a456372c160437b87de0dea253c6e110091246048828b05121e9a23dd1fd2535109e0ad94f0807708941ae803b2c950fe635586c307960c741c68f8f1cfe1924a88836902aa1fcc446822907f65eec06e859d0b310f7609f9692876b08341e483fd129e1fd21c0d79323890da618e83cb196e0fe21a8c6a90f5d0ca6181806086334bdc9a691c4827b0554a034009801204f2188c00913f10bd6004835085df002472842d380121242161c00910e10916004893a843f00242dd41c980120c42049c009012506260048e08830b00242ad4159801223420abc0090309054e004886682930024535413980122992085c0090d2503f60048a58819f002452740b98012260a056c00914a502260048a3e810f0024515408180122892038c009094d01be0048a0a80db00243da406b80122812017c009005d014e0048086809f51fc28e8467015d0136a8d82e8808b18c429e40218e5e312467b401f8c0e5a2200dc6c32c5d0026004806b00e2122a004c0890012011402691af0036013c09c80810a5614940dc84cb0ea63ce40d888812009007612290e88037299c537801d0036007c0108c1514a22862028c183031101160448051008a042c8d7815323210116044800900a2464403691af02a642f402780ad008a04e444488cc808b014c8d3804d010201ac037852307da00fc18c8045261e46b2036c3eb11f101461e2805100da18042c48f8680db0f1436783b480a301441e2806d0172033c1e488cc819f24746b3892f2e02249411b8926817301441e3806d878a359c48b898512e60f3446b970112f608dc4bc4051878a1c842d28c6d0c720a4c29e4043832a0722004c00900a231b42d2868b011201340409191009e07340218903132a5bf41e58a7a80a30224004804d0102464405682d7008624f2027c04f2085010e0048089009a013c0409191008607348214043808602b4026808123220b5c03688cd11120142036d6fd1bdd010e056804d0102464416b960500860146036806b00de01c448588cd0b4a31b434583cb11ad010eb0280ad009a02048c882d71e0a250449380730546245a004c009008629ec04496fd02ae240a021c00901120134040806d00d601bc03880b90086033c4f140438172010c044804d01020f1431886cf1b8203f4056814902ae23cc30686af02b21fdc1c38889078a014402788cd07020c6cba9415980a2013417e82cf05ea23320abc06d00d6086408541499e0a01340408725273d03f604480fd0e4a25ca07ec8df011218c46e089cd10d6227c02089c681730224b7e80430012278c1f38089015a0134029808112820b4c8d380531a16297c312804d0102014423d80b908f224b48d840ad80a24432021c0090086278c044804d010201b4035806f00e202b4067c90b01763c144a040ad8112013402191af009e07940f790bd0c8602b4265904320d6201c3cc930122fe06d416140ad811237ba021c06f011201c46b38fb10e4201b40298051009a013c021887925a602b485e8643021623a447a80a3234e410c8868427041e23ec29d84691176132c35486c501fa033c036806f22c61a841d0410b809a013c10f40ad80da4b4c044804d009e087c46f40438112359c31887210e32006c010846b0086280c4e180af13ea1aa42318611265a229c91782870c2a14f2021cd6700a6010c4ce80ad1355010e00d802108d6359c0298043138e2854056c42d234d010e3188d670e424ca499392f713aa295c33886af107a18944b382ef149100260858089078a01bc03884bf241e22c400480430292293425e85cd015a296a0a4c06f00e205240ab84bd0b99055e3b2805300a215f44358a4082930224029805100de01c42b285cd2362469c05cc567221902b62c391b08087042c00483c5241e22c43b28a7310d62922004c3c5241e22cc42a810b0112002453980ad00861ab44b2916314e6543452d83c506d20ca402782131b12) (ReplayFast.packedGroup 6 0x41ac8ea82ad1352167487487870d1a1edca1744ef83720c3ca00889f240213bc8de97d11a1d13bea0088a7102a184416291f9014e15f4171910d22fe0aac0d681a121d242f483589ad28e6557a19cc62909050ac66668ccf191e30b41e586290e6e22c43b2894f10d62f1c0568cbc803b48fc17e82b1003a229c44f8865237a480419c8c2118621824b38433986721824b3897d119290ce62d28cd507961cda00ec2b1247e06e416282fd067213bc2d28cd50796464439b91af05c20b9c0f288b5221a15f485e8865055a083c108801d0a9913be304949d00022ef45e687272ce20f2c33786752a2221ca19ccc31293a00045d542b1a47e0ce443a88730eca206415885931882527427745939026182c0dc82c50b2639ac7ce42b1867221d43b285bb1dc23b9430582b1232217ac23191c9074a45fc0d0906a8bd7182c1e5872b1a2916ee305872b0b490ce617e976f06725adc0e942b183720b14173857d056245fa2d2c61d0c3e34522cec2c5074a45fc8c882b105ce15f2027c40d061e12240dc829305fa18e4b6e83ed009e16746588ccd1946324c23484970c3e1694b38854d0c0a59e42c192a91cc220f46688a630d9e3a64663958926dd1696666861f196211a4439881908fa10942169089198d167617e859d19c6343467792f7107a2194bb783390c36160c1c18d068b3b18e416282fd08c616746a08d6911fe4bdc24b8e611b3e20f494e874b0dae4b5c40a881f108a14cc2d285d323121d4c23f84252dde160438282e31d8d169623182c51ffa1d4c23a95ef0c1e36522cec60b2ce221d443988131032187c305859988c60b967fe875308e9013eb6e81b9009e0b942ce85990bb6304c4ec88a70c3621942028ce88b33304c4ec88a70c36219466e8405ad6e0ce2172c6092dba02bc1728c87092e304c453889f10ca4a7428c85dd0c810b96304967110ea1d9400097b7293a2f02027c04f193e323c656849708d23034a8286b1170202b45e3404f809e33ac2ed8cde809f1844027932d29361662027c4630c220b14453889f1152205440f929d0ece47e43a9804f1a3a172423f97131abd013e30895f723f2118c9028859009e5e64241853308fe557c31282e5080916663398599015a54145f845998d5e19cca828d56881b0c3c2cc840d196a16ec5fd85eb0b4a02b43578d728bd7103418785bb17f60f0c244875722fd16ee187840d196a48fc67a85990e021ac4a4d889f237a16946c28e7b241d1696b6e8d29264e353a206c2fd061e166438085a5081a229c432854d0c82160c30d838319e51036a4e840c8b4b0bf42cec61f13b11666187848905fa32e46c18cf92efa21cc40c85991b0632e43ab96dd1a5a0b24212842d211235f22ccc2fd061e360cbbe8873103206e4162917f056215f42c9c0b5069d15f679c87531f3902061ef808123b51576231861f0c16205440f886510de11d47fe8c772ce1156e1c5820f07f90bee31b825721120f7417d8433018a033a29ac6d32fe9145672a838321120f74207963a8a0b1ab41e5838d112d13d61e9846902ea224c33f86710cf21a04b3f44bd81760c0c30f967110e61f1c40c92452d5112a6303899089035eec9aa91c686f30c3c149972c86ef0c3c14983e72e5a0d74bae4341878e5d4a008c0112ac1046608c876c83ff119c25e417b8b72120208fd67b1112047c0bd83410e9e31f20bdc17b0c1622243a0811f0c7231741bc8c4f2dba2afc620820d2536187c42581ff103e0bf41bb8ffc86f3047c30588890e821cec31c92f7107a31041918f47130905ee634811facf605ec1bc8c472dba028c4448721058a1d0461c8c53093e12a41ad80070e9e3194244811f0d62139208fd32d023e229c40a881f12aa28cc1a78415037a378c76f90a88953311c30886a9265a48f4452867b10aa12a48e186a1176512a6354932d114e2054308923d093a1a0c6239799261a1a845d9838d0db905ee254817a88371d9c94d417b88365b7444484f50e9e184455e86a9238e229c44f8815253a2abc559849f08c648148fc95f7247a147427c84ff011a1054341849d02f64ef43d28a970f1e0e34a3a86dc883759ec1bc8c4508ce222427a874f189a471c4548767113e4a744528855114e20544bb89750c222ae4977851d092a126c24e8527186a06e490291f92bee14cc27c84fd09fe023420a821102f64ef43d28baf0ffa1dc4bdd859f083513d644487590d9e0de427a96df1b1e08345588abb155e2acc2af8981084a206c16444f586f213d462596dd09522aea27ac8890e821414b6e84a90c722abc559861f09e914161bc8639186a187c62284f59302206c43a8ffd2ede02d47874441a53626044234379911218e422086cf0e9e0de42ed8c3689df00045d643798bb6500462c8379114d1106277842309961102279d32918a513be2ed8c5289cb00045d944a9841a363a211c6a909f64da2129c6b10d52268c129434198ba320463484df189e5b7455f8c4108ce264c390929b10962124423881f0fba215493c85190ce619ec341849d11121a843ac8bbb09520e34bdd84ff09fa160c1c189850c4a108c9a880b718de1dcc35d86130682157226fce61188112a610691c3274a14d2229c625245e0a1c531438f87d20b72043c38f010e114c5a7438f969e0e3c5a58609010e1aa45a18727114e227c43291bd24de)))) (q (q (ReplayFast.packedGroup 6 0x1b5418943d7964a18ec12983d7164e2c943048727113e46f4453886507b22bbc30e92b92f9e5f1458c8a91078a00221ebc001164a0a84a4e88a710ca18ec3ac86092dca0f5a26ec3c3007913161e0803c87af222454843af87ae05d41d744b98d8e125cb4297e083f707ec8fa809c88b718a47a64445863a1ab49824443823e021a213c7210d4110867b9850e88132fd45c48d6d2dce31721eecbd91a222dacb738c40809b182402643978bf20874ac282bc872b11448a283f522250e4638295ac86bf59c44b4968a868f20dc97b433b9f0a3d0c19d8f6e864f0f44be2430d8eb24b5a17dc6b70f721b54419871085eb020401e429f8d3e0802040c081053e1d52040c6db064e1afc39180810a6d0bb63aa841c85831afc9ed865b130d0a7e1cd93a083ef0e5c1cc80528397072c0fb41d98c2236f209ec1d907ba422414d829f0662292a06bc60908d2187c37796712f3a120c23e852f0a6609b406b844502790ac624f8698855b0a7c3a282ed05ed07560ea96d9158106be35181ae854b0ecc74940458e42011213fc6cb092e4df444f872b0ba6175c85b426f8c1213d2135c8212fe5099eb2693ff036d03de31680f6848f1604b1d857a8487372c16080e9057507be3088467115d054e07581528077151401d405f8d76017a0ecc3e705f5071e192851483771aac6d540238786008a0b4c3d11b1905860dd855682bf127c29f415b8d9a3cf20a2c3db1e49050e38f81428263188c7b541198d2a3cc207bc71d1e5103be0b185bc81bf056c2e840d38a22144c0294077979630c43248b5a80db35a463e89c11a19017e210821f2e5d0176284872118ce1d3c16e835f0619012e3698fba807b00f403b918300963e340f180f6809705a48c0804b206e034c2669179099600f402f805d01be3fcc0a280d722fe44a42278fb92b9601b42ba863b0aca522c8c2971f0b4d034e01e804b206e03bc0988f8d01a6071c08c8f2e826303bc0dc80f7a8c200f47578f2f01b645fc0f7912881df012c0af9036807b45fc01e804b206e037c7f9816101de45e422795a881df00f40b49181009640dc06f8ff301ee05140238443099a1dcc0ec80ef048645dc0b49181009640dc266844301be3fcc07b814528da04c42cf97432309076606f8ff3009640dc0ec8880807b00f48c1424388aa091a01ec24322f200f48bf424784b6099c0b38052807b05a48c0804b206e1334b0e9061048e078ca3096091e5e115422e803c848f037c7f9804b206e42940dd8880848737748bf4191868e568a0b4d17f01be116c0b48191040a52440db4191ab5642920b4d183032203bc0b44191ac3a012c81b80df1fe605860ec956882bf037c4408ff281bf069c06f41198322418206fc1b101ab429425884c501aa01841fb914b1d5e17cc58f40d5897245fc8c0804b206e03c406a84cd22f2113c24540d59e5e066c83090a5009640dc25c9181098645dc22380d9028e011c403879d0f3e560c41a85030dc60e448a58129024e4aca044c1b70b8257ac1214077a14a45fc06c80d51e5e037c7c64067860a0462025d1830096077c213917e80974294152804b02be46048bf806702c229841b3906122e609ac0ae81551f1a0fd489482b1011245dc8c2803904fe091c3c3807709dd05860b082ad20c2452c852815f22fe4604033804b054a59347f981b72bae015c1fb91290aea46141378df4855b012c733415fa14a057c1b3917307ea44a417a917e82bf057c757895322e607d4ac784b7069109fe16b84ee84d707cca308b9e84d30fdc0304267a296099c135404ba14a0a9426584dd09d245e413f8269009509ae13590dc80974604221804b214a05548bf919722963fcc01a91810aea4614b8f826f280d09a61ca815d04fe3fcc26e918109d245e4221804b214a0a948bf80eb02a6067c8c2906101f209a4030826d2f1909a60ae80eb02a646147f982ad04d243721cac15d04fe3fcc26e918109d245e4221804b214a055426582a5072a07ac0fa906122e603e41fa917f22520ac40449177230a04c46fa859f28d90e567978eaf0d4a45fc03a815d04fe3fcc01a84dd230213a48bc8443214a055415283672c3a45cc1b58f8d21fe071404595a107ea1e1c89480770112461213fceaf04fe04fc26286a4854b036406a8f2f2bae3e3213fc4e31d5e254c262834922e505860fa8f0280cf111c2258443081245dc8c291790a9619dc2ba9737091100f60a584cd22ee46142228033008e0584894803d0df2200c3ff87f110161e4c2b285670b2a43fc13f8066807b011c8c29177099a052c0b09129088a00cc152880b105a140c2cf876101b242940d3803c854b0584894844500661e4c2b285670b0e162c87f940704ff56140698f8c82c3111401980db04da1db43b094071002202c37c85870f2500f60b084cd230a11147f980f7007a514413f839503721f9a01ec4f92e3e00f20b0c4f902ce0584b8f803d1fe509ae8a58eaf04c209ac13790ff22520a948c244ef86d643fa204c443088e45e42049176881b12b434f42e78c7652aa170c26d01ba1f12158c27f08aa03c400c41ef8c9e1222027c6b70d4a3f2a006c39b001900761878489247e10340278757003a0ac40f78c7f187a31f49408c5883df06e418782c509de36b46868629079646bc8c8873705c20b9c0f281ef116244347ce857d217a) (ReplayFast.packedGroup 6 0x309415d8c2f025a017461642bb984e06a4556820d18621aa4b3b87288353309461881a9015e125c6108c27255220fc45482ab185e04b461680fd10d630a2155c497255220ec4138351289e153c7b641a98a4606a415586312ded0aae6188c2f0d5230b43048c21055619b405742ab98621aa4b6e8595010d06a60969603185904b60008c31184e1b8c4b5896f17565274453889f1152207c432929d0ece035c61040ed81da52fa00fc01f17ee0a6400f84dd17ed007e096801f02fb1adc00b8560825b007c018c3c104cd007e6b886b118be00c414385d90bbe0a2c5c5817d1ad6527445388a510ca215400f8d6f071a5a646b296c916020ed46aa401f9ae205f46b5949d114a1f7445388652622317c018828b17160a3c14885df0bb20a1c18e86b11446289c855801f05ea0d0c2bb8387071604b43ab803d0a120aac691806107e24d9c07c81a90b06592c6ae95ef1aca5a0c24c801083531b54396412d86ea35c431f964b05fa0fdc6ae8617025a0af415d8703035241d21a1cd7102fa35ac01885df097608940be8d6b18be00c4145837517150bd66b8817d1ad6527445287dd18be00c41458b8b0bbe0c743588343044a0bd41bac583070604b47b28d6485eb12ec6b8401f9ae205f46b58c5f00620a2c5c585df003e35942528382803f35c462f831d00621ac40be801f1ad6527445591eb114a1f7414785df144e0bd41c383fb07fa15dc19f8307029a4bc425d42f58daa05f43ab8c74803f317c018828b1716177c6b8817d1ad652744538865050e17641e292c51aca22943ee8cf12ce25a2c1f8801f0b0615dc79b8d5c82fb317c018828b171617641438d710d62185418783750e4e05f445287dd05ea103a0bec37518be00c41458b8b0bb20a1c18e8d710d621c9c4a79367114e211c988837b070e1f346b2817d06fe10746ae417d9ae21ac401885d90e4e22941ba8c5f051e0a4418e8a23144e42ac27c85091aaa348cb4180ff09321d7c3d292c302f9107635b830f0c2a261c2c1964b044a103e13b837886ff1ad42dc898686f735c435880310bb21c9c45287dd18be253c3fa831d26ce18ec14583fb07fa15dc313833e86eb317c018828b171635bc6b885d905d222943ee950f044a0de418782870c2a09de0da82ba8063317c6b882770fbe1fac453959b0d1a2e2c0188d6f238e32ca018cd71293a35ac17a803110d6357217ac3c5257a5d741878633066a35c4112835d0aee1ad42dc817b070e38cc4c342ef8d6258ca13bcc5f1ae21ac413b96330d1909de4328c5f078a0f1c5c5829305de35ac13b8d650a760bd213bcd710c1209dc96242f59ae2186c678896719650bbe5c58d712eba5b1c6788cb30a7618944b34187830e0b0a176c6d3027e1ae4192839b24d23e642e192570ae50a660d1875484ef187c67842678eaa00f211ec6b12a4908e636a84ac84671054bba416b88be05ac02942238e1e0bbc385421997422e14357860d0cd906966b48ccd1a82343447f8d9e805300940148222833b08840ce97ec82a759e4320412196c630e467c888519e9043606d92f480eb01d42a2826681d72fe482240a5834604841e180a50a5a1d5431982f507de05a48ca40a587860bd41e18121046608f40d18615064a1d5407580a51da659341bd86ed061e1f8c782810d08ba09da086c69105d60dd2052c0eb0242068c3aa83c30466185419a8399069a054c1f78169021a3fe475c836d20760294b2994510c060bb4b4e40a5a0763fe477390b12d3a1074052961d2329054e9ec87e302a63c12086c3250d7e0fbc0b4966706fe3ae4086869e81d704840d187550786185436f81a507320d3407581890b6215e433140eb834a0e6436f81a30eaa185435f83350cd23c5477381f701d6039429693d91dea0fbc0b4874d20761074b4e8ff8834b1b7c1928ed32c9a5f7c8dc41218786162409086db2d4218c439082330d7e04943a691b9069a069430a86bf053208cc30a92d3004601aa090c6310b121b6c119823d0472068c1e18125034a16eca7892d304323b3c090807f1da6103c2e645bb84661b6c2c496a10e4218c41e181a50c2a1afc0948299814206da0d2c6310e42185404b806a83470e6c74f412182421b6c1f5964d0346069415c80ef0b76093c39082992bbe386a2ddc32f2d4d0a6611a8e4305320c4435d806b083e4ea461545a792c600f41e18aa48b3f50947bf459daeae49a22cad749114e219440f8609247a473c33f895e84a3094475e4593830e477a2c5c6e106e613c2058c6d5016220122c0c4691c1515f624d80130aa115ee18381108acb04f4281435f93622e0a190c4fb0d8e20a444a8f7b099d0446241847d06be044218fc321063d155e07c8851022d153631c82ac8a7b448c1fa909e863f0c7c3d344518a5243121f9d49f1c090e56228839507e60fdc88e44e38886309a256c72d1bbe01ba0eacc2f134a334a067c0cf086642220b4c16903a911b63aa86d92e2d0d6636d92c92dfa1c8435f8589064a0e6c9ed846d09c612b4536835881cf107499f80e68a2b083428a44d78c3657cc26b429b853614f22a2c6e118c514fe3be81772b75145696a92ee8a1f05d4282c3c90e610fe61fc85970a0909dead282770b99103e1b28247081e1602281c3cb079e021a277c325038e39548448257025e0432271c6d506ce267c44583488627)) (q (ReplayFast.packedGroup 6 0x33e39080cf0d5a05463508aa8819f0cec17f80a31aea2afc57f87210d422aa418e838d0856543c19f8301019e2c6c0a886c51cd22b3a215c7210d422aa416280fd08560c0458d442b8fc222643ef881f102a0e3436293510c4a5eec58985831e6a2b3c20a8ffd0ea611c2067c7210d422aa41c68d75157e0c7417f82c501fa2bfc38e8225019e2254447888d10be1f6c19f8301163614ec36286250eee127408b878b0f7a26b42b685830b0e10aa067c7210d422aa41c686d925920bac29685830cba1944bdd854d0d8a2c6c067895c8a5b0e0cb068b1b26a22c4a247c3fb07fa0994108852c85ff028c57f80fd08d235d455f872112022a4c9ea828b0c5a1a84554838d0fb21a34b7695010cbe1fa43f692cb04220bfc42a883f091e13f4296cdf50a39123e112838d2386084c2f385830a8e10aeb068b1286770bac57f80fd1aea18c439083c50e820fa454986a1157e0a2c554838d0d1a54043f682fd107e5d442c184130cf64aa2175cd75157e028c31887212c062c9421584f909f62bc436c92a5093e13c4b8b967b0d42162c1a4836715262aa4353838d0fb243dca80865f022a457c16782250caa0bac19d442b8856580c592848f0d5602b4589448fac062c9421587210d422bc457f848f111e49e497b8ace891f1a8457886c7064a2314375442b891e580c5928d75157e2aa4356842b162659ec1c68a932b36197c3f4822510aa3c2caf0442bac062c9455486ad1aea2afc57f967b08562a4a247d603164a35d455f8aff0d0e1a9c35f86bb2e2e2aa4589842b07d22a4a215c539071a0a2cacd865f0fd61fa442a82130a8e257c07e43d98c12366c4aa431f81fa14b418f8af115e6182493f8ae4863f03f418f8b291b322bfa18fc31f0cde1ac40008a9f1556226c54c431f81fa0c7c60283d916010c7e855861f0c76240447e8b2915fe3124365849708d222d4458848f103e120c23e8001011e10ac55487571de21dec18e831e86b318ec3ab91ae81fb0d6407e8ae10e52227c19685f12d3e2b8a1acc0fd15c21abc3588ad9032e2a6a07ec56b01fa2b7c5698ae115aa4ca456140fd8c022b8c5578ae10bee2a0c6e383c715ba03f43a78ad906b21834b1c8a9a8bef180457188310ad71804571872115c22abc2fb83c5078e2a0c3508a9b15aa1ac418e85bd0e524b2c453889f253a4efc1d2856b00ba2b74304860515b614ec30d8dc31585181644482572c5212fa2b5cae1155e17dc3008ae3078e2a0c56a85bd0fc20aac44787210d422a6c358888915be1d64a8782250c0a303433d97bb0b060e0cb06856a8c0b2abc3008ae30e4217dc1e38a8311121d6423085fc8bef18045718aaf0e4217dc570894f108e0c7435880a311ba236c56a85bd27564ee4965817702f2229c1d388150bb217941478dbb181a126c3af877d01525ab45614603863a0e349a083fd2b460cfa300cae1155e01cc56a45f78d422a6a2f8d1bd24024ae4be797d115b62a0c14e8aae88074ae4be784028bdf0aac03988b11b2517b62f687cd15f6294456e45ed8e5e05a42f58ab30aee2a1a2f5c2ab142d1746542829d15d50d16bdd91c3071a160c22583fd07f65834104826d044a1dcc1a245cd915622e48ec45bd908222ac4c542c38c52545a11dc31725f108d6af5832d0476164c11a82c289e713cc62345bb903611f421288f08b4349e43b297ab2551166e221812c895f1aec99884af0a6d165637b877c89d313a4a4695e280f71c1c03d82850ea915e61b087b88aef18ac1ea8db3113e19bc39445738e72471a2a7d78b08f912b64a788b128964b1c8ec423b852e185c11d924d2c8912963ac84c48133351425682a10a9e1d2ca4e889f237a480404c8d47094a5f44626454f894a313404c8d471a8a3d5c2a78d3310d6168444f454f894a313404c8d471a8a02bc308856916f25b447318d38895b02646a384a5189a35141e1803d0eb212b45bc85730ad112b62528c4d0132351c1e583c31a8a53dc9ec8d33016617ec69c8325024a0e0c844859b27a5026668f854f06b61d642528c4d1a8a1c8450089ff19c2119425688470aee2de405786111b1e4814a009505041e084427c88a7114a1254339849d093620543ee8b932bee5e640bc8415280e4ef41508389013115de2528c4d1a8a14342b9c611015d153e26e8d1f1a8a3d5c1508a0113fe153c5778ce106b612b440d884710ea1ca444f929d01ae5bf43a5454f894a313418e93f11a8912961e0934506b61294577820d0eaa472c0ca8450894b347c6a2818324b6591c25243d585160f5431587328a8b1d2c298c6090cf912b63b292791a8a262c68f44a59eae129444f932d015d12966a3929d237a47bc6704099940227fc19e833f0132004410781510a61026611282271a6618542fe83790d7602642b144998d1a0ff4147820f0021117e33f855c881f0f5c3a543d387a605d47c8933f20c90fde37f86a487e300045ec437b8be217bc2f683830c96535a1bac6b10d5e2ed21a8c5850f8649ac587412d825a30921a1c6c3114a22cc9bf82e885eb0f0c13342aba4f20aaa15dc8b105571d944c5412d825a30cc6188a51184104b6610812d185e0aec0578c2718620aac61242bdac6a06a64448086825b309c61281a9155a0834618812d185a1d3c16e80fd0d6e0f14614886b115222ac3b391eb258613e4a0b8db68577) (q (ReplayFast.packedGroup 6 0x41488741098d6e17a43678721043a0d842a18562820b1334821836b2219009606d86cf0d6e1c2c63a804f03164f0c96b8721020a02f416682d1004a0422082c6a506d607cc4274025820a13347a890230b52410c012960e820b3e8408283f50b7d0426367818b0e8e4b5c034410583c6509206dc04f00861b3c0c582dd25ae52dc21e843b297600b43899667293e3ea2034c5e9059a0b448838f971d0a0e5a027c043009e00fc36787470c32062c96b806909ba036c7ba807a81b72e7459b8f75097501ee4648e57113901a6367818b00d2021c021804f007e4b5c5b2807b27b62cba05ed193231501ee3668b6b063a52743588f6316c101a602186cf24b61d22027c6cf03160b7496b8b9b16ce2e1410c8b9514ea131c35a93e880871b3c0c58d7500d2021c02793c30a460b74397804300b2310407380bb284a3e7403d810480870b74367818b0e8e4f0c2918d75009e01a402186190c1202f407e8ab308d2168440d81410b39010e0218aba80d34f0c29186cf03160b743978069017a01645478e030b4d01a603480bd809e4f0c29186cf0316010e0739425008501a603493c30a461b3c0c5872f00b2371c54340698dc61b3c0c593c30a4635d403480db017904161118fb9124102f60778175017a4f541069065032642c2077c72f00b203f401b860905561cac286881b108e21d444f88cb01bb4a7406b40db809e539205ec609066d01a600093c30a46028c367818b00d22ffc59a8bd304de2faa034d3c30a46028c367818b01b6028c0348cf9017a354a06dcb8f16fe05d47938b5881a301645d08c7d1a1a35a405ec0bb07a5013e9e185230e42013a038c071281a31f2050cc690796362a04dc24110b502565e08ca9195e0e04653408daf8a50243a540898daa0e0c76193211eb60b4a040cdb7132e1c4a03dd605092501d60d6826680e336b41e78ba0809310d4bde40338eb20182002c049006601d40028003072a3c4484190171f6a036c01e87050e0e428c29e826d1d6100ce03a80050092000c1ca86d51c7a3c4484190170066036c01e87050e0e1bfc851853d020a09b47e2807b0efa42840388a471ebe3b04824407b8766061c1224075a3ba000c1ca807b02c6001402490171f6a00f43ac80752ad101ee8ee80030092420c01e87590c763c4406d839500f6551caa483a113e6096c13d907720e20b343e587c1061101ee0018049007a1d6403a8005202e0cd4b4e81291f6901d61e683c927b2021a038c1cd1d7501660678b28800b01c40db80030092420c01e80590eb20e540028f1102123aec7af824f0462079c04d8a5d031901c619d8059872a000c0249083000a00f47888e3d0dfe016475d8f5f03ce06dc258869e80b301240019083007a0e5438290a31c7a1bfc37a800502ba21b41b5836320ee04bc0388075059a42742bf85c10ace0bc45464005807a38f40dc800507ee4282002c1b9214238f40ae86a50d7e00141d0404980060e541fa803d009201640dc81bf038a01ec82a8f790dfe026caa480c880b3000c1fa803d072a016473c836301021ee489283f703d612c40db4081872a01641b6836300060fd4024803d02ba0e44893836b21de098c78e80d9006639e4aa383a104f6433410d80810112025429e81552b26449488f81f309d1022600183f51e3a01241ca805906d600f40ae8391224e43bc13183a104f6433410d80812a920222040c3f521de03647bc8421011653743c480bc80b3000c1fa902500060fd478e8049028e0364019803d07ea0e5402c91230e0e09c4068924108da449c13d827509b2433487797a3223d016601e83f5072a4494890808120aa0234893844b00b10236382865b0eb102061fa961d03363de46d28fd280b3051c02380d9006602043bf8059255d02063ce816080930e541cd804880f70fd473c81b90386449435290248093000c01e87590eaa18c41fa91250e76448432a80810252000c1fa91210d7e39e40db8fd32c3a02847bc81eb1b4a4092001d09b072a000c88e8ea11e5600f40198049000a0a947cd916d02aa01ec37a87050dfe45c4087826d08960434046808b20ba3e2c760916e80f700147cd916d0eb2551caa480ef00323fa4819807b029a45c203dc44b05c10126024804721fa0dac819400b850601ec0b54003a23a426c1ca803d000640cc0fb8147008e00f406e800b045609b48b887050eb2053632d916a80173cac86b82650015000e84d803d1e563a8406e8335072a097c0a790d703ee000c7f4814d22da05544de8388829b1afc206400381ba0cd40a68003001507de21f916b08e207da0a7c395213600f412f827b069a10ac115843f00324e3c238814f0b8206da12fc25f071111c627387590e0a1c1c23844e78cb601ec238d171089645b2215c04907130dac87e422b81ba0cd41a68fe9029a1642005c033066a04343b7878300161eec7f4822b069a435a19dc0ef0729064e0c9803c85ff18445d397e6819f0cec43280cf05fe59cc5908a930c425dbc567433b8fd60bfc54980cf164235d455f80012b362aa217fcd75157e1c7c0678b21159e2224051967b07d21c8447e89010eb21b8c41884cb001a181457f80fd15522c6c233831d0a7615743ef883d10964bbc2998dbb0a5e19cc33d849d041e0bac2c784e685d7501ca368389067d033e067852705d5033e067805d1649) (ReplayFast.packedGroup 6 0x4ef45f240d18042043401580210bb62edc01586b103462f1a034c06909f6008401584970d5230342eb84b280d31b8c3ac86db07d601a2038c021005601c46a180730bd6312c1e781831eb901c6010802b0bb60084015827f199d01b60108cb51a52125c977883f115200ac036872a8043008437080d118b2036c0388d6b07d624fc291971681bb566c1e4838d2a1e180c14683fb04ca1e4410487d50611034621784a480e301c444f91bd07aa2e1409e92b91abd008668e8d4f00e2229444f882710aa46f406f8bf1238a1d2c35b80d118b2158424a8d751ad61b2c0109715028a2e12068c0d102de01c444f92012d2203745c280db2d7a18e41f681ed003a4f5a06fc0d102de01c444f92011a3a037c3a5875901c63164b4880dd11122e12071c02b1a9e01c445288550d525e7c4d340df8736037c1df8c5881bf03440b78071113e4804b488b8501ba036cb5e81eb1bf5037601591d31ad5034603880d101b7353c57d820d0056363c65640d1913e480445280d1005634741f58ceb1aea316406d84a10232357cb1e8b85170619d417f8cac81b7316467583eb113e48044528855114e207c40a802b1a9e16245f886b12b3647145c2874b11121adc65684890c22363c23185c926d211bc6af84f9082a0e0c26487050366046a068c02b1a3a35ac038889f237a480495197d115f6036c62c407180565004656406d8e0200aa031c757005600f40398ba32b360f0c60c402b80da0f140388b211ad2018c63e8ccd279e119c7058c17005620fc6ed84271b5901c603683eb00da018c63e8dad0eae00f41f38ba105be0f0c60b406d81a206e4036874b00c631f46b4802b09961d6403897011d7236b4a04813f1a1a22cc45888b92076116c3ee91d523d603ec09a86a10f32305c3c686ad0c050346036875900c600ac06e8dad0db2062c06840dd9ad2018c63e9791164101b60318c7d1b0635a403680dd16420f240ba820d209606b482e40dd81ba00ac284849f0056148c09f966c81bb018c63e8dad0eae0f2c244919080db01b4590807102de018c63e8d69005603742918dad08b6343206ec1a122dd01c60318c7d00560f2c1e38dad2dba2e82036c02b093e018c63e83c91ad201b496f8dac80db018c63e8d690b1234342c08c1680c735d48e5816f00c62c846b48dad07a2376c41f92891999018e151802b80c605bc6a08d0d005636b47648d68805735d4686806302de350463e802b1ad211a4a95883d1076210441f8855259622dc0368dad0db60fac6c18071182e0c74acd91c5075a2e843a582872c0218e4b3d8b0903d612fc6cf407187d6018c6a085890232367c3d98333061901b6365862907964982015cc7d16420f246868d4100c605bc0368ba11ad200ac24b84692c7a5f846cf883d0d9a20e46d6863907d20a4c584406d98fa2c846868d410a4235a2031cd831ad201c46d6806d07d6018c96b81a480c701b4031875900e236b41f581a5017f0e0c25f85b503ae04dc153805280c701b405f8c7d0eb234346a084971742018c60b959b0fda20fc954406380e236b46868ba10c5a02fc63e828b078e0fac6a084970db61c8435f832507365394a4c8541025609040318d9f0f66037c06e82d91f4e1f2206ec2fd07860e5205fc0711aea36b2036c0711b5a2c8403681751aea31f2036cb211a8201c46d68d7500da31f460b83c926821fb441f97e108d23432036c11d164208340388dad11124fbc0368ba080e301c405f8d0c81b70a5c93a40718e5e0f2c03840bf9a821b2c45f8d68817b1ab424b871d0d8e1dec0a188250b064dd4a274085892e1b1c1c2837d02560e1c268882b134d020641d851880c710b43128062809f125c9a4404388ce11a464a4025804a010c36787470c32062c16e804f00c2503ca508081297e03b405e80e900d202140dc91911e723e7401e89d90ea60f041e38c4e810b021407393ff039502164ec8af081031b3c16e802500860202027c02500861b3c0c582dd009e39b2040c03f00d1013e01282dd00861b3c02780699a8200f40c58b771a3a16f496583c307822f94acd8c4a809f009402186cf03161b8c1818b7b16e2247c491860916de1684609881b108e21d406e889e804b010c367818b05ba013c0128069010a020421691a729420ca2040c06901b6013c367818b05ba02041818061017b038ca5f408185ba1b3c0c587470086013c04280db00d24b5c0848081017a0dac63a408181023e841688061297e528407680e91e7243040e280be810308742fc85e9010203b4a584081865209042fc85e9297e52841398243010206cc1b581051ffe2744ab4903e8213013c367818b05ba3ea4a508f9d23220b5c886406985ba1b3c0c587470086013c04280db27b6009430c80690212462c086888305ae3602086cd0d0bb6323a084c42d1a1a2f546ba85bd187a4b2cacd4069804a0b74034842d19d501a616e86cf0316010c02780852316013c02186cf0e8e062c16e92d7010a01a403094a1234d021696b94b7087a10ec0168085293e0cac7d440db8d9e1d1c2fc80db252a010c01f8025009e0b7427c848902120f1c8c8410998b229d461e40db80861b3c3a44025a5ae0b740218025007e357c6cf85db1989009602786cf0e8e062c16e92d701b61adc63a870b05060e7c01280610aea527c1f99191256a3e7408482d7220e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c472681971ba9012e01e81ad036606d40d080a3009614a4228906d1e7640240cbc20f01f251e4aaf404b80b200f426e81b500d22aac568804b2772184463388a511b21f740cb8a9480d301641e58073095a2a7a025c68f00b200f426e81b515562b449dc8611114a23643ee8a95032e012c284852b00d1065e5558b272a1e089417680fd00b2527445388650d621bbc0a8858315a20e0c1ec8b1d06ae10541a88e9d1629019e304976f2caa11bc23a830700cd006e18e86b10796006a0a8c3cb0959019e22480668217095c19590890706257421981610d1e1d14085412f8d52269a067c3330d760894158831b0679016602c81ff164a1b0c13880cf06ee4982067c363019e2afc391815103fe2c94459885500b20e344508583019e2afc0cb832d116621541b186e103fe2c942c9942716264d4458d812f05065bd416e4197819e2afc13c829d032d09e654980cf157e0d8c02c81ff164a53a4a138b12819f033c02c83cb00b207fc59286c306962b3a067c0fd00b21c6c0ff8b250d8622cc1858279019e111457f8517063a07fc59286ad117247ac458927911661f7445a881f04e20d8c265890100b20f2c73f838d1f1e543c19f844b091e0f8428040cf86c6127c0ff80cf06990c2e02c85d50bc209e42c1853b16360e0c1858a9284f30d8c24f81ff019e09e41a6caa9094e1d5419bc52b1de909e602c88b310aa07fc4508b2484e3016431480fc843f016c08d821f00a65ec413c80e6832f0cb4459885500b207fc59286c304e25eec5548197077a0d320ffc36306e2068c02c83cb06c607fc0678aa905be0adc549885f03ce2c6c35b849f0a120de4115833706ce14ac6e6433780b20d8c0ff83cb056e217c55482df1526079c58d86c915fe0c74a2d86b7093e14241bc822b06f6188c774817702f258ac9888337130e2c4c2c18e1106fb1acc2be437b86c61b5402c88910ade160c1b3868906910de636a8241112215bc2c1836b0d120d520ffc36306e201641e58acf15fe1b8c0ff80a286ef01641e283cb27f62afa1b8c42f157d0d8e57f805915e2366407e434d89522c4a1a5c0591dfa2bfa1a2c63b1b710cee31d97ae81b718ec06d40338c7600ca010c34500410cde1bf802086675834010432b86f60082194c34b00410c5e20e8020862b18ec2a2423b8476008206ac0d5004102960528020824318ec090430f89ee0082022c04500410c3631d830c80cb0194010405d80ba0082184c38f00410c0631d853480b7016c01042f1ae5a0082129c63b04a505ee0bd802085db0de401042e186ee008216eca5d00410b5e332802085a7287401042d18c762562166cf3500410b0678280208577221c01042a59f5a008214dd72b00410a0eaf3802085033c540104275886e008210fc21f004109ce7678020818f031c01041c983920082126c24d004106260c4802084e318ec4064185830a0082137cdc9004109b66fb802084c70a04010425f8602008212dd5e1004105260a48020849f342c010424599960082121c63b2fc508d63f1802084634f64010422baeba0082111d643004102e605c8020843b5b44010421badfa008210cc5fd004107deb01802083e7581401041ef8c7652820f3c7cd0041075e9428020839b4b2401041cb8ff600820e2c8630041070e38b8020837f4af401041afa54e00820d2c63b0b9d064e2d58020831b16e4010418b8c761d5a0c3c5b30041060e2d8802082d716bc01041638e9e00820b0c65d0041057632d802082ab195c010414f8caa00820a6c6510041051632680208287191c01041378c66008209ac631004104be3178020823b1854010411b8c260082087c5c5004104362e1802082130c5c0104105861e008207dc661004103b631d85c681d30c5401040e78cce0082071c6a90d620a8206fc06b08d60a6a03ccba517122dec03c8b5a81b700843108059081e1aa4181848c81ab142417640d1879207ba046c3e90c09020e390854c80e31afc27740698d2e06ba032c39b0581017e0dc888080b7020c02f4035a4220eac2ec91c0802300d4008402b8d1e0dc2010c06900ca008463f8757098900860348d750056016c0108c6500db0aac3bc406980b6008413e802a80cb016c010802b07a22d2402d806500425e44096406580ca22c43b2802b0042499443583c1007a32f411a875880cb016c39783d102fa023202dc06900da016c031c523127e5c9a02dc07100d201b4010802b00b630640689265178d016e015802100d201b4032874b00e204fc15186a90ea2132c06a8c7f063a4ee4452889f0fba4804a878063071a089409e833f1a06220453490311b2e551c9a7805a81ab00ac010874b0d521b0c8e682bb01a300841518de125721594681407180d2127c19a80650ea201b4265813f08b2129a032c06900ca142435b8715093e30ac0d881b30eae0352032c06900da14243698757058e04fc032926880db00ac0108069093e16f4965806d078a17ac59183df0b120fa4255406d8056008415580fd14a22c8c36c881b0b7a4b2c24f8589154a4ee445388151aea2aecacd8a8f03161d643028b170c4a2b2c7fe86111cd501a60348aed005600842ed8aca80d301c403680690e960084015806d01a227ec4fb8cdf08ca16f43f080af0c2250049028d8f2a0a229c27c820f04221254339849d102a57dcbcc841505d6) (ReplayFast.packedGroup 6 0x5d4a56818f0526012417e815310fe47ac1e4840080931adc36781410e221c2c39081b900920d846338830809318e46ba8721037250fc179804901c20f141b387411256266207ec8652d1503b607e80ed02f605d400081b901d211340cf8f59263641aa076c1b901fa4cfc0c286d902f600040748d750e4211340cf8fa3030e1d0c159836f01da3e920cfc17501762e7449c87631675065e5c7818f85122d6a0c3c1b907a62e742c68f9d1f4a0b9c22e81a4830b06e4293844d294d05ee2268d75111200041ee411f8c3e207c432937681d30d6c003802301d2083418a400781d2047c0038d6119da05ec04c807b0b0616146ac8caf046607620bdc5232e4d001e08f80e902f65b740c2818709f2001c30485a12f09061e23496dd1b3a148c30485a10b7505ee074844d02f622240c2417b8c1205ea0c2cdc716d105eebdb8098823f0fac186411180d6162207ec44d111103a66b68cd101d2008c68880fd1b4652b447f80990a4611348d740fd81d2008c6888cd11ada1b5c31a82430132125c191883d25dd03a66ba8c811ada3344144835a81b7038c39440d7830e060c02940d3820a50fa067c0e30e4d03263aa919481730f0414b80b9033e0a6a05cc0e901460a5c11d80d301720cb405181630e46005c3dc40b98e46028c0b094e72d7e0bea051c2970782582c0184065889a00f200ac0150315006eb9d801b171d01366e38b608097371c5a94023809a008c0188d750047008c0328ac10096016608f812c8097028c2c1802300962a5c0268abd00b204b430884810cf603f4a828ab28147008c051808700ca2b040258a97009a2af41c6805901c6035c06488a7114a22ac40f87dd10aa47ac8e28ab1019e2adc29c8a69130a2abcb77862d084a04b44b382b505960b541fd40658e5e0192026c0d7009a01760fb805d0a4d013606d80b90046035c026805881b7035c39180db0236063419686d5095d036e05c8059009610bc06d8aa315ee08f457440db80b21abc435889f237a4ae4be784032a4a174205cc05900462b042178af30172007a06bc0db01ae35d4217831e81b7113401e83c101af0194011859b004601640258a97293a229c43283030c1259c407e40c980b2008ca00812c8097055c025842700cb008c02c8ac11566294407e404d956617b42f7404b804601640ab8ab1156600de2ed812c8047008c025818b0eaa01340328037003d019606484cb014601640398905121217fc2fa86e3055616f442387e12596035c2339401114e227c9888815253a142428e92ef02ee19cc3418b83152a044403292050a662aacbcc821101b504460828059061e05ec38283171629035e02c807315a1032602c807315e602e62ed8ad0809b012c0118755031601640268b010172319c14c8af31556125c2de86b1063a303496584611706086454a40b980b22c0418d832515564ee4453889f102a207c9008b83152a08640f38461163a03f45688625031d01a63a996ac809b012c0118037853201a2011c04b00b200dc011844d1b8e2a1c60988a7158e016438c80b915ee57bc57c853b009902e602c87190a7201362ae80fc8047016401b804b02c62bf43548023150e2b1c17f80fc804701342c4811d0e42041410c8023082211aa026c059006e012c0b18afd0e422a7c0268a8707d2097c1698af9061e1b142c18481158d01367068058806f012c0518059055616f444787e1259602e406b80fd08d2119402688cb14fa1ac49dc8c0d113e19ec24e849b253a4efc0bc8037023a058c548838d2a1e470cbdd833f044a13fc2c180112f62089c545404d81fa02e402c804d0ce6038ca82860906110136025804d0e82016407e846508d202e406b85bd25961c843948c0d113e125494e93bf006e058c08282d3037e047404180c92b820a1453c403788d2016405182ab10ea211c40d8609006e36ec30f853101df083c08840db841e0baa05cc04b00b201342de92cb0e820c941e18589024a1254ac794e5089a02e407e80db08ca2e0a06dc05901fa0ca4a82860d1515013602580592cf601341928589092a035c07e95050c1a182405c8a8a81af01642de92cb01ad013602c85bd2596013406bcb8308ca03f2026c0590096028c1558875108e206cb3d88c7119629f49dc889f253a03f4026844d0dc6035a026c0592cf629f435888cb026a058c8db8a91078a036a025c04b00b200f41e1804d2e660f140778185153e238c4738ae507722bf20c2c0ef00960134b9983c5111201640cb8185150a231c46583b9152106161e28184832f03bc0268059007a0f0c54e82a126522a62077c04b009a5ccc1e2803d0786222436d80ef03e629f40cb80590c12143407e41f380961b6c4448059007a0f0c0269733078a03bc3588185150a065cba4889f253a4bdc54041978a4e06ba0c2c96300b103be02c8a9f150e58e4306860915ee04d40c2404d807a0f0c0258889009a00941e28197009600f41e1804d0dc6028c44480ef00b9013602580fd11121b6c390805901c6013408e81f3026a027c1e28057032e11942de80db25962e0c548419780b22a7c4b18a8681b70164234846527560aac2de8c0d02f205dc3fa87e12596126c1d38b83051e231c53e875b0f16180a026c0fd0e5e016430f83d701b6013454385830b1a3964b818a8c809700f405181a1036a06cc0d6804b1c2a)) (q (ReplayFast.packedGroup 6 0xf2ca569190814b003c65c820d07a20c9c45c91eb019a04b405b83fe801f003c01180a5025a0336bc88cb0814b0294196800f00460f4465c820d27c222dc3d591df02de073c05d8c92801f003c03bd25f0259003e07380af0d961cbc06383a30796033403b81d503ce331c658800f1925039e0638bcb0e5e0a8c09680cd03aa039c3648cc703ce0b7c5ad40e785461cbc06681d5025a0f2c0638bcb0c922d6c09b81e707ce324cbb088b51162207c8ea810527ae1a3405a85e5067103861f3822a819b031c5e5812d063a0f2c4dc89b50d861ab41c683f92a220da4660888d0d760894470825a818f031c2658cb102ae04b439781a30eaa0cd4bc886bd0045031e0d18157025a0c9405783c3197233441e594091166215405693d319820e1c35589a6816f0c0c052d40516b5027e21780a2811b0624139406d83c6079417b405d9e3208aa02cc45509910126063854b028a087a016c73f0e860092014c02d005100ee1e885ea806f062c01e403597d210b46084021871a2eba00cc49725de47f49c1400d801a1c843508325000204a41e180a52f410036011801907921c7c006803706b600846a98bff19f228e451a81752a060c741c686ad08d2385c3f487ed2402215441f87f30972147c33d850507f6146cbdd839304120994bb34021803200dc00680230792038c01a831d004200ec0ba93648077339c5bf82ff194d0086011800d006e0d6c00c83c901c600d44a787f5071a0ff4103820907f6223c01081350e4200ec0ba8a0f142222241f4967b0a4e132c24f810b1a9a1b142a9403b801a00dc1ad802300320f2401a894f0fea0e341fd82fd0042385c11282ed28c2252a01ac3c917d605d401a40378032008c006820d009200ec13e8037004609f41e483b5129e0e3440d8b8719da4ec4657403b80762fd45c4822d1ad900ee106803b167627045ec403b82ea08341e495030fda1eac0e7803b1a2202ec5d2404980460064010804900b205d4006805d020e2f2a02ec175041a143c1c6810719a10166011820d026a0f24006872119de2fd46b683e9071a0ff408e810504be08ac16987f901ce358c120885f0b061894b5140498046083400c83c904fa00dc4a78778806f363c5e0402180320034011844d01d20084444820d074600dc1ee840900922cec01dc38d0a1d00de0718885016e0e341da40218746008435696e7111204845c7825d16fd008602e8bfe803300841ef80e10032008c1068d8f025900860068023011a008409a87210d42149c8db402181c20064011800d011a008401b8023041a04d439080a3023a021c04f83cd00762ec461b838d0176050447b8f60807701b4011403780420064011820d001a023409a87210146047461f80870382027c05d8f61035a3e2a010c00d0146016200cc0e100460034046835b0e42028c629801907d200843508037188d00860118c39010e18b41e28c5312fe1aa45d9838d0076318409694130c222e4c45288ab247a05cc3ee885523d619ec010891907f900ee08e8bb3071a0f1461c8c5308d221ac53487f708f2229c4c282fd050e4c4401d827705e100660518019058a138a00cc35b01461c8436d97170a4e1a845d9838d093e073461c802318a611a409a8087079a18b405d80cd040a047404f8f7f2a92551c00c8c610d760acc34f822080330e344358a690fee11e4453898505fa0a1c988826f00760bc400c819c81c3003407080a318d1038600680a301c1041e23d928881c3008c106800d011a1c84070859b004608346408c41058a02ec0668bbb0d42149c62784fb1f3e4ea417c90be819b008c05d83cd058a0cd41c68107028223dcaa480cd1ec105062cf908e820f008c05d82c50f7e041cb3a94252129041e47b9549217d038636d8c41190204d43908023035e2224293808701761a845dd811d071a027c7c488f71ed102366ba844d011a31044448049010d0236074844d1aea182417488ab23d60234272820d119e06a2046c60905d2229442a86a91aea0e34b4c898525ae0f1415e405d97d609745e9400d811a003402e860901c2527445388652dca35d42cd80e1293a227c900802307921a342f285df2a0622a43b388a7103e1ac424682fd01da03f694d802281db2dfc6738c7b129503866ba802301c2304c454876725362fac27180d11785038630483b100922eb205bcb35041a363c596408d80020172024c4bd0bae174c2ec830301765aa43e78482801b01746ba80b700b202dcb3d8527011a00341f486391aea1b3c3908023079203b46a98175009252b407040ed816e0fa401183c9041a0d14a5681ad215103861599062816f35d401193d501c202dc67c8b6b041a04041f840b79aea03840768d53041a000405b40ed9aea03840768303032d03b66ba80e110ba065a070cc5d1882021c18184bd275a17644118769276d003629387210b12003434e87bf27b502de1688b890fca2fd2024c0b7009203b205bd6791aea441450d8a1f19de358c6588bf51ab6187c2c284630f521acc2aa83c910ee21d4439822704525c6c40491d510320a44a7593410832105c0b8875b01c20e2c05b876081c303845fa80ed97960a245ff40e1acf201246778d631ab6354c2c2820d01fa1fe414640498092324c1448cf8809359e402480fd0fd6540a024c0ed0b06041c35b86cf02821c441c384f50c3e) (q (ReplayFast.packedGroup 6 0x1b40118d71092e1452036cd4900ee13e403640779a9201dc27d8daf00f21adc6a48d15000601a46b8852511fe3b746d38017038a05ac368853706c21c4203ccd4900ee13ec6d786b71a2a000c0348d710a4a4bdc47f929d1b4e211412781c502d61b442998ddd0e2208141b2836b040101de0368d4880d300b4034818b190635c401e81a1036606d40d694ad1e7242f48359005041e14fcaaf406d80060d1c6b840699b1600b600686db00a6000c1f594ad220a025403b802d1a5a01a45c7828b10d235f431a83230fd60004acd8bfe80d3354c69684970006003c36d863900d220f46ff40698c16114c1918d7c805b000c02994ad012a021400786db0c1601b40348079171202e4016807b023e20f2036c003295a01dc007860b00d902e65bd92f7171101ee5bd88ff173901b61e3807a80d3000c02994ad012a02140dc806911121134001977d05fa01b2034c2c50c1621d4439927910262064164834f084a422405780691a4102be97b85c91ac50256042860b19f2338c6208cef02f64bdc41e88411336219496596e500022dac5ec80950bbe186c3468d0707ea101204ac60b2dca2dacbb782fd004902161f591b72cf61ecc30c80851a0e31045b5828b0e3e182c007893509ad02163d98085189e261447f8c5c810b118c3d9860b010a2dec69d853b1cb902163d98ed9231e02145ce88ff1711021638f84630c160a2c1db877510420d3a03dce5d1dc23acc3a08ed880ef31a4003844280a7018c006400f88c6119c67740079326263c07a8c5c8007003c0038cd50006003201fc5830665000e007800719aa000c0578523007e04d4b7b403f801e001c66a8003015e148cb2f812d2dba2d6c181862100022f2c18e81011be21daa001c00f000e33546ba8053025a01ec1e38b5b003a001c0078cd5000635d4096807b078e2d6c02980771962132c01f86db012a01b6a56802591aa00b41f580250e420a4c9eb82f300da031453c806b0af101ee03b800f000e33540018d75025a014c65884cb007e1b6c04a802d07d600946498001179611a424b807b070e1c14b1b808116b649541c1801d0526331c78982f280f7001c0078cd5000635d40968053192652b41f58eb31962132c01f86db012a1adc0008bcb063a261c2c1807b198e16b42db85b52cf204e41af8a79003a2d6a03bc007001e33540018053295a35d409694a7089a1b3cb6f8b5b078e0fac8c74053801e001c0068cd48007001c0078cd5001a001c0078cd50006496c0964003800e003c66a8cb11972324c05c816319a213ec0018a75198d000e003800f19aa132c0018cc10236064cb7795892661000e007800719aa1b5c65c80b902c6334427d8cb11926125c09a87210a721aac03b8321179648e419281c707d609bc0428b5b04820f1c145862d05b20bf41e18281024a04e402980b3000502e6003800f0436335204ac0071972334427d800f19aa324ca568a75235a46ac76a8001198e1cfc5e58077863a02f2003c007001e32ec06388a90ece03f403b8095000e003c65980c7113e4a740218858812b001c00780b90046025405786d3018e229c44f881f253a04fc07383e7027a325466486251966005c02186b70a1249a428e84250ae205bc2438c2b23ed039e05780b9004602541d1800f000e15245ae8dc712c603545e640c7800e003c9dc886b018e2f3205cc007001e09f46594095800e003c6698095004602e45e6838d076a32ea05cc00705e9025604a800704ce003c1e3896301710256003800f012a2d72063c0ad19850256003800f012a32ca05cc3c317990256003800f19a6025405786a9176e325204ac007001e334c1f3813d199232543128cb308d2194c155881b0489001e05c800706b6504c003800d00c602bc6538c89113e4a74bce4007801a001c09a8095018e039c05c80ef19225e7441f88a9015a036a077c2ab108e58fa063c095001a02e40038135190e32bc1f58063015e031c44a888f23aa1d9417485d7014602b40968bc12b362d5c10e8293161232aa063c063015e47140634095801a02e40778a37195232bc17486af07d6018c45280af104e215404a86c709f6269c2c48387092a5bc478340ef801a02e40778cbf1916504c2348063113e02bc94e885881df183400680b901de324403180af09f612ca077c6af001a001c09a8bb701cf5bcc05740b9800e012e0b1821b0019001e0068d75025a1824003804b2dba0fb40578c87092e1cac15588a5113e21d494e88590bba02e40008bbc8173182438c86b1063a5a0c69b8c8c800f001c073974911521d9c44f9201253a22943ee88a710ca207c0dc8d75025a000430f8609017231ccacd831d16b22d5c2988469277e36ec07740e78d62000405ccdc71659001e30480070ce61ac400095051781001eb6e80af2e92227c94e80072f3a329a003d749114a21544538865103e5b7405783ed0c72187c3048bb72ce21bbc17e858300024f5c5e080b5238a12140038425085a3d4c655400f801e039c1e091cb017200f2083c3d10045039e007872f019b062c26240c7815a2f0205bc2c1049a5d0c11a400f825a0f2c096800f0b9a4b2cbe88db1116102961e18ed2801f32e4397800f031602945ad830300c202dc92f80a300460cec106842f08a102de0528b5b018e2f2c16f812c814b1cbc007818b014a008c91f83e7025a) (ReplayFast.packedGroup 6 0x1ab418e96fa806f014c01c4019806e006401ccd3b0d8a000c734852f071a211c5f492790b121254977401980721b1c01b800d07da2354001804f063200640958bd9040a16240358181018a07e201cce61006f00341f68001026a34846778d630d8e26dc2168d5b02360a4c0228461161220a444a84cf238612542c48bf4805b064c13695890505007627d86c7104a223ca2786e7084a160c14140158002012a003c3eb00190006016872f019a00040168015000e008c1e881e1005a001c01180150006048c1e8861d0ce619bc33a86af0d62038c9308bed176222c469f8b332bde2fbc04a8015005a1874003802307a2498445891d500f2182449485e5117247ac45a8865103e048c397834f2a1206f400e8bdc80632fa4a818c4e802b010c000802d000e00e45fa8043000e008c01b8007004600c445c91eb002a00b4397818b00860f441fe8f8f070e3f2c6b64031808600c462e4043805a001c0118031087200b4003802300835e446344031813e00560038023005a0f44018801507820cb4af591df000605bc020835319de187439b88b124f21b54233851f092a1adc2e5404196f606645c44015805a001c01180150b06000c30e83d10e6e22d443294fa806b2ffc3468c68802b00c40038023005a0f4401a8303007222e48f583fb070e1adc36a80150e1900e61938022806b001c0168023006a0e0c0439791171100d6003802d004600d44c297911ac500d60038023005a00d462797911a4100d6016800700460f4400180351d1e317201bc20d1aa500d60038023005a000401a80432f2254246774015802a261a01ac02307a218745dd8be9171a0adc45888b92472207c8ea91eb05b62cec1c18bd9006a0b245e540318002001c011802d07a21cbc0188065006e160c01c84eb0b1a22d445888b9247247548f580411776304416d83832ec901061e884eb117247ac45891d511661f742d18597071a0ff41068c690d5a543c3468603051e520c3c8403999025e446b640378c3a0f4439b88b310aa00dcbc88bf5114235b201bcc8111422eea019c28f05220042016c007001a00940348025000e008c00f80030c121cac44f8041088231aa012cd7502fa028a00ec61d2c561a141fe863d0d4e0e1c2c1830080132dec16f8be8800f00240128009005a00e40048033005a341c68a83cb251622c493c800716d600dc00e8ce300064bdc677402d805a52b41ac8047000e019c01b801d0a49011e38f83a3005a062c00481b9000652b40348ee10796157415b401d82760072019c04d001200ca021c5dd0bca0c741e58945074d00e692f8c40803b0024019802d003a010a019c00f00050076016818b009a00242d2849f0006182c00e82c70b0618f409f8873123646f440c842508fa341c95c8d14803b00b4026818b295a46b424f84cb037204fc27690430ae20074023814b02664684019879d0072111c1838305255d0136026802d008752b4021404d827a002401685a5000e00040dc8ba916d62cec92f806712720c749818b89241e116c45a88b11172207c43291d523d60e9c2ec8b8f2ce2156c2bd4007809a018c026800100120a8c03d8051000e000a03dc2c526061884034873711624754acd807b17b10136016804c80f722d44328c5700050146004925f18d1013618182c5031601840f780438a4a0d62016c009004b35d4016400980865d2445388650012187c304802500a2013404481e080a35d2444f91bd24be4ae490091bd2fa22612026c2932d9100960dc80090086009400f9749113e4a74453871900f6000a021c00900861824339950480871ac400480250372007c0008253008601445d840438d5e1ac40008bed0cea19bc353861f0c1215a41e589292a22498c2f2881110e6185c45a8003103e02142394009804a010c00f861d0c120254ba48dc5114e335c43282a3186e01341e583e700124a3467440958d6200045e84089a4be140a03cc3cb0751010e30480430e56229c432807900ce1884181976f000501e691f86090e56229c432829300f21874b6485ee80f300940218c4280cf497c043404380020094021807317b5010e012949d063a227c9008b83008601cc5b64043804a062c01b8293293a229442a86b107ce022403980431a2647141c6969919ca04f4684404387ce01e414983e7011201cc0e980671a12527444f8043253a182438c95f3074a1472033c07313c2527445287dd18e622ac8f5889f2402229c4328815063a1ac41d3855b2682179403381ad036a06cc8588f3301563fe2044d49d114e2194358860919f618741e592c5251a33ca012c7191aea0004012808919ce2f4c61c86b1293a0c74452889f24022e0c5b183ed2dba336424b968319e6222405f830c8113009400080890172025400140b9a93a2faa04ac4630c3e229c40f88652efa315c17e80ec8113304c453800310ca207c40a84690c3e18240dc8c5705c902163a98482804b000c01294a7089a1b3cb6f86090e56229c43296e5103e20540dc80891b9e0212012c6090e56229c43296e5103e20540dc85230966009422680e90c8a13ec0448b5f1af63372012c6090e56148c45388652dca207c40a94ad03720224042801d004902268fc8753069d0216304872b114e2194b72804d0bb62d7a03dc45f255101e61c182a70b6a01bc044407780c62d7a036cd490006)))) (q (q (ReplayFast.packedGroup 6 0x2eca005c023085e002cbc88a511871002e0a88c52800f0004005800700960d6a003c00d0022002c39080150d521b6c00380290b120c9424a802d0042007467382e90056056c5bf81c71a9900b601483e50022132c005801509e6000a014c011002a1aa40148019001600946294029802a00040dc800b002200845078a1117d60ee41e38b7f0052352c534825f1a9900a6000800b19ce04d400884cb000e1b6c00a811b0d7600b41498d4d008a000c23091c71612229a010c011002a1aa400cd3270005005600580110dc6028c6348cf9002a04a405683c3000635dc01485390c1e0444000811d0016354c09a8721012e08c45c7828b01ed00560058d53002211a437180a318d2125c0dc86c717fe1ab41c6831d0bc605dc0038015171e1f64a8080cb2dd9005600880010016354c24b871d0d8e097c115809b1af900460298011001634b468b803317bd0046029800b0022009462340118016014c00886ad000e33640158b7100a6004400580010e420474082821904be020c69386c514d2000c2058d250902160c16640118016014c696400b804a003400081352de6005400580111902317426f8c4e8023004400580030886005400681b90c22500445388a5102a215401085db08ee25dc04c86a9186a0064a82402198b604bc6224011802a002c0068003005e082c03180370c22176c0108010806f32045dd8319189d00665c9849d093612446a8401181325edc61f400b801a004400580190067162424a84d30005006600a801900660fb4008800111aa162403580c5037d00ce00580110d7e00040198099170e33b436d800700561abc6ac802d00863582019c00b0022007409486a90e4e229444f8855240200cc5c1831b078648b41c389a719ae15cc001403380161aa4008801d0e4e229442a8b6f134e00be1c38e9e803b18440014019884e0046029800b0002012c07180110032007418e802f006600dc5db849701b626243668d04806f38345c34033801647144478765282500be005800d005e383403b402f801600bc0158b6e805f00040258099001611a460682ab0b7a19ec44787e125965eeca87959b0b0608945ba833314d22dca00ec0190016000402580e3003a2cc45e7802b85fe000a00ec0010016012c01582a080330004005804b00320a8400681b9058a004407180030c224cb44538815103e108c5f1801d179d0066008800b0002012c07180190006176c99688a7114a207c42a91c51ac217246764019863a0004025800b01320e3400c860d14d221ac68d8cdd114e2294a8288150fba2154001867b2bee255cbdd40198002002c0258099071a0ed416280030c224cb445388a5113e205440f87dd10aa4a74a8782250032346c66b801d8c4a166200cc00b063a00040258099071a184436e8f2715724bbc0bb97bb2386126c2c184ff066634c44f78cdb00661bf2008c0390032002c017801116de2f7468c83c702c90046017801d001a006400580010096038ca0988a5113e1f7442a929d240200dc1c6831d2a1e566c19f93bf00ee248c5b980f902f24aa4113867b0936470c27f8010806f2f3c5988b1117c100be00e800b0057108c001401d8032002c000804b01c60a8404c831d007200742de8bb72596566c5b4401d9ab22e1c306834080331b5c00086bb0059002e00080530096002c04c8d6d1a22006411b8da28033000409a80530096002c00396ff001a1b6c0dc872104de00e45d283c7003204a42c484a309423a7c123839906d6095401b803f005d006600080530096002c01c8ba50542566c3f6883f0851002e00c802b001600740238e611711011e00c80398002097a00ec00104be2daa005c02b00321b5c0298001078e002c677849700721afc0168cff0d56011c00e400b851600ac00080190dae014c38f862d00160a0c2129589059a000c730951704d6356a005c02b0d8e160c20983c709f6002c7308bf48017000409a80072dfe057474f800b231900ae00c86d7001a06e40008053026a1c8400396ff04de00ac5f4812900e216245bd84a11d3e0f1c123839904aa0dac0358037007f5bbc0c1816102ba035c15d8139018203ca01bd5c9178900ae0298ce3000234842348a0700320e34356802b078e0a2c316959b0cbe1f643f487ed259648041128855107e1fcc01b91c30426179c2c18547066634d201bc4fd091d00ae000825f16f500660008053003213f427f84fb1a42281c6718d3b000e189401b8be9009a127401f8b7b000600ac41e881f1ffa02d40df403f8d5a0e34b7695010cbe1f641088e368057014c00c84fb1a4234ec671803717d2013424d849d071a1894362928902de05e40158d350b0e53cc9a88413112a004cb16402b80a6006427d80011a4234ec671803717d2013424a831d0d5a0e3431286c500561f7442a833d2f76089401f402b80a61b6c39086bb0a6e00046718007001a04d43f4881d1092566c7fe853316f602d41028293005607e2026c6c50a761c7c222883b25de000a01bc053003213ec6718d3b0b12125427d8d2108d202b469a8e9f070e4d4442a80808033014c00c803719c633bc6838b6b092e0f1c01c804d037602b467f404d99de223c023d27925ee000a01cc6c717b200e48e2403780a6006401b8d211ac62e24003804317ea3e4c8e240438b120464001881d0b9100de73080368073) (q (ReplayFast.packedGroup 6 0x19639b93df077501260ef81a70002085c10a8017005a00440a482c70a12562c024891a80c306b49494049803a0122020c1670dfe000407d8edd032a4b4c0aa81450e0a1a7c2f98203061e027201ec705007a0104006403d8e0a00341ce8001021a04e438281c30d6e005c34f85610e120c4c1cf814900c213240cd81f92c12030c01e919080c3000438281c3002e1adc34f8709031a1b542a59269005900f600080610006006c01e813f03660a9200dc063002a007c2de84d30bb64b2c341805317060132006c0110002006ca5e91af0daa00340e1934b2e86039436a86b7002e31d4189829e800f001c0364063800e4c0a00fc007003d0186003816880bf001c7654017800e005a02dc00709d9016600390aa80af001c3aa4053800e3142028c00719c9013e0038d3c809b001c5be404b800e2db2023c0071885011600383ee8087001c2944041800e14aa01fc007175100e60038c82806f001c68a4035800e35c2019c007183d00be0038bda8057001c6384029800e2e62010c0071815006e00380110daa003400081c3003601f46e786b7002e02c425a853703ae0cbc198878101661adc08e81090126072c117401b80220004289801a803b122c35b8058801b52f4006401b829208e2008c0a3000e006c3aa801d014e0044010802900564022014c007002e3bd40dc9569208a0d240f881e903ba0d9c1b984b70982015c3e9906d218a459c88891b3234603e413084472f19008600387550036005c77a801103724654010833502522014075836d01490086003800300424c0c30887550036033c4548767235e001c00e801b002206e43aa800b0a6600a407880e500c23aec7d14029800e006c3aa848b2a8e277a010c00700221d5400083e7016d0076003875500363cec00380288037001c0158007003a04ac0088755005e1494265805f200a006c78494911f6e15644908e288037001c3aa801b003a004429284cb00be3efc0dc80d900663ecc0f680211e8900ce26586f2805f001c00e801b002206e43aa8525099600bc4408fbe805f001c0088525099600743aa85070a16017c70a86a1200a001c00881b91d2a1d540178fe72a92122a017c001031209a2010c08b028e02a43be879b0265007600380210eaa00747d5802b8366099a010c01d000e0084014c1b504cd008600387550022008400d901f0052404c7868595000e00843aa801b203e0044014955f202500a60f581ed1ea1008600380210342099a010c021000e099c08a801b00221d540fa901f2026115c07c81b51e1a00a4821802d0056113c245811701e21e44030877f148d00b600385248057001c00b84ec8053001c0fa81b90a4a136c26a84f9011e045422b8e27078a002c297884723aa12dc0c88557134214da010c01b016a00440fc801d800e004409f85248037001c03a40118022001c29580070eaa52f2008c0070eaa14ac006c023262a002e00686e30022002a00cc13701a5004600883e7000204dc00c869b0942047408282ad01bd00660008011001a001400c800700220f9c0068001020a0934115806f0496149409c81da8033001c0008011001a00141f386b7021a14444c380190036066c0fe836b0455006e0068001021a144435b801109921154187401980220004006810d0a221ae403f805b035a088a002c00703ce0f9c284849f027e13b42b8958b1dbe06cc093819b036207e400280c503920b8c2188158801b001c00880010eaa0d6c0068019247e31ac00d849f04b21b8409f815f09e2141c13a401b800e0d6c0068d2f0006362c9948d548033000c0038023001a362c0088d5501a25014635400d8146001c1ad801b001a00640119385117247ac45891d511661f743aa833700390066003835b002248fc63480a104b20f9c064400d86b60044006923f000618448e395e9113e18a48de920100310036003835b068621541338755002200040118025046a0f0c2c188a1001900761ad800118d21a845ff86ad01b9006e1ad801b003a008c1e89385116249e40038d2d1aa614a4064802108d233e2010c02300225f841ed8c68803b001c00d8011247e02841f385250191006e1ad8003238e227c8de801b270a008a00dc35b0006004491f91c7113e48048de97d109e50066be88c388023001c00080110eaa0d6c01297050032362c6348b8f0d8618aca0f828b116a22cc458923910aa475408e8035078602b40948ed31aee0e1ca188ea71afa160c36f82d68033001c01297050022099c00c8b9118d60f0c4b18c008033001c008826706b60094b8286c30d520f0c00e93710c56021c00d8b34802b02240834011800e00541d1970500221b8c0058019171e1b8c00580071b16000406a82df17fd006600c83e31b9d0066b84857716fe006439b40158dc6002c033801518a6001c6348c6b2f9e00669328002802b004437182a3001500460088015004a311c629827f18d1005600880150aee2dc413f8b7e802b34b45c786cb0c920082008c0071b1634bc6aa81a318021ac400c400b86b6002c0128023002200546a98d2d18d20ebc010c1a317fd00560088023002a345c62992a3128622c45f5876510d602b46a5401597fa09fc6234011800e008c6c58d5504fa31aa005c00700460d6c21781a3001631ac6c58d5518020bbca81400b804610bc006800b0082354a006cbeb2f22) (ReplayFast.packedGroup 5 0x3402b83cb03ce364a008c3830031001e0008011001a015c2178509000e00a40238013003e1ae413e802f0046000c002861111b2012a014c00d00ae0044284849f000e002c00f805b055611a4212881b108e000c30894012536545c453847f0c5a20547354011800e003402b8025003e0aac2de881b25960044014883f115250040014029800211a495488590a3a1a0c02981751706008c02683e7026e079c08293d7009e02d431284828023001c02885db000500360068011058e00f47e540218586000a009c1a30002004c0c680330042001c00f80610e52227c9008025005609f4acd80230052000411181b505c100ce00080070df61c0c0b0815d0b06040c20a8027024e05240008027016606cc1314027802e1322009c1a3002500662f5803b0bde00d400a40138002160c0b0818d02d6053400980250bde0064608898505be5e445ce80230526009c1ae827705d9009e00080e080330004005816b0b060584381818d0de2004c01285ef0e0a043c0ae8059257222d445b885f0f5622441208033177631bc013822b00320f9c0114019800208ac1e28019016a06e410681d10256094411f946105d9009e00592b9116a217c448887b084a22dc3d580250bde005404380270046011410684e10256074405d8c40804f090495c88b5103e009c18d919b1df244e462782cf02263102013c6b3257222cc3648059138a009c24a805b189d00ce0008583257222d442f88911162475498888b30d9206341e58033006e4d04acd831d02f205dc5cb962b06fa271201bcb3b1812290c00140338002160c95c88b510be2244120822b00321b243118705021a043c381816102ba050c3f780230272017406181f122f605240d9816c8027009400983cb18ba26141ba8a371459004e01280331ab6358c5fa8c5d0c461b24695928b28661acc18e864900aa1a14a2d88b12c56101c07f880923aa15441d38091002500ce01b8033251617ec2ec88b117da3e0c62a403797de05444c24035a47e008a019c6c90c464dc42fd942c800f00cc012800700150036016800c806700dc033803f0c5a0044284849f004a00e400181a3006a016c2338033084a153cacd4067800200440128039000a008c001803508ce382c0d1803280c31abc358802080930f0c09493370021003e0078cef0c5202bc23e8425049d0106008804903ca069c10b8215002e018402095ab0039010635b8017000205240d681ab00ce09cc020898680cf00040a481ad03561444046406183ca0032024c00100c201240338003035a06ac118801b22dd019e0d38001042e085400881490d6e1424ac5855f19fa0ccc61d827b0491))) (q (ReplayFast.packedGroup 4 0x8c1e88017001e079c7fa87351162475402480311d1e000a007c0010032001c004802307a2348453888b5103e003402b88b124f2003c00140178006006401280070012008c1e8801b1266001c00c80250012008c1e8801b008a2e2416f8bf50012010c003802307a23ad40068057002e215a004c001001a015c009800909f2007c1878e3300510026000802d0366005c00680570d6e004c0139589049e0024187801d01ca00a2004c0070032000c024802500c6019400d802b116a5fc4004881f015d00b6000800d00ae00cc01684f90a2614440e4801e805b0004016800d0066017c76e814502aa015c35b802f03620aa404b840b004d00ce006802d0082015c35b8f010e0e00bc0d880270ab245ea017c0010082005c024800d00ae1adc0178027036e05fc019814f01f6007403e82bf05720c4414a841f047d00ce016917a805f00040168041002e003402b86b70026066c0178edd023a09cc0a2835503f500be000800d00ae130c0eb80490d6e004c0a780fb057e0ae414a8961130d00ae6718e8f19dd00a600083e7037d007e003800b0032009403182af23fe1cda00dcc5d1d1e313a00cc0250006500444f91bd003e006400d401f8006500444f91bd003e001c538920f19ad007e00680570026001c008c5eb0022005200cc001000e) (q (ReplayFast.packedGroup 3 0x3c0118009027e0054006805700261b4c18e85091eaa49a41c384250006251c9448de10ce6127424d8179116622c445c87dd23aa47ac16189d713b6126419f40018002001c0088015001a015c007802300122fd416f8005171100560088007002a0004008800f004600240068057000a018a00ac00d00ae004c0078023001204fc62e8ddb10421b4c62081310a1249a423497568023004400383cb00e600545e8920f0b9a22c49658db0802b001c0a880118002001c0068057002600445d88c370c52005c45892b90e6e26140f38014802f1d949dc400f8016001c1e8841b1bb500260008007001a015c00c80250012) (ReplayFast.packedGroup 1 0x4809f0092001c00a83cb001a015c008800f004600243698007027e376c410800117b2142493484250041000600580070002376c410883f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36330 : (runProg 6 (evenMask 217) (s36330,get4 s36330 0) p36330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h40 h47 h64 h78 h86 h91 h96 h103 h106 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36330 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R (R Z7160 u40 40) u47 47),(R u1 Z8 1)⟩,⟨Z756,Z4611,Z756,Z756⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5402 u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2751 117),Z6126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3833,Z7423,(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R Z4925 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2000 u40 40),(R Z5584 u126 126),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2927 57),(R Z6469 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4115 u126 126),(R Z7604 u64 64),(R u65 Z415 65)⟩,⟨(R u32 Z1190 32),(R Z5035 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2264 u42 42),(R Z5742 u103 103),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3093,Z6736,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z627 78),(R Z4396 u112 112),(R (R Z7762 u30 30) u64 64),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),(R Z5286 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2665,(R Z5847 u112 112),Z2665,Z2665⟩,⟨Z3378,Z6984,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R Z7209 u40 40),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4644 u109 109) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),(R (R Z5521 u102 102) u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2810 53),Z6214,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R (R Z7450 u30 30) u47 47),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),(R Z4945 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5677 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6536 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4218,(R (R Z7646 u30 30) u40 40),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1245 57),(R Z5052 u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2321 u47 47),(R (R Z5794 u109 109) u126 126),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4478 u102 102),(R (R Z7807 u40 40) u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1446 u96 96),(R Z5308 u126 126),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2683,Z5865,Z2683,Z2683⟩,⟨Z3441,(R Z7030 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R (R Z7280 u40 40) u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨(R u4 Z1822 4),(R (R Z5540 u103 103) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6319,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z309,Z3938,(R Z7482 u64 64),Z309⟩,⟨(R u86 Z1127 86),Z4978,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z5696 u102 102) u126 126),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z2999,(R Z6618 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z541,Z4252,(R (R Z7686 u47 47) u64 64),Z541⟩,⟨Z1312,Z5226,Z1312,Z1312⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5812 u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3247,(R Z6895 u40 40),Z3247,Z3247⟩⟩,⟨⟨Z710,(R Z4518 u103 103),Z710,Z710⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5355 u102 102) u109 109),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2707,Z5986,Z2707,Z2707⟩,⟨Z3501,Z7083,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,(R (R Z7361 u30 30) u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),Z4710,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z5566 u112 112),Z1871,Z1871⟩,⟨Z2905,(R Z6398 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z365 68),Z4086,(R Z7540 u40 40),(R u68 Z365 68)⟩,⟨Z1160,(R (R Z5010 u103 103) u126 126),Z1160,Z1160⟩,⟨Z2226,(R Z5722 u103 103),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6669 u40 40) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4303,(R Z7721 u40 40),(R u68 Z583 68)⟩,⟨(R u91 Z1369 91),(R (R Z5260 u103 103) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2610,(R Z5829 u109 109),Z2610,Z2610⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨Z739,(R Z4551 u103 103),Z739,Z739⟩,⟨Z1593,Z5384,Z1593,Z1593⟩,⟨(R u53 Z2731 53),Z6046,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3570,Z7120,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7171 u47 47) u64 64),(R u1 Z12 1)⟩,⟨(R u32 Z766 32),(R Z4616 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1689 65),(R Z5406 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2755 53),Z6142,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,Z3841,Z7432,Z175⟩,⟨(R u53 Z1036 53),(R Z4930 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z5656 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2931 121),(R Z6492 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4119,(R (R Z7620 u40 40) u47 47),(R u65 Z424 65)⟩,⟨(R Z1205 u22 22),(R Z5039 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2271 106),(R Z5746 u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3098,(R Z6747 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z637,Z4406,(R Z7775 u64 64),Z637⟩,⟨(R u32 Z1405 32),(R (R Z5290 u109 109) u126 126),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2669,(R Z5851 u112 112),Z2669,Z2669⟩,⟨Z3388,(R Z6991 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R Z7237 u64 64),(R u65 Z31 65)⟩,⟨Z879,(R Z4648 u109 109),Z879,Z879⟩,⟨Z1773,(R Z5526 u102 102),Z1773,Z1773⟩,⟨(R u53 Z2820 53),(R Z6254 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3878,(R Z7455 u40 40),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1105 86),(R Z4950 u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5681 u102 102) u109 109),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z2947 57),(R (R Z6558 u30 30) u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4226 u112 112),(R (R Z7651 u30 30) u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1270 121),(R Z5056 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z5798 u112 112),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6838 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4490 u102 102),(R Z7826 u64 64),(R u78 Z692 78)⟩,⟨(R Z1470 u30 30),(R Z5312 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2692,(R Z5869 u126 126),Z2692,Z2692⟩,⟨Z3462,(R Z7047 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3760,(R Z7297 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),Z4684,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2891,Z6342,Z2891,Z2891⟩⟩,⟨⟨(R Z329 u103 103),Z4054,(R Z7495 u40 40),(R Z329 u103 103)⟩,⟨Z1131,(R (R Z4995 u102 102) u112 112),Z1131,Z1131⟩,⟨(R u106 Z2186 106),(R Z5701 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3010 57),(R Z6630 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4272 u103 103),(R (R Z7694 u30 30) u47 47),(R u4 Z554 4)⟩,⟨Z1325,Z5230,Z1325,Z1325⟩,⟨Z2576,(R Z5816 u126 126),Z2576,Z2576⟩,⟨Z3260,Z6902,Z3260,Z3260⟩⟩,⟨⟨Z717,(R (R Z4528 u103 103) u112 112),Z717,Z717⟩,⟨(R u32 Z1556 32),(R Z5360 u102 102),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2714,Z6002,Z2714,Z2714⟩,⟨Z3538,(R Z7089 u40 40),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,(R Z7386 u40 40),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z4717,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5570 u112 112) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2909,Z6418,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z372 68),(R Z4092 u109 109),(R (R Z7556 u40 40) u64 64),(R u68 Z372 68)⟩,⟨Z1165,Z5023,Z1165,Z1165⟩,⟨Z2233,(R (R Z5727 u103 103) u109 109),Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z6678 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4312,(R Z7733 u30 30),(R u68 Z590 68)⟩,⟨(R u91 Z1374 91),(R Z5265 u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2633,(R (R Z5833 u109 109) u126 126),Z2633,Z2633⟩,⟨Z3339,(R Z6945 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z743,(R Z4594 u112 112),Z743,Z743⟩,⟨(R u91 Z1597 91),(R Z5388 u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2737 117),Z6066,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3593,(R Z7128 u30 30),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7185 u47 47),(R u1 Z18 1)⟩,⟨(R u32 Z778 32),(R (R Z4623 u109 109) u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1703 65),(R Z5410 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2761 53),Z6162,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3860,Z7436,(R u1 Z192 1)⟩,⟨(R u53 Z1043 53),Z4934,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5660 u102 102) u103 103),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2935 121),(R Z6509 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4197,(R (R Z7631 u47 47) u64 64),(R u65 Z431 65)⟩,⟨Z1215,Z5044,Z1215,Z1215⟩,⟨(R u106 Z2282 106),(R (R Z5750 u103 103) u126 126),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3102,(R Z6783 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z680 78),(R Z4414 u126 126),(R (R Z7786 u40 40) u64 64),(R u78 Z680 78)⟩,⟨(R u32 Z1412 32),(R Z5297 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2673,Z5856,Z2673,Z2673⟩,⟨Z3417,(R Z7008 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7247 u64 64),Z35⟩,⟨(R Z890 u22 22),(R Z4662 u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1793,(R (R Z5530 u102 102) u126 126),Z1793,Z1793⟩,⟨(R u117 Z2834 117),(R Z6292 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3882,(R Z7460 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1116 86),Z4970,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u57 Z2953 57),Z6570,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4238,(R Z7661 u40 40),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5199,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5802,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6850 u40 40),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4502 u102 102),(R (R Z7842 u40 40) u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1476,(R Z5332 u109 109),Z1476,Z1476⟩,⟨Z2698,Z5954,Z2698,Z2698⟩,⟨Z3472,Z7066,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,(R Z7306 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z954 91),Z4692,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),Z5558,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2896,Z6354,Z2896,Z2896⟩⟩,⟨⟨Z334,Z4058,(R Z7511 u64 64),Z334⟩,⟨Z1137,(R Z5001 u102 102),Z1137,Z1137⟩,⟨(R Z2212 u47 47),(R (R Z5705 u102 102) u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3027 121),(R Z6650 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4284 u109 109),(R Z7702 u47 47),(R u4 Z561 4)⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨Z2582,(R (R Z5820 u109 109) u112 112),Z2582,Z2582⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z6916 u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4538 u103 103),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1563 32),(R (R Z5365 u103 103) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2718,Z6022,Z2718,Z2718⟩,⟨Z3543,Z7107,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R Z7401 u30 30),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R Z4722 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5576,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u57 Z2916 57),Z6442,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4098,Z7576,(R u68 Z379 68)⟩,⟨Z1176,(R Z5027 u126 126),Z1176,Z1176⟩,⟨Z2238,(R (R Z5731 u103 103) u109 109),Z2238,Z2238⟩,⟨Z3083,(R (R Z6705 u47 47) u64 64),Z3083,Z3083⟩⟩,⟨⟨Z611,(R Z4376 u102 102),(R Z7739 u30 30),Z611⟩,⟨(R u91 Z1381 91),(R Z5278 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2646,(R (R Z5837 u109 109) u126 126),Z2646,Z2646⟩,⟨Z3353,(R Z6958 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z748,Z4600,Z748,Z748⟩,⟨(R u32 Z1611 32),(R Z5393 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2741 117),(R Z6078 u40 40),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3613,(R Z7135 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7193,(R u65 Z23 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4636 u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1724,Z5414,Z1724,Z1724⟩,⟨Z2806,Z6186,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),Z3864,(R Z7443 u64 64),(R u65 Z208 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4940 u102 102),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u57 Z2097 57),(R (R Z5673 u102 102) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),Z6526,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4206 u102 102),Z7641,(R Z464 u42 42)⟩,⟨(R Z1233 u96 96),Z5048,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5790 u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6800 u40 40),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4420,(R Z7797 u40 40),(R u78 Z684 78)⟩,⟨(R u91 Z1423 91),Z5302,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2678,(R Z5860 u126 126),Z2678,Z2678⟩,⟨Z3424,(R (R Z7024 u40 40) u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R Z7259 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z901 86),(R (R Z4667 u112 112) u126 126),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,(R (R Z5535 u103 103) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2847 117),Z6306,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z291,Z3886,(R (R Z7476 u40 40) u47 47),Z291⟩,⟨(R u86 Z1123 86),Z4974,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z2976 121),(R Z6600 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4245 u126 126),(R (R Z7675 u40 40) u47 47),(R u91 Z529 91)⟩,⟨Z1296,Z5205,Z1296,Z1296⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5808,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3237 u47 47),(R (R Z6873 u40 40) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z705,(R (R Z4507 u102 102) u126 126),Z705,Z705⟩,⟨Z1498,Z5337,Z1498,Z1498⟩,⟨Z2703,Z5970,Z2703,Z2703⟩,⟨Z3493,(R Z7076 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3784,(R Z7342 u64 64),(R u4 Z150 4)⟩,⟨Z966,(R Z4702 u126 126),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5562 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2901,(R Z6377 u40 40),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R Z4074 u102 102),(R (R Z7525 u30 30) u40 40),(R u4 Z345 4)⟩,⟨Z1151,(R Z5006 u103 103),Z1151,Z1151⟩,⟨Z2220,(R (R Z5718 u103 103) u112 112),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R (R Z6661 u40 40) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4294,(R Z7712 u40 40),(R u68 Z574 68)⟩,⟨Z1338,(R (R Z5251 u102 102) u112 112),Z1338,Z1338⟩,⟨Z2602,(R Z5825 u109 109),Z2602,Z2602⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z6931 u64 64),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z735,(R (R Z4546 u103 103) u126 126),Z735,Z735⟩,⟨Z1573,(R (R Z5371 u103 103) u126 126),Z1573,Z1573⟩,⟨(R u53 Z2725 53),Z6034,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3563,(R Z7112 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,Z7416,(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R Z4730 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5580,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2920 57),(R Z6456 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4108,Z7586,(R u1 Z392 1)⟩,⟨Z1180,(R Z5031 u109 109),Z1180,Z1180⟩,⟨Z2242,(R (R (R Z5736 u103 103) u112 112) u126 126),Z2242,Z2242⟩,⟨Z3088,(R Z6712 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z619,Z4388,(R (R Z7753 u30 30) u64 64),Z619⟩,⟨(R u91 Z1387 91),Z5282,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2660,(R Z5842 u112 112),Z2660,Z2660⟩,⟨Z3372,(R Z6972 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z752,Z4606,Z752,Z752⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5397 u112 112),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u117 Z2745 117),(R Z6098 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3617,(R Z7144 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7161 u40 40),(R u1 Z9 1)⟩,⟨Z757,Z4612,Z757,Z757⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5403,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2752 117),(R Z6130 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3835,(R Z7424 u30 30),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R Z4926 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5586 u126 126),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2928 57),(R Z6470 u40 40),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u126 126),(R Z7606 u40 40),(R u65 Z418 65)⟩,⟨(R u32 Z1191 32),(R Z5036 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2266 u42 42),(R Z5743 u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3095,Z6740,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z628 78),Z4398,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),(R Z5287 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2666,(R (R Z5848 u112 112) u126 126),Z2666,Z2666⟩,⟨Z3380,(R Z6986 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7226 u64 64),(R u65 Z28 65)⟩,⟨Z859,(R Z4645 u109 109),Z859,Z859⟩,⟨(R Z1761 u102 102),(R Z5523 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2817 53),(R Z6222 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R Z7451 u30 30),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),Z4946,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5678 u102 102) u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),(R Z6538 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4219,(R Z7647 u30 30),(R u106 Z476 106)⟩,⟨(R u57 Z1253 57),Z5053,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2446,(R Z5795 u109 109),Z2446,Z2446⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6831,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4479 u102 102),(R (R Z7816 u47 47) u64 64),(R u78 Z689 78)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨Z2684,(R Z5866 u126 126),Z2684,Z2684⟩,⟨Z3443,(R (R Z7035 u47 47) u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7282 u40 40) u64 64),Z88⟩,⟨(R Z938 u27 27),Z4678,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5541 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6322,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z315,Z3939,(R Z7486 u47 47),Z315⟩,⟨(R u86 Z1128 86),(R (R Z4991 u102 102) u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5697 u102 102),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 Z3000 57),Z6622,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4258,(R Z7687 u64 64),Z546⟩,⟨(R Z1313 u30 30),(R Z5227 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5813,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3257,(R Z6898 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z711,(R Z4520 u103 103),Z711,Z711⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5356 u102 102) u112 112),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2709,(R Z5990 u30 30),Z2709,Z2709⟩,⟨Z3503,Z7084,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3795,(R Z7364 u40 40),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z4712,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R Z5567 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2906,(R Z6400 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z366 68),(R Z4089 u109 109),(R Z7545 u64 64),(R u68 Z366 68)⟩,⟨Z1161,(R Z5011 u103 103),Z1161,Z1161⟩,⟨Z2228,(R (R Z5723 u103 103) u126 126),Z2228,Z2228⟩,⟨Z3052,(R (R Z6670 u40 40) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),(R Z4306 u126 126),(R (R Z7722 u40 40) u64 64),(R u68 Z586 68)⟩,⟨(R u91 Z1370 91),(R (R Z5261 u103 103) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2611,(R (R Z5830 u109 109) u126 126),Z2611,Z2611⟩,⟨Z3325,Z6939,Z3325,Z3325⟩⟩,⟨⟨Z740,(R Z4552 u103 103),Z740,Z740⟩,⟨Z1594,Z5385,Z1594,Z1594⟩,⟨(R u53 Z2732 53),Z6050,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3586,(R Z7122 u40 40),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7172 u64 64),(R u1 Z13 1)⟩,⟨Z767,Z4618,Z767,Z767⟩,⟨(R u65 Z1692 65),Z5407,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2756 53),(R Z6145 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R Z7433 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z4931,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5657 u102 102) u103 103),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2932 121),(R Z6494 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4120,(R Z7621 u40 40),(R u65 Z427 65)⟩,⟨(R u86 Z1209 86),(R (R Z5040 u112 112) u126 126),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2272 106),(R Z5747 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3099,(R Z6758 u40 40),Z3099,Z3099⟩⟩,⟨⟨Z639,Z4410,(R Z7781 u64 64),Z639⟩,⟨(R u32 Z1406 32),(R Z5291 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2670,(R (R Z5852 u112 112) u126 126),Z2670,Z2670⟩,⟨Z3412,(R Z6992 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7240,(R u65 Z32 65)⟩,⟨(R Z885 u22 22),(R Z4650 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1776,(R Z5527 u102 102),Z1776,Z1776⟩,⟨(R u53 Z2821 53),Z6262,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3879,Z7456,(R Z250 u14 14)⟩,⟨(R u86 Z1113 86),Z4951,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u106 Z2164 106),(R (R Z5682 u102 102) u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),(R Z6562 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4230,(R Z7654 u40 40),Z493⟩,⟨(R u121 Z1271 121),Z5194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R Z5799 u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6839 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4496 u102 102),(R (R Z7834 u40 40) u47 47),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1471 u30 30),(R Z5328 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2693,Z5870,Z2693,Z2693⟩,⟨Z3465,(R Z7052 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,Z7298,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z948 91),(R Z4686 u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),Z5555,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2892,(R Z6346 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z330 u103 103),Z4055,Z7501,(R Z330 u103 103)⟩,⟨Z1132,(R Z4998 u102 102),Z1132,Z1132⟩,⟨Z2189,(R Z5702 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6634,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4278,(R (R Z7696 u30 30) u64 64),(R u4 Z555 4)⟩,⟨Z1326,Z5231,Z1326,Z1326⟩,⟨Z2579,(R (R Z5817 u109 109) u112 112),Z2579,Z2579⟩,⟨Z3261,Z6908,Z3261,Z3261⟩⟩,⟨⟨Z719,(R Z4530 u103 103),Z719,Z719⟩,⟨(R u32 Z1557 32),(R (R Z5361 u102 102) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2715,(R Z6006 u40 40),Z2715,Z2715⟩,⟨Z3539,(R Z7094 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R (R Z7387 u40 40) u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z4718,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z5571 u112 112),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2910,Z6422,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z373 68),(R Z4093 u112 112),(R Z7566 u64 64),(R u68 Z373 68)⟩,⟨Z1169,Z5024,Z1169,Z1169⟩,⟨Z2235,(R (R Z5728 u103 103) u109 109),Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R Z6686 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4373 u102 102),(R (R Z7735 u30 30) u40 40),(R u68 Z592 68)⟩,⟨(R u91 Z1375 91),(R (R Z5266 u103 103) u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2634,(R Z5834 u109 109),Z2634,Z2634⟩,⟨Z3341,Z6948,Z3341,Z3341⟩⟩,⟨⟨Z744,(R Z4596 u112 112),Z744,Z744⟩,⟨(R u91 Z1598 91),(R (R Z5390 u109 109) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 Z2738 117),Z6070,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3594,(R Z7129 u30 30),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7187 u64 64),(R u65 Z20 65)⟩,⟨(R Z780 u14 14),(R (R Z4624 u109 109) u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,Z5411,Z1706,Z1706⟩,⟨(R u117 Z2780 117),(R Z6166 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R Z7438 u40 40),(R u65 Z202 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4935 u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R (R Z5661 u102 102) u103 103) u126 126),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2936 121),(R Z6510 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4198,(R Z7633 u30 30),Z436⟩,⟨Z1218,(R Z5045 u126 126),Z1218,Z1218⟩,⟨(R u106 Z2284 106),(R Z5751 u103 103),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3103,Z6784,Z3103,Z3103⟩⟩,⟨⟨(R u78 Z681 78),(R Z4415 u126 126),(R Z7790 u64 64),(R u78 Z681 78)⟩,⟨(R u32 Z1413 32),Z5298,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2674,Z5857,Z2674,Z2674⟩,⟨Z3418,(R Z7010 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7248 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z895 86),(R Z4664 u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1805,(R Z5531 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2836 117),Z6294,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3883,(R Z7462 u40 40),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1117 86),(R Z4971 u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u106 Z2171 106),(R (R Z5686 u102 102) u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2955 57),(R Z6577 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4242,(R Z7666 u64 64),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),(R Z5200 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z5804,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6855 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4504 u102 102),(R (R Z7847 u47 47) u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1495,(R Z5333 u112 112),Z1495,Z1495⟩,⟨Z2699,Z5958,Z2699,Z2699⟩,⟨Z3488,(R Z7067 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R Z7314 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,Z4694,Z956,Z956⟩,⟨(R u68 Z1854 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2898,Z6358,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z335 4),Z4060,(R Z7516 u40 40),(R u4 Z335 4)⟩,⟨Z1141,(R Z5003 u103 103),Z1141,Z1141⟩,⟨(R Z2215 u47 47),(R Z5706 u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3028 121),(R Z6652 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4286 u112 112),(R Z7704 u64 64),(R u4 Z563 4)⟩,⟨Z1335,(R (R Z5247 u102 102) u103 103),Z1335,Z1335⟩,⟨Z2585,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2585,Z2585⟩,⟨(R (R Z3312 u96 96) u126 126),Z6917,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z732,(R Z4540 u103 103),Z732,Z732⟩,⟨Z1567,(R (R Z5366 u103 103) u112 112),Z1567,Z1567⟩,⟨(R u53 Z2721 53),(R Z6026 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3547,(R Z7108 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,(R Z7405 u40 40),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R Z4724 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1947 u40 40),Z5577,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2917 57),(R Z6446 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,Z4100,(R Z7577 u64 64),Z384⟩,⟨Z1177,Z5028,Z1177,Z1177⟩,⟨Z2239,(R (R Z5733 u103 103) u112 112),Z2239,Z2239⟩,⟨Z3084,(R (R Z6706 u47 47) u64 64),Z3084,Z3084⟩⟩,⟨⟨Z612,(R Z4380 u103 103),(R (R Z7740 u30 30) u64 64),Z612⟩,⟨(R u91 Z1384 91),Z5279,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2649,(R Z5839 u112 112),Z2649,Z2649⟩,⟨Z3355,(R Z6961 u30 30),Z3355,Z3355⟩⟩,⟨⟨Z749,Z4602,Z749,Z749⟩,⟨(R u32 Z1612 32),(R Z5394 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2742 117),Z6082,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3614,(R (R Z7136 u30 30) u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7196 u40 40),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4641 u109 109) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R Z5415 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2807 53),Z6202,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R Z7444 u30 30),(R u65 Z212 65)⟩,⟨(R u117 Z1062 117),(R Z4941 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2100 57),(R Z5674 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R Z6530 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4210 u103 103),(R Z7642 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1235,(R Z5049 u126 126),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5791 u109 109),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4470 u102 102) u103 103),(R Z7800 u47 47),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1424 91),Z5303,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2679,Z5861,Z2679,Z2679⟩,⟨Z3425,(R Z7025 u40 40),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R Z7264 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z903 86),(R (R Z4668 u112 112) u126 126),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1816 u103 103),(R Z5537 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2859,(R Z6310 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z301,Z3898,(R Z7477 u40 40),Z301⟩,⟨(R u86 Z1124 86),Z4975,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u106 Z2176 106),(R (R Z5692 u102 102) u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6602,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4246 u126 126),(R Z7676 u40 40),(R u91 Z531 91)⟩,⟨Z1302,(R Z5206 u126 126),Z1302,Z1302⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5809 u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3243,(R (R Z6882 u47 47) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z706,(R (R Z4508 u102 102) u126 126),Z706,Z706⟩,⟨Z1499,(R Z5338 u126 126),Z1499,Z1499⟩,⟨Z2704,Z5974,Z2704,Z2704⟩,⟨Z3495,(R Z7079 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R Z7347 u40 40),(R u4 Z152 4)⟩,⟨Z970,(R Z4704 u126 126),Z970,Z970⟩,⟨(R u68 Z1862 68),(R Z5563 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2902,(R Z6378 u40 40),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z346 4),(R Z4077 u103 103),(R (R Z7528 u30 30) u47 47),(R u4 Z346 4)⟩,⟨Z1153,(R Z5007 u103 103),Z1153,Z1153⟩,⟨Z2221,(R Z5719 u103 103),Z2221,Z2221⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6662 u40 40) u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4296,Z7713,(R u68 Z577 68)⟩,⟨Z1339,(R (R Z5256 u102 102) u126 126),Z1339,Z1339⟩,⟨Z2607,(R (R Z5826 u109 109) u126 126),Z2607,Z2607⟩,⟨Z3317,Z6932,Z3317,Z3317⟩⟩,⟨⟨Z736,(R (R Z4547 u103 103) u126 126),Z736,Z736⟩,⟨(R u91 Z1590 91),(R Z5372 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2726 53),Z6038,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3564,(R Z7117 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R Z7417 u40 40),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R Z4732 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1990,Z5581,Z1990,Z1990⟩,⟨(R u57 Z2921 57),Z6458,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4112,(R Z7587 u64 64),(R u1 Z398 1)⟩,⟨Z1181,(R Z5032 u109 109),Z1181,Z1181⟩,⟨Z2248,(R (R Z5737 u103 103) u112 112),Z2248,Z2248⟩,⟨Z3089,Z6717,Z3089,Z3089⟩⟩,⟨⟨(R Z620 u14 14),(R Z4392 u109 109),(R (R (R Z7756 u30 30) u40 40) u47 47),(R Z620 u14 14)⟩,⟨(R u91 Z1388 91),(R Z5283 u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2661,(R Z5844 u112 112),Z2661,Z2661⟩,⟨Z3373,(R Z6976 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z753,Z4607,Z753,Z753⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5399 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2747 117),(R Z6100 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3619,(R Z7146 u40 40),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R (R Z7162 u40 40) u64 64),(R u1 Z10 1)⟩,⟨Z758,(R Z4614 u126 126),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,Z6134,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),Z3837,(R Z7428 u40 40),(R u68 Z173 68)⟩,⟨Z1018,Z4928,Z1018,Z1018⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5654 u102 102) u103 103),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2929 57),Z6486,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4117,(R Z7611 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1200 32),(R Z5037 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2268 u42 42),(R Z5744 u103 103),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3096,(R Z6742 u40 40),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z631 78),Z4402,(R (R Z7768 u30 30) u64 64),(R u78 Z631 78)⟩,⟨(R u91 Z1393 91),(R Z5288 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2667,(R Z5849 u112 112),Z2667,Z2667⟩,⟨Z3384,(R Z6989 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7228 u30 30),(R u65 Z29 65)⟩,⟨Z864,(R Z4646 u109 109),Z864,Z864⟩,⟨Z1765,(R (R Z5524 u102 102) u109 109),Z1765,Z1765⟩,⟨(R u53 Z2818 53),Z6226,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,Z3876,(R (R Z7452 u30 30) u64 64),Z225⟩,⟨(R u86 Z1103 86),Z4948,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2123 121),(R Z5679 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R (R Z6546 u30 30) u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4220,(R (R Z7649 u30 30) u47 47),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5054 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R Z5796 u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6833 u40 40),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4480 u102 102),(R (R Z7820 u40 40) u47 47),(R u78 Z690 78)⟩,⟨Z1461,(R Z5310 u126 126),Z1461,Z1461⟩,⟨Z2690,Z5867,Z2690,Z2690⟩,⟨Z3445,(R Z7036 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R (R Z7291 u47 47) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,Z4682,Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5551 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6326 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z321,(R Z3967 u126 126),(R (R Z7487 u47 47) u64 64),Z321⟩,⟨Z1129,(R Z4993 u102 102),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5698 u102 102),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u57 Z3001 57),(R Z6626 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4266 u102 102),(R Z7688 u30 30),(R u4 Z548 4)⟩,⟨(R Z1314 u30 30),(R Z5228 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2560,(R Z5814 u126 126),Z2560,Z2560⟩,⟨Z3258,(R Z6900 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z713,(R (R Z4522 u103 103) u109 109),Z713,Z713⟩,⟨Z1553,(R Z5357 u102 102),Z1553,Z1553⟩,⟨Z2710,Z5994,Z2710,Z2710⟩,⟨Z3505,(R Z7085 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R Z7369 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R Z4714 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1877 53),(R Z5568 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2907,Z6402,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z367 68),(R Z4090 u109 109),(R (R Z7554 u40 40) u47 47),(R u68 Z367 68)⟩,⟨Z1162,(R Z5021 u109 109),Z1162,Z1162⟩,⟨Z2230,(R Z5724 u103 103),Z2230,Z2230⟩,⟨Z3072,(R (R Z6671 u40 40) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),(R Z4308 u126 126),Z7725,(R u68 Z587 68)⟩,⟨(R u91 Z1372 91),(R Z5263 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2613,(R Z5831 u109 109),Z2613,Z2613⟩,⟨Z3331,(R Z6940 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z741,(R Z4590 u109 109),Z741,Z741⟩,⟨Z1595,Z5386,Z1595,Z1595⟩,⟨(R u53 Z2735 53),Z6054,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z7173,(R u1 Z15 1)⟩,⟨(R u32 Z768 32),Z4620,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1698 65),Z5408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2758 53),(R Z6146 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R Z7434 u30 30),(R u1 Z180 1)⟩,⟨(R u53 Z1039 53),Z4932,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5658 u102 102) u103 103),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2933 121),Z6502,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R (R Z7622 u40 40) u64 64),(R u65 Z428 65)⟩,⟨(R u86 Z1211 86),(R Z5041 u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2276,(R (R Z5748 u103 103) u126 126),Z2276,Z2276⟩,⟨Z3100,(R Z6763 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z651 u109 109),Z4412,(R Z7782 u40 40),(R Z651 u109 109)⟩,⟨(R u32 Z1407 32),(R Z5295 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2671,Z5854,Z2671,Z2671⟩,⟨Z3413,(R (R Z7000 u30 30) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7242 u40 40),(R u65 Z33 65)⟩,⟨(R Z887 u22 22),(R Z4652 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1782,(R Z5528 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2822 53),(R Z6270 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3880,(R Z7458 u47 47),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1114 86),(R Z4967 u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2166 106),(R (R Z5683 u102 102) u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2950 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4234,(R Z7657 u47 47),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5196 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2452 u103 103) u112 112),(R (R Z5800 u112 112) u126 126),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6842 u30 30) u40 40),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4498 u102 102),(R (R Z7836 u40 40) u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1472 u30 30),(R Z5329 u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2694,(R Z5871 u126 126),Z2694,Z2694⟩,⟨Z3470,Z7060,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R Z7301 u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R Z4688 u126 126),Z950,Z950⟩,⟨(R u68 Z1848 68),Z5556,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2894,(R Z6348 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z332 u103 103),Z4056,(R Z7502 u30 30),(R Z332 u103 103)⟩,⟨Z1134,(R Z4999 u102 102),Z1134,Z1134⟩,⟨Z2198,(R (R Z5703 u102 102) u126 126),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z6642 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4280,Z7697,(R u4 Z557 4)⟩,⟨Z1328,Z5232,Z1328,Z1328⟩,⟨Z2580,(R (R Z5818 u109 109) u112 112),Z2580,Z2580⟩,⟨Z3263,(R Z6911 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z722,(R Z4532 u103 103),Z722,Z722⟩,⟨(R u32 Z1561 32),(R Z5362 u102 102),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2716,Z6010,Z2716,Z2716⟩,⟨Z3540,(R Z7101 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R (R Z7396 u47 47) u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z4719,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨Z2911,(R Z6425 u40 40),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z377 68),(R Z4095 u112 112),Z7567,(R u68 Z377 68)⟩,⟨Z1174,Z5025,Z1174,Z1174⟩,⟨Z2236,(R (R Z5729 u103 103) u109 109),Z2236,Z2236⟩,⟨(R Z3077 u64 64),(R Z6688 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z595,(R Z4374 u102 102),(R Z7736 u30 30),Z595⟩,⟨(R u91 Z1377 91),(R Z5267 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2635,(R (R Z5835 u109 109) u126 126),Z2635,Z2635⟩,⟨Z3351,(R Z6953 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z746,Z4598,Z746,Z746⟩,⟨Z1599,(R Z5391 u109 109),Z1599,Z1599⟩,⟨(R u117 Z2739 117),Z6074,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3595,(R (R Z7131 u30 30) u40 40),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7191,(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R Z4632 u109 109),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6168 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R Z7441 u47 47),(R u65 Z206 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4936,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2083,(R (R Z5662 u102 102) u103 103),Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6514,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4199,(R Z7637 u40 40),Z440⟩,⟨(R u86 Z1221 86),Z5046,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2293 u112 112),(R (R Z5752 u103 103) u126 126),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3104,(R Z6787 u40 40),Z3104,Z3104⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4416 u126 126),(R (R Z7795 u47 47) u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1418 u27 27),Z5299,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2675,(R Z5858 u126 126),Z2675,Z2675⟩,⟨Z3420,(R Z7015 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R (R Z7251 u30 30) u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z897 86),(R (R Z4665 u112 112) u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1813 u103 103),(R Z5533 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2843 117),Z6298,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z3884,(R Z7468 u40 40),Z281⟩,⟨(R u86 Z1118 86),(R Z4972 u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5689 u102 102) u112 112),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2974 121),(R Z6592 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4243,(R Z7667 u40 40),(R Z519 u27 27)⟩,⟨Z1288,(R Z5201 u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z5805 u126 126),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6857 u40 40),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4505 u102 102) u126 126),(R Z7848 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1496,Z5334,Z1496,Z1496⟩,⟨Z2700,Z5962,Z2700,Z2700⟩,⟨Z3489,(R Z7072 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R Z7333 u30 30),(R u4 Z145 4)⟩,⟨(R u91 Z958 91),Z4696,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R Z5560 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2899,(R Z6362 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z339 4),Z4066,Z7520,(R u4 Z339 4)⟩,⟨Z1143,(R (R Z5004 u103 103) u109 109),Z1143,Z1143⟩,⟨Z2216,(R (R Z5707 u102 102) u126 126),Z2216,Z2216⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6653 u40 40),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4290,(R Z7706 u40 40),(R u4 Z564 4)⟩,⟨Z1336,(R Z5249 u102 102),Z1336,Z1336⟩,⟨Z2599,(R (R Z5822 u109 109) u112 112),Z2599,Z2599⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z6923,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z733,(R Z4544 u103 103),Z733,Z733⟩,⟨Z1568,(R Z5369 u103 103),Z1568,Z1568⟩,⟨(R u53 Z2722 53),(R Z6028 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3548,Z7109,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,(R Z7410 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),Z4726,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5578,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2918 57),(R Z6448 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4104,Z7583,Z387⟩,⟨Z1178,(R (R Z5029 u109 109) u112 112),Z1178,Z1178⟩,⟨Z2240,(R (R Z5734 u103 103) u112 112),Z2240,Z2240⟩,⟨Z3085,(R (R Z6708 u47 47) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z615,Z4385,(R (R Z7742 u30 30) u40 40),Z615⟩,⟨(R u91 Z1385 91),Z5280,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2658,(R Z5840 u112 112),Z2658,Z2658⟩,⟨Z3357,(R Z6965 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z750,Z4604,Z750,Z750⟩,⟨(R u32 Z1614 32),(R (R Z5395 u109 109) u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2743 117),(R Z6090 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3615,Z7137,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R Z7199 u47 47),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4642 u109 109) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),Z5416,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2808 53),Z6206,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R Z7446 u30 30),(R u65 Z213 65)⟩,⟨(R u117 Z1064 117),Z4943,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2102 57),(R Z5675 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z6532 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4212 u103 103),(R Z7643 u30 30),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),Z5050,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5792 u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4472 u102 102) u103 103),(R (R Z7805 u40 40) u47 47),(R u78 Z686 78)⟩,⟨(R u91 Z1429 91),(R Z5305 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2680,(R Z5862 u126 126),Z2680,Z2680⟩,⟨Z3427,(R (R Z7026 u40 40) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R Z7272 u40 40),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z908 86),(R Z4672 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1817 u103 103),(R Z5538 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6312 u30 30),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z302,Z3910,(R (R Z7478 u40 40) u64 64),Z302⟩,⟨(R u86 Z1125 86),Z4976,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u106 Z2177 106),(R Z5694 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2981 121),(R Z6606 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4248 u126 126),(R (R Z7677 u40 40) u64 64),(R u91 Z535 91)⟩,⟨(R Z1310 u30 30),(R Z5223 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5810,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3244,(R Z6883 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z707,(R Z4510 u102 102),Z707,Z707⟩,⟨(R u86 Z1531 86),(R (R Z5352 u102 102) u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2705,Z5978,Z2705,Z2705⟩,⟨Z3498,Z7080,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R Z7353 u30 30),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),Z4706,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2903,(R Z6379 u40 40),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),(R Z4079 u103 103),(R (R Z7530 u30 30) u64 64),(R u4 Z351 4)⟩,⟨Z1155,(R Z5008 u103 103),Z1155,Z1155⟩,⟨Z2222,(R Z5720 u103 103),Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R (R Z6664 u40 40) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4298,(R Z7717 u64 64),(R u68 Z580 68)⟩,⟨Z1340,(R Z5257 u102 102),Z1340,Z1340⟩,⟨Z2608,(R Z5827 u109 109),Z2608,Z2608⟩,⟨Z3319,Z6935,Z3319,Z3319⟩⟩,⟨⟨Z737,(R (R Z4548 u103 103) u126 126),Z737,Z737⟩,⟨(R u91 Z1591 91),(R Z5382 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2728 53),Z6042,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3566,(R Z7118 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3831,(R Z7420 u47 47),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),Z4921,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5582 u126 126),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2922 57),Z6462,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4113 u126 126),(R Z7588 u30 30),(R u1 Z401 1)⟩,⟨Z1182,(R Z5033 u109 109),Z1182,Z1182⟩,⟨Z2259,(R Z5740 u103 103),Z2259,Z2259⟩,⟨Z3090,(R Z6725 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R Z621 u14 14),(R Z4394 u112 112),(R (R Z7757 u30 30) u40 40),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),Z5284,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2662,(R (R Z5845 u112 112) u126 126),Z2662,Z2662⟩,⟨Z3375,(R Z6981 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z754,Z4608,Z754,Z754⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5400 u112 112),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 Z2748 117),Z6102,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3620,(R Z7151 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7166 u64 64),(R u1 Z11 1)⟩,⟨(R u32 Z764 32),(R Z4615 u126 126),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u1 Z1674 1),Z5405,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2754 53),Z6138,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3840,(R Z7431 u47 47),(R u68 Z174 68)⟩,⟨Z1023,(R Z4929 u109 109),Z1023,Z1023⟩,⟨(R Z2003 u47 47),(R (R (R Z5655 u102 102) u103 103) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2930 121),(R Z6490 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4118,(R Z7617 u64 64),(R u65 Z422 65)⟩,⟨(R u32 Z1202 32),(R Z5038 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2270 106),(R (R Z5745 u103 103) u126 126),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3097,Z6746,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z633 78),Z4404,(R Z7770 u40 40),(R u78 Z633 78)⟩,⟨Z1394,(R Z5289 u109 109),Z1394,Z1394⟩,⟨Z2668,(R (R Z5850 u112 112) u126 126),Z2668,Z2668⟩,⟨Z3385,Z6990,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7232 u40 40),(R u65 Z30 65)⟩,⟨Z873,(R Z4647 u109 109),Z873,Z873⟩,⟨Z1771,(R (R Z5525 u102 102) u112 112),Z1771,Z1771⟩,⟨(R u53 Z2819 53),(R Z6232 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z3877,Z7453,Z228⟩,⟨(R u86 Z1104 86),Z4949,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u121 Z2125 121),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z6550 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4224 u109 109),(R Z7650 u30 30),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1268 121),Z5055,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),(R Z5797 u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6837,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4482 u102 102) u109 109),(R (R Z7822 u40 40) u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1469 u30 30),Z5311,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2691,(R Z5868 u126 126),Z2691,Z2691⟩,⟨Z3446,Z7038,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R Z7292 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),Z4683,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),(R Z5552 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2890,Z6330,Z2890,Z2890⟩⟩,⟨⟨Z328,Z4053,(R Z7488 u64 64),Z328⟩,⟨Z1130,(R (R Z4994 u102 102) u109 109),Z1130,Z1130⟩,⟨(R u106 Z2182 106),(R (R Z5700 u102 102) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),(R Z6628 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4270 u103 103),(R (R Z7691 u30 30) u40 40),(R u4 Z551 4)⟩,⟨Z1316,Z5229,Z1316,Z1316⟩,⟨Z2573,Z5815,Z2573,Z2573⟩,⟨Z3259,Z6901,Z3259,Z3259⟩⟩,⟨⟨Z716,(R (R Z4524 u103 103) u109 109),Z716,Z716⟩,⟨(R u32 Z1555 32),(R Z5359 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2713,Z5998,Z2713,Z2713⟩,⟨Z3536,Z7087,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R (R Z7385 u40 40) u47 47),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R Z4716 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5569 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2908,Z6406,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z371 68),(R Z4091 u109 109),(R Z7555 u40 40),(R u68 Z371 68)⟩,⟨Z1163,(R Z5022 u112 112),Z1163,Z1163⟩,⟨Z2232,(R (R (R Z5725 u103 103) u109 109) u112 112),Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R (R Z6672 u40 40) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,(R (R Z7731 u47 47) u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1373 91),(R Z5264 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2623,(R Z5832 u109 109),Z2623,Z2623⟩,⟨Z3337,(R Z6943 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z742,(R Z4592 u109 109),Z742,Z742⟩,⟨(R u91 Z1596 91),Z5387,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2736 53),Z6058,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3591,(R Z7127 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7179,(R u1 Z16 1)⟩,⟨(R u32 Z777 32),(R (R Z4621 u109 109) u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1700 65),Z5409,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2759 53),(R Z6158 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,Z7435,(R u1 Z186 1)⟩,⟨(R u53 Z1041 53),Z4933,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5659 u102 102) u103 103),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2934 121),Z6506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4192,(R Z7626 u64 64),(R u65 Z430 65)⟩,⟨(R u86 Z1212 86),Z5042,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2278,(R Z5749 u103 103),Z2278,Z2278⟩,⟨Z3101,Z6779,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z679 78),(R Z4413 u126 126),(R (R Z7784 u40 40) u47 47),(R u78 Z679 78)⟩,⟨Z1409,(R (R Z5296 u112 112) u126 126),Z1409,Z1409⟩,⟨Z2672,(R Z5855 u126 126),Z2672,Z2672⟩,⟨Z3415,(R Z7003 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7246,(R u65 Z34 65)⟩,⟨Z888,(R Z4656 u112 112),Z888,Z888⟩,⟨Z1789,(R Z5529 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2833 117),(R Z6290 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3881,Z7459,(R u86 Z257 86)⟩,⟨(R u86 Z1115 86),(R Z4968 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5684 u102 102) u109 109),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z2951 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,Z4236,(R Z7659 u64 64),Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5197 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R Z5801 u112 112),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3211,(R (R Z6847 u30 30) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z695 78),(R Z4500 u102 102),(R (R (R Z7841 u40 40) u47 47) u64 64),(R u78 Z695 78)⟩,⟨Z1473,Z5331,Z1473,Z1473⟩,⟨Z2697,(R Z5872 u126 126),Z2697,Z2697⟩,⟨Z3471,(R Z7062 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R Z7304 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z952 91),Z4690,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),(R Z5557 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2895,Z6350,Z2895,Z2895⟩⟩,⟨⟨(R Z333 u103 103),Z4057,Z7510,(R Z333 u103 103)⟩,⟨Z1135,(R (R Z5000 u102 102) u126 126),Z1135,Z1135⟩,⟨(R Z2210 u47 47),(R Z5704 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3026 121),Z6646,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4282 u109 109),(R Z7699 u40 40),(R u4 Z560 4)⟩,⟨Z1329,(R Z5233 u126 126),Z1329,Z1329⟩,⟨Z2581,(R (R Z5819 u109 109) u112 112),Z2581,Z2581⟩,⟨Z3295,(R Z6914 u47 47),Z3295,Z3295⟩⟩,⟨⟨(R Z729 u47 47),(R Z4536 u103 103),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1562 32),(R Z5364 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2717,(R Z6018 u47 47),Z2717,Z2717⟩,⟨Z3542,(R Z7106 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,Z7400,(R u68 Z162 68)⟩,⟨(R u4 Z990 4),Z4720,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5575 u126 126),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2914 57),(R Z6426 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4096 u112 112),(R Z7568 u30 30),(R u68 Z378 68)⟩,⟨Z1175,Z5026,Z1175,Z1175⟩,⟨Z2237,(R (R (R Z5730 u103 103) u109 109) u126 126),Z2237,Z2237⟩,⟨(R Z3078 u64 64),(R Z6702 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z599,(R Z4375 u102 102),(R (R Z7738 u30 30) u47 47),Z599⟩,⟨(R u91 Z1379 91),(R Z5277 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2639,(R Z5836 u109 109),Z2639,Z2639⟩,⟨Z3352,(R Z6956 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4599,Z747,Z747⟩,⟨(R Z1603 u96 96),(R Z5392 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2740 117),(R Z6077 u40 40),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3596,(R (R Z7134 u30 30) u47 47),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7192 u30 30),(R u65 Z22 65)⟩,⟨(R u78 Z786 78),(R Z4634 u109 109),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1718,(R Z5413 u126 126),Z1718,Z1718⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6174,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3863,Z7442,(R u65 Z207 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4938,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u57 Z2095 57),(R (R Z5672 u102 102) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6522 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4200,(R Z7640 u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1224 86),Z5047,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2313,(R (R Z5789 u109 109) u112 112),Z2313,Z2313⟩,⟨Z3105,(R Z6792 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z683 78),Z4418,(R Z7796 u64 64),(R u78 Z683 78)⟩,⟨(R u91 Z1422 91),(R Z5301 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2677,Z5859,Z2677,Z2677⟩,⟨Z3422,(R Z7021 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R (R Z7256 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,(R (R Z4666 u112 112) u126 126),Z899,Z899⟩,⟨(R Z1814 u103 103),(R (R Z5534 u103 103) u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2845 117),Z6302,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z290,Z3885,(R Z7473 u64 64),Z290⟩,⟨(R u86 Z1119 86),Z4973,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z5690 u102 102) u112 112),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6598 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4244,(R Z7672 u64 64),(R u91 Z525 91)⟩,⟨Z1290,Z5203,Z1290,Z1290⟩,⟨Z2507,Z5806,Z2507,Z2507⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6872 u40 40),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4506 u102 102) u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,Z5335,Z1497,Z1497⟩,⟨Z2701,Z5966,Z2701,Z2701⟩,⟨Z3491,Z7074,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3780,(R Z7337 u40 40),(R u4 Z146 4)⟩,⟨(R u91 Z961 91),Z4700,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),(R Z5561 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2900,Z6370,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z340 4),Z4068,(R Z7522 u30 30),(R u4 Z340 4)⟩,⟨Z1146,(R (R Z5005 u103 103) u112 112),Z1146,Z1146⟩,⟨Z2219,(R (R Z5717 u103 103) u109 109),Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z6654 u40 40),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4291,Z7710,(R u4 Z566 4)⟩,⟨Z1337,(R (R Z5250 u102 102) u109 109),Z1337,Z1337⟩,⟨Z2601,(R Z5824 u109 109),Z2601,Z2601⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z6929 u47 47),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z734,(R (R Z4545 u103 103) u126 126),Z734,Z734⟩,⟨Z1569,(R Z5370 u103 103),Z1569,Z1569⟩,⟨(R u53 Z2724 53),Z6030,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3550,Z7110,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3828,(R Z7413 u30 30),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),Z4727,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R Z5579 u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2919 57),(R Z6454 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4106,(R Z7585 u47 47),(R u1 Z389 1)⟩,⟨Z1179,(R Z5030 u109 109),Z1179,Z1179⟩,⟨Z2241,(R (R Z5735 u103 103) u112 112),Z2241,Z2241⟩,⟨Z3087,(R Z6710 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z618,Z4387,(R (R Z7747 u30 30) u64 64),Z618⟩,⟨(R u91 Z1386 91),Z5281,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2659,(R (R Z5841 u112 112) u126 126),Z2659,Z2659⟩,⟨Z3359,(R Z6970 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z751,Z4605,Z751,Z751⟩,⟨(R u32 Z1623 32),(R Z5396 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2744 117),Z6094,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3616,(R Z7139 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7201 u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z4643 u109 109) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),(R Z5417 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2809 53),(R Z6210 u40 40),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R Z7448 u30 30),(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z4944 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5676 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),(R Z6534 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4217,(R Z7645 u30 30),(R u78 Z472 78)⟩,⟨(R u57 Z1244 57),Z5051,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u46 46),(R Z5793 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6823 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4477 u102 102),(R Z7806 u40 40),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1430 91),Z5307,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2681,(R Z5864 u126 126),Z2681,Z2681⟩,⟨Z3430,(R Z7028 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7277 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,Z4674,Z914,Z914⟩,⟨Z1818,(R Z5539 u103 103),Z1818,Z1818⟩,⟨(R Z2881 u64 64),Z6318,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z303,Z3911,(R Z7480 u47 47),Z303⟩,⟨(R u86 Z1126 86),(R Z4977 u126 126),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 Z2178 106),(R Z5695 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6610,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4250,(R Z7681 u64 64),(R u91 Z538 91)⟩,⟨(R Z1311 u30 30),(R Z5224 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5811,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3245,Z6886,Z3245,Z3245⟩⟩,⟨⟨Z708,(R Z4512 u102 102),Z708,Z708⟩,⟨(R u78 Z1532 78),(R Z5354 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2706,Z5982,Z2706,Z2706⟩,⟨Z3500,(R Z7081 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R (R Z7356 u30 30) u40 40),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z5565 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,Z6394,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z361 68),(R Z4080 u103 103),(R Z7533 u40 40),(R u68 Z361 68)⟩,⟨Z1158,(R Z5009 u103 103),Z1158,Z1158⟩,⟨Z2224,(R Z5721 u103 103),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6666 u40 40),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4302,(R (R Z7720 u40 40) u47 47),(R u68 Z581 68)⟩,⟨(R u91 Z1368 91),(R Z5259 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2609,(R Z5828 u109 109),Z2609,Z2609⟩,⟨Z3321,(R Z6936 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z738,(R Z4550 u103 103),Z738,Z738⟩,⟨(R u91 Z1592 91),(R Z5383 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2729 53),Z6043,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3568,Z7119,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3832,(R Z7422 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),Z4923,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5583,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u57 Z2926 57),Z6466,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4114 u126 126),(R (R Z7596 u30 30) u64 64),(R u1 Z405 1)⟩,⟨(R u32 Z1187 32),(R (R Z5034 u109 109) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2261,(R (R Z5741 u103 103) u126 126),Z2261,Z2261⟩,⟨Z3091,(R Z6730 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z626 78),(R Z4395 u112 112),(R (R (R Z7758 u30 30) u40 40) u64 64),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),(R (R Z5285 u109 109) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2663,(R Z5846 u112 112),Z2663,Z2663⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩,⟨⟨Z755,Z4609,Z755,Z755⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5401 u112 112) u126 126),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2750 117),Z6106,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3632,(R Z7157 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36330 ok36330)
