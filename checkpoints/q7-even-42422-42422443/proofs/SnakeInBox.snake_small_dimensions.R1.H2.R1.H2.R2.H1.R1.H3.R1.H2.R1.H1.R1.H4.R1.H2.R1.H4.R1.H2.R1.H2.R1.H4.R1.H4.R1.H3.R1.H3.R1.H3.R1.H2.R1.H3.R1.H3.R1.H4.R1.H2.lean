import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31748 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8117243013746342936596) (lf 155653)) (node (lf 30239724216359) (lf 1026940568519524357) (lf 30239724216359) (lf 30239724216359)) (node (lf 499745) (lf 9371927868729675431980) (lf 499745) (lf 499745)) (node (lf 108203214782563297027211302) (lf 1022420479438716948) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3285391) (lf 8117414151631694954518) (lf 1006739467)) (node (lf 130304812916909) (lf 981879282806915100) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 8412679166894570913844) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 1130506871569350692) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 94567060045854) (lf 7674728328156437577760) (lf 3422724115)) (node (lf 103915996995733) (lf 1035953265466703900) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761491) (lf 8486484160886587736122) (lf 1761491) (lf 1761491)) (node (lf 7986798679) (lf 5682236762817187397644) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 1116991672560844852) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504365) (lf 1026940568519524382) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439131) (lf 9150621013826612281444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 7674701295563557027852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7969714097152671875092) (lf 1597575)) (node (lf 1384489) (lf 1035953265466703877) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 1022420479572934678) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 8117288053041151606810) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 1144009971319816220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 7896044233139708969014) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1022431475763118118) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 126452897726494) (lf 8117414159328276348964) (lf 10182836931262867980292)) (node (lf 12819292311) (lf 1144008871808172062) (lf 12819292311) (lf 12819292311)) (node (lf 120960776290500) (lf 9298086866831360507980) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496543863466164312) (lf 8117234002149041668108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537050976269) (lf 1026922978548154426) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 7527055302971760164908) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810637) (lf 1130488178260787212) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 8117234003248553295886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3490135) (lf 7969849205141493235732) (lf 122887)) (node (lf 1908905) (lf 1144040757645852677) (lf 1908905) (lf 1908905)) (node (lf 8486466157489704943750) (lf 9371864819434403758126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 1130507970409906202) (lf 811083) (lf 811083))) (node (node (lf 113811198713999) (lf 9059942428) (lf 8117459189826991996954) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 963872580610506780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 8412643139197063512118) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 1022431477239513148) (lf 974965) (lf 974965))) (node (node (lf 963870386017198214) (lf 1035922479140667397) (lf 7305793455477668479024) (lf 963870386017198214)) (node (lf 16711590057) (lf 1135006070465789982) (lf 16711590057) (lf 16711590057)) (node (lf 135804250415255) (lf 9372062994310682837068) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566557) (lf 8117261023746805940236) (lf 8389566557) (lf 8389566557))) (node (node (lf 34636696870927) (lf 1135019265209892940) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 8043600165833586163756) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 1130524462145044492) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 7674539167076483022862) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3375461) (lf 6493974572352735019030) (lf 1187975)) (node (lf 24741897609229) (lf 102258473943068) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 9298185929530488422446) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1022421579755667488) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 117653515763717) (lf 7305703374689027883040) (lf 5436088337)) (node (lf 12282405043) (lf 981897974504865820) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 9372080996614564446262) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 1022431477776384068) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 1135002772535476270) (lf 7969930296323065118788) (lf 1319065)) (node (lf 105016045559963) (lf 981896874993221662) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 9298140915524447191126) (lf 14564384921) (lf 14564384921)) (node (lf 1024121) (lf 7969732107153134878732) (lf 1024121) (lf 1024121))) (node (node (lf 12013854883) (lf 1135020364855738446) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 9150503889449974857772) (lf 140200551866543) (lf 140200551866543)) (node (lf 64328208785445) (lf 1130507969604599822) (lf 64328208785445) (lf 64328208785445)) (node (lf 3457327) (lf 7010555459613533536270) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 6936669407425293664276) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1035947770123173978) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 9371972904725949218860) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1022425976996937748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403029131) (lf 3424627) (lf 8117450180428713984022) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1135001672419213340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458688581) (lf 9150566944242804670516) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735143) (lf 1022425978070679588) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 100064484048926) (lf 8117459193125526880288) (lf 12013707411)) (node (lf 103915996881045) (lf 1117019159478976540) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 9298185936127558189114) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 6936615359831718608908) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1144013269854748677) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 1144034160575987742) (lf 68723570860077) (lf 68723570860077)) (node (lf 120410684874907) (lf 9372063007504822370404) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 8117450174931155845132) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3539277) (lf 7010501419716539875348) (lf 1335443)) (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 9150404811357684154414) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1022425977131155478) (lf 16712016101) (lf 16712016101))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 6936768489915630878746) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1135006070465789980) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 9150422830154240180278) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040927409) (lf 1130506872374657072) (lf 16040927409) (lf 16040927409))) (node (node (lf 12147957909) (lf 138546786844677) (lf 7231979452087373643814) (lf 12147957909)) (node (lf 16577388695) (lf 918829986595848222) (lf 16577388695) (lf 16577388695)) (node (lf 120960776175764) (lf 8486466156383682871372) (lf 120960776175764) (lf 120960776175764)) (node (lf 16712016089) (lf 6936651388628737638412) (lf 16712016089) (lf 16712016089))) (node (node (lf 85837127663781805736280084) (lf 1135009369605242938) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916332548268) (lf 9150368781461153497132) (lf 103916332548268) (lf 103916332548268)) (node (lf 1794263) (lf 1022408384273760268) (lf 1794263) (lf 1794263)) (node (lf 3522845) (lf 6936651389728249266190) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3227993) (lf 8117459186528457113620) (lf 1171591)) (node (lf 3959808043) (lf 1135043454465704056) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 9298086850338686091310) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1022435873004388378) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 95666571690012) (lf 6493992592248802672672) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 1116994970222805020) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9150548930943806783542) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 1022438074309378108) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 1135001673023848492) (lf 8560280138883256778800) (lf 2214797335)) (node (lf 136351657132184) (lf 1026920777309929502) (lf 136351657132184) (lf 136351657132184)) (node (lf 9076770979996205891734) (lf 9150548944137946316878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 6936696424625011425292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 1144026464598868044) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 9297978762848117375020) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832771233) (lf 1022399588314824718) (lf 14832771233) (lf 14832771233)) (node (lf 3211559) (lf 6936696425724523053070) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3506533) (lf 7305631311597431685142) (lf 1187973)) (node (lf 33538124849165) (lf 119852807471132) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 9372062977818008420398) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 1022425977802244128) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 125351036682245) (lf 7010609512704666730528) (lf 11879456911)) (node (lf 12550856883) (lf 1135020364117164060) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 8412634134196832010298) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 1022431477910601798) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 1144009971924451374) (lf 8117540284307098763344) (lf 32437673631771)) (node (lf 105015911276699) (lf 1144026463994478622) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 9298194958719975735382) (lf 1777817) (lf 1777817)) (node (lf 3416479) (lf 6936768482219049484300) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 981902372551442437) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044470) (lf 9150512896649229615148) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678058756990325784612) (lf 1022431474152505358) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 8117414147233648443406) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8117261028144852451348) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1135026961187028997) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161633475) (lf 9372080991117006307372) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1022438071625023508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476787339) (lf 3449251) (lf 6125039693076896153626) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 918829986595848220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 9298185932829023305780) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 1044959919126413348) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 112155286552581) (lf 8117315080136474017828) (lf 14161207443)) (node (lf 34638307581975) (lf 1144052852273938460) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352149) (lf 9371981919621785370682) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 8117206980551277395980) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237069837) (lf 963870384875814966) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 1144039658134208542) (lf 8389107765) (lf 8389107765)) (node (lf 51133398229021) (lf 9372081023002843512934) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227925) (lf 8560280119092047478796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3178833) (lf 7010555462912068419604) (lf 106501)) (node (lf 11879653543) (lf 1144039658134208517) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 9297996778346138517550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016073) (lf 1022405086678351898) (lf 16712016073) (lf 16712016073))) (node (node (lf 25840603766799) (lf 3506559) (lf 7231970438291049119770) (lf 25840603766799)) (node (lf 131403519221903) (lf 927841584031383580) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 7896125297933001785398) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906513073) (lf 1022431476434206768) (lf 15906513073) (lf 15906513073))) (node (node (lf 47832447049751) (lf 139647037456414) (lf 8117540261217354580006) (lf 47832447049751)) (node (lf 135802505322663) (lf 1026916379263352862) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557713788998) (lf 8486484170782192386124) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1040507) (lf 8117243009348296425484) (lf 1040507) (lf 1040507))) (node (node (lf 18144022454295) (lf 927853678659469317) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150149804) (lf 7896017206044386557996) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089175) (lf 1022421578413490188) (lf 2089175) (lf 2089175)) (node (lf 3522847) (lf 7674521152677973508110) (lf 3522847) (lf 3522847)))) (node (node (node (lf 139271) (lf 3391835) (lf 6493947550754970746902) (lf 139271)) (node (lf 11611234443) (lf 1144050653854679160) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 9298122879135705120814) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1022407286104293408) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 100064484048924) (lf 6494001599448057430048) (lf 1140973581)) (node (lf 11879702673) (lf 963882476215304220) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 9298140897932261146678) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 1022424880303865918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 810743599364210734) (lf 7674728343549600366652) (lf 5972959257)) (node (lf 34638710399003) (lf 918836583665713182) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486510616) (lf 9298140911126400680014) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1139548160517701820) (lf 7674566187574735667212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214846489) (lf 1026933971449659397) (lf 2214846489) (lf 2214846489)) (node (lf 69823216705583) (lf 9150422824656682041388) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1130491476929937422) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 7674566188674247294990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3457383) (lf 8560009908611962896406) (lf 1253521)) (node (lf 97318390292645) (lf 138546786844700) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 8486340042399976734772) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 1022435873407041568) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 136347495137285) (lf 8117414157129253093408) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 1117010363385823260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448465) (lf 9371864826031473524794) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 1130524466037358662) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868947) (lf 918833288956182580) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 1035941170838618142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388745191374922) (lf 9150612001129799385178) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436579) (lf 1117010363385823237) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358193) (lf 8486466138791496826924) (lf 4228358193) (lf 4228358193)) (node (lf 1062977070778040516) (lf 1130524462279262222) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473719) (lf 8117540248023215046670) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 6936696429023057936404) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1144034160575987717) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 9371756733043346669614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 1022405086409916438) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7231844337501482516506) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1026916379263352860) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 9372062981116543303732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958095) (lf 1022421580158320678) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 119855827861534) (lf 8560081973902582349860) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 918828887084204062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832836805) (lf 7896134317226884448332) (lf 14832836805) (lf 14832836805)) (node (lf 16577650871) (lf 6936642381429482881036) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521685) (lf 1144014369366392837) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 1144050653250650142) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810651) (lf 1130481581190922252) (lf 1810651) (lf 1810651)) (node (lf 3211543) (lf 6936642382528994508814) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3342673) (lf 7969840197942238478356) (lf 1155205)) (node (lf 1384613) (lf 1117019160485757030) (lf 1384613) (lf 1384613)) (node (lf 7896134315035445444742) (lf 8043699246124900122670) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1022413882771505178) (lf 893003) (lf 893003))) (node (node (lf 81605370651179753903570950) (lf 119855827861509) (lf 8117414153830718210074) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 1135007169977434140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 9298077847537477845046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469257216176) (lf 1130507972691607612) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84023517546408279848181766) (lf 819749699107340332) (lf 7969840213335401267248) (lf 84023517546408279848181766)) (node (lf 12282405017) (lf 1144009971319816222) (lf 12282405017) (lf 12282405017)) (node (lf 14564384967) (lf 9298185946023162839116) (lf 14564384967) (lf 14564384967)) (node (lf 2089211) (lf 6936669403027247153164) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121431) (lf 1026932874152804428) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228341791) (lf 6863008545114027376684) (lf 4228341791) (lf 4228341791)) (node (lf 139652608213198) (lf 1130512367516958732) (lf 139652608213198) (lf 139652608213198)) (node (lf 3326241) (lf 6936669404126758780942) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335897) (lf 3539291) (lf 7305604289999667413014) (lf 335897)) (node (lf 12550758563) (lf 94560953024540) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 9150566940944269787182) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 792721503602212896) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 112159246352412) (lf 8560036935707285307424) (lf 2214731789)) (node (lf 1466419) (lf 1117004865827602460) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 9298185933928534933558) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 1130522266477199422) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1026916381478387758) (lf 8117504244514963456060) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 1135009369000722462) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777879) (lf 9298276019115222040654) (lf 1777879) (lf 1777879)) (node (lf 1148555360443678910) (lf 6125057699778824273932) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2617548835) (lf 1117005966212005966) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 7896125292435443646508) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 6936714440123032567822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3359083) (lf 8117360108436166410262) (lf 1646745)) (node (lf 103915460059277) (lf 837764092583575580) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 7896125296833490157620) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 1044959918857977888) (lf 1941709) (lf 1941709))) (node (node (lf 7674638256168252850316) (lf 139646432673797) (lf 7674701306558673305632) (lf 7674638256168252850316)) (node (lf 11363716799950764785700) (lf 1035947767908483100) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1712329) (lf 9298086856935755857978) (lf 1712329) (lf 1712329)) (node (lf 8121147447) (lf 1044959922079203408) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250946194) (lf 981883683739484212) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094124085) (lf 1035945568885194782) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 9371981937213971415130) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 7674692288364302270476) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 1135024762902249558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516145) (lf 8412697176895033917484) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 1022405086275698708) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7010438369321756573716) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 8559964871516177481748) (lf 548869)) (node (lf 56628003282983) (lf 1026940570734198874) (lf 56628003282983) (lf 56628003282983)) (node (lf 401441) (lf 8486529189186280128556) (lf 401441) (lf 401441)) (node (lf 131407277777095) (lf 1022421578950361108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812045835) (lf 3482023) (lf 7674701301061115166742) (lf 1812045835)) (node (lf 130304007577741) (lf 1026915279751708700) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 9150548929844295155764) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 1022421580024102948) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 95666437472286) (lf 7969876233336327274528) (lf 1812127763)) (node (lf 12685058213) (lf 1117018059967332380) (lf 12685058213) (lf 12685058213)) (node (lf 1794259) (lf 9150566947541339553850) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 5903597691702104670220) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 1135006070465789957) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504349) (lf 1035947767908483102) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569931) (lf 9298194966416557129828) (lf 14698569931) (lf 14698569931)) (node (lf 3162383) (lf 7969849200743446724620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3375437) (lf 8117288049742616723476) (lf 1204363)) (node (lf 2751782949) (lf 1035953267547095140) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 8043600166933097791534) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1130506870629826582) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 6936714446720102334490) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 837768490630152220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 8043618185729653817398) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 1022435873809694758) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836931263069331460) (lf 136347495153669) (lf 7231916401692590342182) (lf 10182836931263069331460)) (node (lf 16577454263) (lf 810743593928343582) (lf 16577454263) (lf 16577454263)) (node (lf 120960776290452) (lf 9371873843126332932172) (lf 120960776290452) (lf 120960776290452)) (node (lf 136905775456473) (lf 5682272791614206427148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 1026922978682372154) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 7600842279266732589100) (lf 139100906021045) (lf 139100906021045)) (node (lf 2072797) (lf 1022405085738827788) (lf 2072797) (lf 2072797)) (node (lf 3391773) (lf 5682272792713718054926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3539287) (lf 8117423157731438084116) (lf 188423)) (node (lf 1400875) (lf 1144040758115811430) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7896134300734210031662) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022424877887946778) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 94560953008133) (lf 8117504225823265783834) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 981886979388424220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 9298086854736732602422) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958563) (lf 1130517868296405052) (lf 958563) (lf 958563))) (node (node (lf 963870385950048390) (lf 1035922481221517356) (lf 7674728336952530599984) (lf 963870385950048390)) (node (lf 16711590041) (lf 837769590141796382) (lf 16711590041) (lf 16711590041)) (node (lf 14430134423) (lf 9372081008709192351820) (lf 14430134423) (lf 14430134423)) (node (lf 8389566525) (lf 6051252709085342334988) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636696838159) (lf 1135019265344110668) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 8412535047308448284716) (lf 4228243487) (lf 4228243487)) (node (lf 1777825) (lf 1044959917515800588) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 8117261024846317568014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3391845) (lf 6936696430122569564182) (lf 1253511)) (node (lf 33538393350181) (lf 112155286552604) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 9371972905825460846638) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1130507970812559392) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 117656804573212) (lf 7969786161343779700768) (lf 5436219409)) (node (lf 12550840499) (lf 1026933971449659420) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 7600977394952135344186) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 1022435875822960708) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 8117504248913009967172) (lf 14563942553)) (node (lf 103916399648923) (lf 1026932871938015262) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 9371927891819419615318) (lf 136903762043081) (lf 136903762043081)) (node (lf 211114689265784) (lf 6494001588452941152268) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 8338730055520019054755) (lf 1144027563506122757) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833775) (lf 9371864818334892130348) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280644) (lf 1022424877082640398) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522863) (lf 8117360104038119899150) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 7010456383720266088468) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1117012562409111557) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 9298194935630231552044) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1130512368053829652) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476770955) (lf 3539315) (lf 8117504223624242528278) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1144008871808172060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 9298140896832749518900) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 1130512369127571492) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 100064618266654) (lf 7969930276531855818784) (lf 14161191059)) (node (lf 846776247694688404) (lf 1135033558256893980) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569923) (lf 9371972912422530613306) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7010402336126691033100) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 1144013270325116980) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 1035953265466703902) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224362949183415074970) (lf 9372081021903331885156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 8117459182130410602508) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3440975) (lf 6494001592850987663380) (lf 1597587)) (node (lf 7046766629) (lf 1135032458745249797) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 9297978763947629002798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1022431474689376278) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 3408255) (lf 7010555466210603302938) (lf 918828891447050372)) (node (lf 105015240155303) (lf 1144013269854748700) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 9297996782744185028662) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040730801) (lf 1130507971886301232) (lf 16040730801) (lf 16040730801))) (node (node (lf 810731505810817156) (lf 138547391594526) (lf 7305766428382346068006) (lf 810731505810817156)) (node (lf 105015642841255) (lf 927837185984806942) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 136905708339416) (lf 7010438364923710062604) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85837127663781805736280076) (lf 1135009369739460666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913260) (lf 9297942734051098345516) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794255) (lf 1022413881831981068) (lf 1794255) (lf 1794255)) (node (lf 3408159) (lf 7010438366023221690382) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8117504222524730900500) (lf 1237127)) (node (lf 11745468587) (lf 1135043454599921784) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 8043744282121173909550) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1022438072027676698) (lf 1941731) (lf 1941731))) (node (node (lf 927837190414786694) (lf 98959536390149) (lf 6936714450018637217824) (lf 927837190414786694)) (node (lf 11215841098488869093392) (lf 1135009369000722460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448519) (lf 9298122883533751631926) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 1130524465366270012) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 1135001673158066220) (lf 7231979464182001549372) (lf 5972893719)) (node (lf 136351657033880) (lf 1116992771199516702) (lf 136351657033880) (lf 136351657033880)) (node (lf 1777753) (lf 9298122896727891165262) (lf 1777753) (lf 1777753)) (node (lf 139105000063196) (lf 7010483400919983849484) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 18144022470681) (lf 963883579015348302) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576148511) (lf 9371765739143089799212) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564335777) (lf 1022401787338113038) (lf 14564335777) (lf 14564335777)) (node (lf 3227943) (lf 7010483402019495477262) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3359079) (lf 7674566193072293806102) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 125351036698652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 9372080992216517935150) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 1130512368859136032) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 125353251864604) (lf 7231970441589584003104) (lf 14026940559)) (node (lf 12282388627) (lf 981902372551442460) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 8486421110491804434490) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 1130517868967493702) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 819754097153851444) (lf 8560262142076933308496) (lf 50029859676187)) (node (lf 105015911211163) (lf 963883575726948382) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 9298276023513268551766) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1026938369496236037) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 9298086849239174463532) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1022435872199081998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 7674701296663068655630) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 6051252713483388846100) (lf 1138821)) (node (lf 127005338427555) (lf 1135026961791287386) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 6715425586424339398702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1130524462681915412) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3473785) (lf 6493974574551758274586) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 927837185984806940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9371972909123995729972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 1022413883576811558) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 113254932398085) (lf 6936768495413189017636) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 810742494416699422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832787653) (lf 9298276008120105762874) (lf 14832787653) (lf 14832787653)) (node (lf 17114783927) (lf 5682263784414951669772) (lf 17114783927) (lf 17114783927))) (node (node (lf 51131384569883) (lf 1135007169977434117) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094009373) (lf 1117019159478976542) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605853) (lf 9372081032898448162936) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 5534689832924518449166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3211601) (lf 8117360107336654782484) (lf 172037)) (node (lf 1384615) (lf 1144039658604183652) (lf 1384615) (lf 1384615)) (node (lf 127007486189767) (lf 9371783754641110941742) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016041) (lf 1130491477735243802) (lf 16712016041) (lf 16712016041))) (node (node (lf 43433863553039) (lf 3539327) (lf 7305757414586021543962) (lf 43433863553039)) (node (lf 105015105904783) (lf 963870381587218460) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 8043699250522946633782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638077617) (lf 1022435874480783408) (lf 15638077617) (lf 15638077617))) (node (node (lf 84022336846697872777953286) (lf 783720902088310828) (lf 7231970450385677025328) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1035923578652311582) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419007622332438) (lf 9150566957436944203852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 8559964867118130970636) (lf 1007707) (lf 1007707))) (node (node (lf 18144022454287) (lf 963882476215304197) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 2089167) (lf 1130507969470382092) (lf 2089167) (lf 2089167)) (node (lf 3178785) (lf 8117243010447808053262) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3440987) (lf 6936669408524805292054) (lf 204817)) (node (lf 11745452195) (lf 1144052852273938437) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 9371909855430677545006) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 1022408385615937568) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 102258473926661) (lf 6936723457217891975200) (lf 2214731791)) (node (lf 11879686313) (lf 981896874993221660) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 9371927874227233570870) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 1022431477373730878) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 7969876248729490063420) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1026922976333217822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 8486529207877977800782) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 7969714092754625363980) (lf 2089087) (lf 2089087))) (node (node (lf 2214846481) (lf 1026933973664432206) (lf 2214846481) (lf 2214846481)) (node (lf 69823216705567) (lf 9297996777246626889772) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 1022407284896333838) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 7969714093854136991758) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3506535) (lf 7010510428015306260502) (lf 1384593)) (node (lf 103915728511147) (lf 139646432690204) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 9150422829054728552500) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 1130522264463933472) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 138546786828293) (lf 8560136014899087638560) (lf 11879587985)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8043708259921224646714) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1044959921408114758) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 927840488210939956) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 1117005965339246622) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388745191374874) (lf 9298185953719744233562) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211529) (lf 8117360102938608271372) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 1117010364392734806) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228358177) (lf 9150548925446248644652) (lf 4228358177) (lf 4228358177)) (node (lf 1062977070778040484) (lf 1044959917650018318) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522871) (lf 5903633724897170210836) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7010483405318030360596) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1144034161046044762) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512800755716) (lf 6863008546213539004462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282196222757367775272) (lf 1130491477466808342) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1155085) (lf 3391869) (lf 7305631313796454940698) (lf 1155085)) (node (lf 34637904994319) (lf 1035923578652311580) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 9372080995515052818484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 1130507971215212582) (lf 1958063) (lf 1958063))) (node (node (lf 83417800140907063963435012) (lf 125351036698629) (lf 7231970443788607258660) (lf 83417800140907063963435012)) (node (lf 12819292339) (lf 1026915279751708702) (lf 12819292339) (lf 12819292339)) (node (lf 14832836757) (lf 8043708269816829296716) (lf 14832836757) (lf 14832836757)) (node (lf 9372063017957162926262) (lf 7010429357724455305228) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 33537319477261) (lf 1144014369836744758) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 1144052852273938462) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 1022398488668962828) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7010429358823966933006) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3408215) (lf 8117414150532183326740) (lf 1220741)) (node (lf 15637749925) (lf 1135033558256893957) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 8486421103894734667822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1022420479841370138) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 126452897726469) (lf 7674701303260138422298) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 1144014369366392860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 9371864823832450269238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723101360) (lf 1022424880169648188) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 819738705199775878) (lf 837764097616855084) (lf 8117414165925346115632) (lf 819738705199775878)) (node (lf 16711606453) (lf 819754091852234782) (lf 16711606453) (lf 16711606453)) (node (lf 16577667287) (lf 9371972922318135263308) (lf 16577667287) (lf 16577667287)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411))) (node (node (lf 34636831121423) (lf 1035940071326973957) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 7527091331768779194412) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 1022431474018287628) (lf 1810649) (lf 1810649)) (node (lf 3178789) (lf 7010456380421731205134) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3342685) (lf 7674539171474529533974) (lf 598041)) (node (lf 12550758539) (lf 95660598870044) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 9298140893534214635566) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 1130500274231050272) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 113254932381701) (lf 6936768493214165762080) (lf 3288473613)) (node (lf 3691421747) (lf 1135019264605519900) (lf 3691421747) (lf 3691421747)) (node (lf 16040714383) (lf 9371972910223507357750) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 1044959920871243838) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 1035923580867362862) (lf 8117540273311982485564) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1144016568389681182) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 9372062995410194464846) (lf 16711885015) (lf 16711885015)) (node (lf 8523849849) (lf 6493992581253686394892) (lf 8523849849) (lf 8523849849))) (node (node (lf 11208532131) (lf 1117005966346223694) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 8043699245025388494892) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 1022420479036063758) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 7010510423617259749390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646761) (lf 3457387) (lf 7010609507207108591638) (lf 1646761)) (node (lf 103915728511141) (lf 918828887084204060) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 9150503893848021368884) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 1022408385884373028) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 139646903238684) (lf 7969849211738563002400) (lf 1204243)) (node (lf 11363716799950764670996) (lf 1117012562409111580) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1712273) (lf 8486466146488078221370) (lf 1712273) (lf 1712273)) (node (lf 8523800679) (lf 1044959922616074328) (lf 8523800679) (lf 8523800679))) (node (node (lf 119859250946186) (lf 1026919680013271092) (lf 119859250946186) (lf 119859250946186)) (node (lf 4094124077) (lf 1117010363385823262) (lf 4094124077) (lf 4094124077)) (node (lf 14832853203) (lf 9298276025712291807322) (lf 14832853203) (lf 14832853203)) (node (lf 3326217) (lf 7969840193544191967244) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 1144031961552699397) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516129) (lf 8486484153190006341676) (lf 516129) (lf 516129)) (node (lf 57731273252903) (lf 1022407285298987028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 7305586274501646270484) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 5903651739295679725588) (lf 90119)) (node (lf 56628540153895) (lf 1026940570868416602) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441185969645944864) (lf 9150611975841031946284) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 135805324288199) (lf 1130507970007253012) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812062219) (lf 3359091) (lf 8117423158830949711894) (lf 1812062219)) (node (lf 103915460010125) (lf 1035922479140667420) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 9298122882434240004148) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484269) (lf 1130507971080994852) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 95666571690014) (lf 7674737335355692335136) (lf 10134659219)) (node (lf 12685058197) (lf 1135032458745249820) (lf 12685058197) (lf 12685058197)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 6051171644292049518604) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477275) (lf 1135006071070359604) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 1117012562409111582) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 9371981942711529554020) (lf 14698569883) (lf 14698569883)) (node (lf 3211535) (lf 8117423153333391573004) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3440973) (lf 6125057704176870785044) (lf 1335435)) (node (lf 3288670247) (lf 1035953267681312868) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 8412535048407959912494) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1130507970141470742) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 3539325) (lf 8117306067439661121562) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 1026919677798285340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 8412553067204515938358) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 1044959919260631078) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 136348368306206) (lf 8117360117232259432486) (lf 10268876947)) (node (lf 12282290327) (lf 819750793317302302) (lf 12282290327) (lf 12282290327)) (node (lf 118761350267028) (lf 8043744298613848326220) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712130793) (lf 5903633720499123699724) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569877) (lf 1116994971095728186) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 7895990184446622285868) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353229) (lf 1130491476795719692) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 5903633721598635327502) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3178841) (lf 8560145015501272629268) (lf 319495)) (node (lf 3154485291) (lf 1144040758250029158) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 8043708253324154880046) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022425977399590938) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 94566925828124) (lf 8117540254620284813338) (lf 783705509597364358)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 8043744286519220420662) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958547) (lf 1022435875286089788) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 1116987274514333740) (lf 8117450194722365145136) (lf 1253401)) (node (lf 100067639099544) (lf 963870381587218462) (lf 100067639099544) (lf 100067639099544)) (node (lf 14430036119) (lf 8412679181188222074958) (lf 14430036119) (lf 14430036119)) (node (lf 8389501021) (lf 6125039685380314759180) (lf 8389501021) (lf 8389501021))) (node (node (lf 10551816850933027127318) (lf 1144026463994478597) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8523341871) (lf 8486322023603420708908) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 1022398488803180558) (lf 1712289) (lf 1712289)) (node (lf 3326245) (lf 6125039686479826386958) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3424613) (lf 7010483406417541988374) (lf 1384583)) (node (lf 26941055082509) (lf 113254932398108) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9298194936729743179822) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 119852807454725) (lf 8117360113933724549152) (lf 9731956877)) (node (lf 12148170915) (lf 1035941170838618140) (lf 12148170915) (lf 12148170915)) (node (lf 1513254010252492816) (lf 7896125300132025040954) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1728691) (lf 1022438074846249028) (lf 1728691) (lf 1728691))) (node (node (lf 1777817) (lf 1144009971319816197) (lf 8560226106682844512324) (lf 1777817)) (node (lf 103916399583387) (lf 1117004865827602462) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777865) (lf 9371972927815693402198) (lf 1777865) (lf 1777865)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 55528357437477) (lf 1144027563976278094) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015844192430) (lf 8043708252224643252268) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076773038304280612) (lf 1130511268139532302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 7010609502809062080526) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 7674539170375017906196) (lf 548883)) (node (lf 88859811120682653817520134) (lf 1117012563281772634) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 9298276000423524368428) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1022431474555158548) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624254603) (lf 3252619) (lf 8117540252421261557782) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 819750793317302300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 9371927873127721943092) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1022431475628900388) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 102263507337246) (lf 8117540257918819696672) (lf 10403111059)) (node (lf 1499191) (lf 1135043453861691420) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150620990736868098106) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7674485122781442850828) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237069845) (lf 1144013270459334708) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 1117018059967332382) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 9298276032309361573990) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 8117504218126684389388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3457359) (lf 7231871355800711905300) (lf 1597603)) (node (lf 7046832169) (lf 1135032459349426276) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 9371765740242601426990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 1022435872735952918) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401540) (lf 3441023) (lf 8117360110635189665818) (lf 918828891648401540)) (node (lf 97318524477583) (lf 837769590141796380) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 9371783759039157452854) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906709713) (lf 1022424879364341808) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237015) (lf 138547525812254) (lf 8117423167627042734118) (lf 1237015)) (node (lf 105015642841239) (lf 963865983540641822) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587159) (lf 9298122895628379537484) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 7231799293808627335180) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 1144016568860000314) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198964) (lf 9371729710346070769708) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089179) (lf 1022420478901846028) (lf 2089179) (lf 2089179)) (node (lf 3473695) (lf 7231799294908138962958) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1368199) (lf 3342681) (lf 8117540251321749930004) (lf 1368199)) (node (lf 11611234467) (lf 1144050653250650117) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 8412679163596036030510) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1130524463084568602) (lf 2056429) (lf 2056429))) (node (node (lf 927837190347636870) (lf 98964972404764) (lf 7010501426313609642016) (lf 927837190347636870)) (node (lf 11879702701) (lf 1144016568389681180) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 8412697182392592056374) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 1044959920737026108) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 1144008872278605868) (lf 7674701321951836094524) (lf 2214797333)) (node (lf 136351522816152) (lf 1135007169977434142) (lf 136351522816152) (lf 136351522816152)) (node (lf 1549304248486510664) (lf 8486484171881704013902) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 139105000063164) (lf 7231844329804901122060) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18144022470673) (lf 981897974504865797) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705591) (lf 8043618180232095678508) (lf 69823216705591) (lf 69823216705591)) (node (lf 120960776274080) (lf 1022405085873045518) (lf 120960776274080) (lf 120960776274080)) (node (lf 3309863) (lf 7231844330904412749838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3408231) (lf 7969714098252183502870) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 126450682544156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 6863008549512073887796) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1022431475360464928) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 126450682527749) (lf 7674692299359418548256) (lf 10805715085)) (node (lf 12550824099) (lf 1026938369496236060) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 9150503897146556252218) (lf 14027448521) (lf 14027448521)) (node (lf 8389566565) (lf 1022435875957178438) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738724379) (lf 837768495663366196) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 981897974504865822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711884953) (lf 9372062999808240975958) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 1026938371710943318) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796011694) (lf 8043744281021662281772) (lf 139650796011694) (lf 139650796011694)) (node (lf 130307766132933) (lf 1130522263255973902) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 8117423154432903200782) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 6125039689778361270292) (lf 1204357)) (node (lf 127005875364007) (lf 1135026961187028999) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8412526041208705155118) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1044959918052671508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 3187075) (lf 6936696432321592819738) (lf 11476885643)) (node (lf 1433647) (lf 963865983540641820) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 9298194940028278063156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 1022420480646676518) (lf 1958119) (lf 1958119))) (node (node (lf 14161240211) (lf 113258757996574) (lf 7969786163542802956324) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 819749693805658142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832787605) (lf 9372062984415078187066) (lf 14832787605) (lf 14832787605)) (node (lf 16577781975) (lf 5903624713299868942348) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 1135007170581987382) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 1135033558256893982) (lf 8389107757) (lf 8389107757)) (node (lf 68725718491165) (lf 124807858315334) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 5682263785514463297550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3244369) (lf 7010609506107596963860) (lf 303109)) (node (lf 15637749927) (lf 1144039658738401380) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 7600977388355065577518) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150634525732254580904) (lf 1022407285701640218) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 3211649) (lf 7674692296060883664922) (lf 43433863667727)) (node (lf 131403384938639) (lf 981884780365135900) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 8412634131997808754742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723298000) (lf 1044959919931719728) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 84023517438318590189256710) (lf 810742499852582956) (lf 7305757426680649449520) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1116988373152940062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384979) (lf 9298140910026889052236) (lf 14564384979) (lf 14564384979)) (node (lf 1007675) (lf 5903651734897633214476) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121435) (lf 963882479503720524) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341815) (lf 9297969755648862617644) (lf 4228341815) (lf 4228341815)) (node (lf 17114554575) (lf 1022424876948422668) (lf 17114554575) (lf 17114554575)) (node (lf 3211553) (lf 5903651735997144842254) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3473755) (lf 7010456384819777716246) (lf 335889)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 8412697177994545545262) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 1130494776672829472) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 102263507337244) (lf 7010510433512864399392) (lf 3288473615)) (node (lf 11879686289) (lf 1026932871938015260) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 8486529194683838267446) (lf 13893197967) (lf 13893197967)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 8117450201319434911804) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1035930175722176542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 9150611994532729618510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 8117288045344570212364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625473221738958618640) (lf 1035941173053407310) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638307647519) (lf 9371783753541599313964) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892579) (lf 1130493675953225742) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 8117288046444081840142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3211625) (lf 6936768487716607623190) (lf 1646737)) (node (lf 97318390292621) (lf 810742494416699420) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 9297996781644673400884) (lf 13893214411) (lf 13893214411)) (node (lf 1941733) (lf 1022438072430329888) (lf 1941733) (lf 1941733))) (node (node (lf 14027071633) (lf 138547391594524) (lf 7231979448788838760480) (lf 14027071633)) (node (lf 29140480991253) (lf 1144031961552699420) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712333) (lf 8486430117691059191866) (lf 1712333) (lf 1712333)) (node (lf 8523817079) (lf 1022435876628267088) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 927840488345157684) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 1135020364117164062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388745191309338) (lf 9371972930014716657754) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 1135024762163740677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516157) (lf 9298122878036193493036) (lf 516157) (lf 516157)) (node (lf 8707908163813707907236) (lf 1022399588717477908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359035) (lf 6493929535256949604372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7231844334202947633172) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1144034160575987719) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13758963909) (lf 7527091332868290822190) (lf 13758963909) (lf 13758963909)) (node (lf 13282196222757233557544) (lf 1022407285433204758) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217805837) (lf 3416479) (lf 7674566195271317061658) (lf 42334217805837)) (node (lf 34637770711055) (lf 1116988373152940060) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 7527109351664846848054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 1022424878693253158) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182728842672787832836) (lf 125353251864606) (lf 7674692301558441803812) (lf 10182728842672787832836)) (node (lf 12282388631) (lf 1116987273641295902) (lf 12282388631) (lf 12282388631)) (node (lf 14564237461) (lf 8486430127586663841868) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 1144014369970962486) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 6641611587432091074604) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853197) (lf 1022399588180606988) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7674512145478718750734) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3424599) (lf 7231979442191768993812) (lf 1351813)) (node (lf 1450153) (lf 1135033558861054054) (lf 1450153) (lf 1450153)) (node (lf 8486466154191170060422) (lf 9150503890549486485550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1130506870898262042) (lf 909387) (lf 909387))) (node (node (lf 81605370723245044590043142) (lf 139647037456389) (lf 8117423161029972967450) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 918836583665713180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 7896134305132256542774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857454665904) (lf 1022425979681292348) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 963853893275631750) (lf 837764097751072812) (lf 8560136023695180660784) (lf 963853893275631750)) (node (lf 16711606441) (lf 1026919677798285342) (lf 16711606441) (lf 16711606441)) (node (lf 14564384919) (lf 9298194953222417596492) (lf 14564384919) (lf 14564384919)) (node (lf 2056379) (lf 7674539165976971395084) (lf 2056379) (lf 2056379))) (node (node (lf 17044242358287) (lf 1117004865827602437) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 7600878308063751618604) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 1022435872064864268) (lf 1810641) (lf 1810641)) (node (lf 3195173) (lf 7231817309306648477710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 8117261029244364079126) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 98959536406556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 9371927869829187059758) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 1022420480244023328) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 113258623778844) (lf 7010555469509138186272) (lf 5435957261)) (node (lf 3959857203) (lf 1144026463994478620) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 9298276005921082507318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 1022425980218163268) (lf 2056403) (lf 2056403))) (node (node (lf 1253525) (lf 1116988374025961518) (lf 7674737355146901635140) (lf 1253525)) (node (lf 105016045559987) (lf 927853678659469342) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384969) (lf 9372081009808703979598) (lf 14564384969) (lf 14564384969)) (node (lf 1040509) (lf 6936714439023520940044) (lf 1040509) (lf 1040509))) (node (node (lf 11476967587) (lf 1135020364117164037) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 8412634126500250615852) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 1130506870092955662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 8117315068041846112270) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7379454317793767374980) (lf 3506539) (lf 7305757412386998288406) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 927836086473162780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 9371864822732938641460) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 1022413883442593828) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 139647037456412) (lf 8117423164328507850784) (lf 1543675923)) (node (lf 12685058227) (lf 1135026961187029020) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 9150548933142830039098) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 5460875833932270125068) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 1035926877187244037) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124061) (lf 1135024762163740702) (lf 4094124061) (lf 4094124061)) (node (lf 14832853195) (lf 9372063002007264231514) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 8117414146134136815628) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855876) (lf 1144031962022789206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094042145) (lf 9150566939844758159404) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798918) (lf 1022408384810631188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 7674521155976508391444) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 6493947549655459119124) (lf 548871)) (node (lf 56628540203047) (lf 1035947767908483077) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 9298185928430976794668) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 1022424877485293588) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9597722763) (lf 3391859) (lf 7674728322658879438870) (lf 9597722763)) (node (lf 130304812884109) (lf 1116987273641295900) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 8412697181293080428596) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1022424878559035428) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 98964972404766) (lf 7969885240535582031904) (lf 10403094675)) (node (lf 12148056213) (lf 1144039658134208540) (lf 12148056213) (lf 12148056213)) (node (lf 1728659) (lf 9371927876426256826426) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 6493893502061884063756) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129505521691) (lf 1135006071204577332) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064438813) (lf 1135026961187029022) (lf 33539064438813) (lf 33539064438813)) (node (lf 14698504347) (lf 9298276031209849946212) (lf 14698504347) (lf 14698504347)) (node (lf 3244303) (lf 8560145011103226118156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3457357) (lf 6936714443421567451156) (lf 1597579)) (node (lf 7046766631) (lf 1117018059967332357) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 8486322024702932336686) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257833) (lf 1022424877619511318) (lf 15638257833) (lf 15638257833))) (node (node (lf 918813498284261508) (lf 3359103) (lf 8117315074638915878938) (lf 918813498284261508)) (node (lf 105015240155307) (lf 1116991671687872540) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 8486340043499488362550) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927441) (lf 1022420481317765168) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147925139) (lf 136348502523934) (lf 8117414160427787976742) (lf 12147925139)) (node (lf 16577388711) (lf 837765192095219742) (lf 16577388711) (lf 16577388711)) (node (lf 120960373522580) (lf 8412679180088710447180) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130777) (lf 6493929530858903093260) (lf 16712130777) (lf 16712130777))) (node (node (lf 51131384569869) (lf 1116994971229945914) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 8412499018511429255212) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 1022407284762116108) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 6493929531958414721038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3211609) (lf 8117450179329202356244) (lf 581639)) (node (lf 3959791659) (lf 1135043453861691397) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 8412643134799017001006) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022431474957811738) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 95666437472284) (lf 6125057710773940551712) (lf 927820697673220230)) (node (lf 3288719405) (lf 1035930175722176540) (lf 3288719405) (lf 3288719405)) (node (lf 14027448523) (lf 8412679167994082541622) (lf 14027448523) (lf 14027448523)) (node (lf 958515) (lf 1130522266342981692) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 1135001672419213317) (lf 8117504237917893689392) (lf 1677910037)) (node (lf 136351657132200) (lf 981884780365135902) (lf 136351657132200) (lf 136351657132200)) (node (lf 16577650839) (lf 8486466157483194499150) (lf 16577650839) (lf 16577650839)) (node (lf 8389369917) (lf 6493974566855176880140) (lf 8389369917) (lf 8389369917))) (node (node (lf 10551816850933027127310) (lf 1144026464464650316) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341855) (lf 9150404810258172526636) (lf 8523341855) (lf 8523341855)) (node (lf 14832836817) (lf 1130484879860072462) (lf 14832836817) (lf 14832836817)) (node (lf 3162407) (lf 6493974567954688507918) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3457381) (lf 7231844335302459260950) (lf 1646727)) (node (lf 33538393350157) (lf 117653515780124) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 9298276001523035996206) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 882793496149786656) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 119855693643804) (lf 8560081971703559094304) (lf 10805715087)) (node (lf 12148170899) (lf 1117005965339246620) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010118275088) (lf 8043699252721969889338) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1126035161941164210) (lf 1044959921273897028) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 8560262135479863541828) (lf 1269787)) (node (lf 105015911276715) (lf 1135019264605519902) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040025) (lf 9150621006130030886998) (lf 2040025) (lf 2040025)) (node (lf 3326211) (lf 8117315066942334484492) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1144027564110495822) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 8412643133699505373228) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598382910851810972958756) (lf 1022425976594284558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375413) (lf 7674692289463813898254) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 7969687075554907602964) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1117012563415990362) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 9372062976718496792620) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 1022435872601735188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403045515) (lf 3408249) (lf 6051252716781923729434) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 837765192095219740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 9150611980239078457396) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 1022435873675477028) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 102263641554974) (lf 7010510435711887654948) (lf 12013723795)) (node (lf 30239992635415) (lf 1144050653250650140) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352197) (lf 9298194943326812946490) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 7969633027961332547596) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025421) (lf 927841587856785462) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 1135032458745249822) (lf 4094074909) (lf 4094074909)) (node (lf 68725718605901) (lf 9372063008604333998182) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 8117540246923703418892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 6936768486617095995412) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 9150422825756193669166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 1044959918186889238) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3473791) (lf 7010609509406131847194) (lf 1171471)) (node (lf 105015240155279) (lf 918834384642424860) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 7600977392753112088630) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709681) (lf 1022425978875985968) (lf 15906709681) (lf 15906709681))) (node (node (lf 47830836387863) (lf 139646903238686) (lf 8117450189224807006246) (lf 47830836387863)) (node (lf 105015642742935) (lf 981880382318559262) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 7674521151578461880332) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663781805736230924) (lf 1144016568994218042) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198956) (lf 6862999537914772619308) (lf 138551150198956) (lf 138551150198956)) (node (lf 1761487) (lf 1130506869958737932) (lf 1761487) (lf 1761487)) (node (lf 3490079) (lf 7305586271203111387150) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3359067) (lf 5903651740395191353366) (lf 1630343)) (node (lf 12550774955) (lf 1144050653720461432) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 9150548926545760272430) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1044959918455324698) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 98965106622492) (lf 8560027928508030550048) (lf 1187857)) (node (lf 11879702697) (lf 927853678659469340) (lf 11879702697) (lf 11879702697)) (node (lf 14027448463) (lf 8486484158687564480566) (lf 14027448463) (lf 14027448463)) (node (lf 679987) (lf 1130531062436134972) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1144008872412823596) (lf 8117423179721670639676) (lf 5972893717)) (node (lf 1531963) (lf 1144014369366392862) (lf 1531963) (lf 1531963)) (node (lf 1549287205854838808) (lf 9150566958536455831630) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 139104999932092) (lf 7305631306099873546252) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2214846493) (lf 981897977524863054) (lf 2214846493) (lf 2214846493)) (node (lf 34638576082975) (lf 8412553061706957799468) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 720654013959503886) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 7305631307199385174030) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3424615) (lf 8117288050842128351254) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 136347495153692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 9150404814656219037748) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 1130517866417356832) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 126452897726492) (lf 7969840204539308245024) (lf 11879456909)) (node (lf 12550824083) (lf 1035945568885194780) (lf 12550824083) (lf 12550824083)) (node (lf 1712335) (lf 9298077849736501100602) (lf 1712335) (lf 1712335)) (node (lf 8389566517) (lf 1130522267014070342) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 837768495797583924) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1026933971449659422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 9372081014206750490710) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565667) (lf 1035945571099918422) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196298414) (lf 8412679162496524402732) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108474179749) (lf 1022438071222370318) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 8117450176030667472910) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 6493974571253223391252) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1135026961925505114) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953832472922519257092) (lf 9150395804158429397038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498665) (lf 1022401787874983958) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3219847) (lf 7010483408616565243930) (lf 13624369291)) (node (lf 34637904994343) (lf 981880382318559260) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 9298276004821570879540) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 1130506871703568422) (lf 2089199) (lf 2089199))) (node (node (lf 7748434236364146507923) (lf 117656804573214) (lf 8117360116132747804708) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 837764092583575582) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14161584277) (lf 9372080998813587701818) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477269) (lf 1135007170716205110) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107741) (lf 1135043453861691422) (lf 8389107741) (lf 8389107741)) (node (lf 1567320846287601692) (lf 1022395190134030348) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3162391) (lf 5903624714399380570126) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3260753) (lf 7674692292762348781588) (lf 565253)) (node (lf 11879653541) (lf 1117019159478976517) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 7896125293534955274286) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 1022408385213284378) (lf 893027) (lf 893027))) (node (node (lf 81604190059559036492267526) (lf 3244417) (lf 7969840201240773361690) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 1116992771199516700) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 8486421108292781178934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723297968) (lf 1022421581634715708) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 84023517546404981246148614) (lf 810742499986800684) (lf 7674692308155511570480) (lf 84023517546404981246148614)) (node (lf 12282405033) (lf 1135002771930857502) (lf 12282405033) (lf 12282405033)) (node (lf 119311441748119) (lf 9371927886321861476428) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 6493947545257412608012) (lf 2072827) (lf 2072827))) (node (node (lf 18144022421519) (lf 981896874993221637) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341807) (lf 9371756731943835041836) (lf 4228341807) (lf 4228341807)) (node (lf 17114521807) (lf 1022425976460066828) (lf 17114521807) (lf 17114521807)) (node (lf 3244321) (lf 6493947546356924235790) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3490139) (lf 7231817313704694988822) (lf 598033)) (node (lf 11745452171) (lf 1144052852877934716) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 8486484154289517969454) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1022413883174158368) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 112159112134684) (lf 7231871362397781671968) (lf 5435957263)) (node (lf 797232803100295312) (lf 1035940071326973980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714439) (lf 9150611981338590085174) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1022435875420307518) (lf 2023635) (lf 2023635))) (node (node (lf 1253527) (lf 963865986829303854) (lf 8117459208518689669180) (lf 1253527)) (node (lf 94905178124558541550600218) (lf 1116994970222805022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1549304248486395928) (lf 9298194954321929224270) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783935) (lf 8560009903114404757516) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805772432) (lf 1117005965339246597) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672815) (lf 7600977387255553949740) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 1022408384407977998) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 8560009904213916385294) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1384601) (lf 3309929) (lf 7010555464011580047382) (lf 1384601)) (node (lf 95119232770189) (lf 819749693805658140) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 9371783757939645825076) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 1130524463487221792) (lf 2072813) (lf 2072813))) (node (node (lf 14027202705) (lf 138547525812252) (lf 7305766425083811184672) (lf 14027202705)) (node (lf 33538661720085) (lf 1026940568519524380) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 9150512904345811009594) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 1022438075651555408) (lf 8121147479) (lf 8121147479))) (node (node (lf 119857170497674) (lf 963869285229969460) (lf 119857170497674) (lf 119857170497674)) (node (lf 1548349) (lf 1026938369496236062) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 9298194960918998990938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 7010609501709550452748) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 1135024762768031830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228259873) (lf 9371909854331165917228) (lf 4228259873) (lf 4228259873)) (node (lf 1062975421309026468) (lf 1022401787740766228) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391803) (lf 6936651393026784149524) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 7674566191972782178324) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1144034161180262490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369609413) (lf 7600878309163263246382) (lf 15369609413) (lf 15369609413)) (node (lf 15638257893) (lf 1022408384944848918) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 7969714100451206758426) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 1135002771930857500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 7600896327959819272246) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 1022425978204897318) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 126450682544133) (lf 7969840206738331500580) (lf 10182836929063844724740)) (node (lf 12819292327) (lf 1135001672419213342) (lf 12819292327) (lf 12819292327)) (node (lf 14832672917) (lf 9150512914241415659596) (lf 14832672917) (lf 14832672917)) (node (lf 8121032793) (lf 7969660049559096819724) (lf 8121032793) (lf 8121032793))) (node (node (lf 51131384602653) (lf 918836587491065914) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 6715398563727063498796) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353243) (lf 1022401787203895308) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 7969660050658608447502) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3473751) (lf 7674701299961603538964) (lf 1613957)) (node (lf 15637815465) (lf 1135033558995271782) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 9298077843139431333934) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1022421579353014298) (lf 909355) (lf 909355))) (node (node (lf 96216999387275) (lf 8925724700) (lf 8117450182627737239578) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 927843783054671900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 8043708257722201391158) (lf 1695823) (lf 1695823)) (node (lf 129757943038128) (lf 1130512370738184252) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 7896026202252887867526) (lf 918828890909671468) (lf 8117423173124600873008) (lf 7896026202252887867526)) (node (lf 16711606425) (lf 1116991671687872542) (lf 16711606425) (lf 16711606425)) (node (lf 119311441649815) (lf 9298276018015710412876) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7969687071156861091852) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 1135019264605519877) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 1022438071088152588) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 7305604285601620901902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3514795) (lf 6125039690877872898070) (lf 1106053)) (node (lf 1417261) (lf 100059182252060) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 8486529190285791756334) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 1130506871300915232) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 113258757996572) (lf 7231916398394055458848) (lf 3288604689)) (node (lf 3959873587) (lf 963883575726948380) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 9372062982216054931510) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1130512371275055172) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 8117459212916736180292) (lf 14563877013)) (node (lf 105016045559979) (lf 963882476215304222) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885015) (lf 9150566962934502342742) (lf 16711885015) (lf 16711885015)) (node (lf 1040505) (lf 7010501415318493364236) (lf 1040505) (lf 1040505))) (node (node (lf 11476983971) (lf 1135020364721520718) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866551) (lf 8486421102795223040044) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930162274341) (lf 1022421578547707918) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440943) (lf 6936768483318561112078) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1138699) (lf 3539307) (lf 7674692293861860409366) (lf 1138699)) (node (lf 103915728511117) (lf 963864884028997660) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 9150512901047276126260) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1022420480512458788) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 94566925828126) (lf 8560145022098342395936) (lf 1812111379)) (node (lf 12148170901) (lf 1144034160575987740) (lf 12148170901) (lf 12148170901)) (node (lf 6107619411) (lf 9298122885732774887482) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 5534662810227242549260) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 1035926879268028468) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107771) (lf 1144031961552699422) (lf 8389107771) (lf 8389107771)) (node (lf 14832853147) (lf 9372081016405773746266) (lf 14832853147) (lf 14832853147)) (node (lf 3195149) (lf 7231979437793722482700) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 499761) (lf 9298140892434703007788) (lf 499761) (lf 499761)) (node (lf 108203214782563847118798886) (lf 1022413882368851988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 7969669061156398088212) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0493851cf82ca01f269cc73b1ae61cf46848b0502da215c69c8b8f0b7e073c71948578e761cf40bc417b8dfa13fc2b9885710be1ff445883570c7e1d520bcc17902f534e639d8d730e7a3424582816d252634e42c88e4d239e05e60118178a39f1b7c36d86d30e7a473a949c65f0caa1cf427a86bb09724a4613f83aea5171b6c31483030be54a16166925b8d360afa923c357191e15e291dc335021a055c09e5219881e102429052138e721a8c91d4c8f8ffe203442c4c7f8e721c3c34e875886331c1418c459f8e76167a63dc7372425213e945867b248e213a5d9d25b0eb120f6448883c909f4a446448bb318e6486464c85b1190613fc2d98c7f08e61ccc33c8c8f18f6226494288a9109e15c2948cbb318e648642d68c98a51f217c417528d82ca08f407b807ca3671cd40b6859123652ece5d9928b8cee325a944c80d0ffd45f62d98c7e976745f433d8bb2a50f1fc4940c88310e145f639a838922fa22a444c92811932323e33386790cea31ec64786ed0e924a162c792838b5a3222940c3bb22fa22a444c824707121cd4333864f0c9a19e433a8c7b191e173c37687490b1a163c64485030b56162c63f81670d1e11bc1ab921b8c8e486c3fd517d87121f6c3fa917d19124a0491e52178e6a0f3490b5281967e091c326864924fe31bc389875907660f8c2da8c1718fe1a4c05a82c7054149fe39a82df07960d4a8bec7f5048e0e2439a864d0c922cfc0b7917b24fe45f41d98c9918de1c4c3ac527f87a645ea93ed1a7113149ee39a83b5242d49e69148664a44317449105277842a0af293ac0e9018d49ce32d86e10b150c660988318a4e310a42fe526f8cee1d32936c1870332402a935c23d069949a64548802a4cf410c0cb90fca4cb02d40e781c6a45f13ac26e459d88f2140c2ce858aa2eb1cf48b8837322ea0bb4177922ea4c713fc2b852618eee01728b8c73d0cc6096412d9170a4bf182431a476f8ede1f3a92ec6790d69496e36c836ca4b31a6c35d525790f6191a92ac69b05751da63b4889aa4a709543325251883e12ca927c8a9109d10de21b916ea49b04340a1524b8a0a141c0175249847e0b5a923c3951765491634c8664a48711fc23d802ea4831744300523f88ea489a91ec75d193148ee1f08758a4730f8c3ac52378baa176410c48798ede21e43235219a46e19dc90c52378e7a1d749098c96a46b13d424251ef8cf647bc14582cd04311dae3b58856a4672274428522f890648ba918c09702e248be240802ea34b4694428522d805605da208c09708220454017522ba44622b2914c5d70bb200ba8cac8a1104f220c41345a58b4a4652907d20f0935489e34391ec8fc7095415f476d8eda1f8a912c5ff0fbe488e448886ea44310a4300521f90e2220c41f521d8c8e215490dc88310f548663ae8c96a3431ccc12483d102da46843aa521785be0d4a90ac24905be0d6a2cfc59f0e95484e2d1874aa42315c424c920f909e22a441150ab819a032c04780e701d2437483b81b12155483627f84730af1482e42788a911311f8644187e0a413085c350821a8eef22043bb5207881210ea902c03d045e076c0fc520386420d12900c04d04620aac10b40a5807209fc05251ff8f1e47f644b87b4a3f7042c08486e6a3f30b8c1b651f782761c6409e42eb80760b84175812aa2df1c5c8b751078b8a1aea29ac5350a761b9a882d105220e111c88551058892114c88251f58076057403e51d58c12117c8ea51f383b607da8f8c5d30bae10828f7c231045e0a2a8b6ce69088e39b2269c4d322da10fc21e84cb081212ca8b6c45908b612ca269c4d322d947b639e824f0cc947ae0b2846b23cd43661128229218d433e8f590d90446433a8f5c2270456431a8eac04d23a947a618f82ab07c9479e026823300f94796083812aa3c705d40bb836b23c3161c33251df820e057409551dd8e76470405391db84961a1c8ecc4790cc9475e03a807300c2475610d802d0879474e0b081d6a3a3013c22f807ca39f05d40bd81150e761b9a8e6c1150a0605da8e5c73d07d147262ea87390e1e1b9a142c2852381471e1858344a38b0c0c1a251c381da075a8e0c03901491ef644b87bca37b01348de51bf845e01340ed821aa37b086c00b807ca3770134118821c9033225440c51b98e5e46dc2ba8355109e1b1c3b788990e9146de39787f50ffa1dbc3b5889910ae15cc2ba86c50c721d228dac3cf016a071a8d9c3590d9e15da8d8c24f05220a2c1b9808901de029a8d7c7310dfe0f643aa51ad88d201f231bc6370e9222643b787f5110a0d4c32186d08c6f18dc31d86d106a646ae44488910ff1464e39883d3232646168c28754a35309bc322849aa34f22a43fa51a58ed222aa8a6d14b1eee12348a6426f8ce609ba8d1c1f3051946868c28356a2ff173c378866d22fd467e171830aa33b174c2f8519b8f3622343c351998e321b9a8cbc73b08f2162a8cac6830ea1464e39883d302d20e1c1238356a3231db4405518f88c61caa8c6c16f06b5462e09881c4a31307cc8c3c5d3083e17da8c2c8ab230722743fb426f813a09ba8c0c2dd06a545fe0f385ea86931e0c44a8830868f0d2403b8346a2fb0b7c1ac517b8e6605bc1ab5179900645de45488a6a2eb162c3728372a2e70e4c04e81aaa2e3162c285850d005d45be2ea86a1042a18428b6c40d0881) (ReplayFast.packedGroup 6 0x3afe39c875d13cd388e39c873d0e52388c1bf875d135d388e36e804b009e1b4c2a4865f0092195426e8ec31d8e377475f8e231397130429789ca9cb724f400f8c910c4618cc30985db23421acc2e084fb1cb61b7402586d3009e152401087390e7a1d744b789ff135e13d4277837f0842279c2928429255a3afa72dc6ed0cd2173c39686dd00fa47d40b085250a4610542c685e310ca224444f874907fe100472d4c95912e1e3a605c15902751dfe8fe877e929715b494b401f8caa302c35d8c910c664684330801f0766252c64a833f00fa03ac15f87390e7a472c68b8c31878a30c28e5c3bb076e31aa64ac7390e7a485c68b83b519c1252e1d987390dbe1b4c39e804b009a295c4d58335079a265a3f7c8910fdd007e6488c0b0c4618cc49e91a1003e32544a5834302c20cfc39e873907560fa49454bb5871e0e4c5da4c958caa302c50249878e72472a00fcc910caa302c35d86230c6624f42ed91a10cc232544a580f1051e007c146494b8e52173c39d87390e5a1b7436986610caa1cf403e91d123ce012c0248a1714ae26ac51f8549057a1a2437d89f9129613fc19d8755130e22b416e86f125432244754c8890da1007e18181f9003e4a5a64ac6610e7a018c1a18161067e3254754821b03b60eb4145529d911a2122949c7b31d5722543c14ea98e72198432a873d07d20aea64ac7390e7a0f9c75584031cc5302e64886230c66184c49e91a10e721cf4359856725663aa4038834302c2055c19f921718160b341f3873d075a4a2a605c73d242e176c16b81fd192a302a90bc3bb078232aa64ac73d07564a2c157921698171cf41d58c0b1a1e4a4c64a52178b9e1cb436e86d30cbe195439e92a1257a485c94e52a18df61a249508548a57b1bec34484dd2543108c3aa922b0bf94a7639e83ab19fe32145fa929386f24a8290bc6fb0d121d5445788ab1106227443887f724e233e45f58cc3048e0dec90b4ea98c66188c36992b30d66184c2e7872d0dba197c32a8ea905a24a7403e91d107660abc0258a3f0a92137434486fb252627e2754c6330c464acc39e8ea9067646ec4a592bd1a1e30c465583c5257d4af68dd894b00fa03cc16a87390e7a0f9c1dd8e6308024aee1d78eb892971ce439e83e7147e258c4cb83c512953aa635986130b9e1cb436e86d30cbe195439e8ea900fa47440258049135628fc4b189870a92137434486fb078a09241bc82dd13f227841a99271256f4a043fd4ea98bb61cf416a83ab03fa3aa45e98c7503ce0e347404ea98e7a0eac39683bb1d52302c5d58bb50d121bec1248379230b0b748c283529d530eec39c873d06f63aa2959c5db0e721cf468b8a57256e4aec03e82d518220dec95e833b25654af639c873d1a2e31ac1db8d9114ae4afc67052bb8e7231ac6c8873d1a2e01c419f92b119c20f9c1db894aa56f1ce452b873d1a2e176c16882cd00fa30441a1837b25670eac0fe8c9b2543079c740521f8e0214c490f85fca5271d5494989e0a53f20cc94ac8970efd3b3e03e82d107cd3a6e0b18d3981e601f2648c6d30caa268e35a85c10e55252e1038e9a927b468436d86551a7232444d186290d6e1ad42f885f3047a03dc01f807d23ce252c32a86db0da6183c02787390e7a24f4767896f8eba291249ec39507220dfc49e81f312dd252e32a86db0da6183c027873d147e26ac767837b06f2252c0f989869d9f3b3c74b85fb1d7d268e8d08655134608f431986b6a3431b4c32a86310d6a28be233872a9347324432a89a30d764af45168a2f252d318607a807c9347324469c873d18c246841ca837f179e268c4d092a2a3431ce439e875d253603cc1688e5f07f63aa61f58eb898c3324439d87390caa1cf46c58d731a1228b4517807d05aa0b4407b8c0718c21ad41bd86910c46360c37d91a116093246754862919213aa636981650e55324669c87390e5a195439e8ea90d7632441a1816102ca0cfc2e6858d252a0b343ae8d0b1926302466d838505ba1bbc1238671076a0d4c93e8748a52b0cfc0b087390e7a0f9c95d928b9cc6100475c4c918e7a342439c8d8b1a720d0c19f8c9106f20eec1f48eb89d5301dc03c8ea902ca4a52754c56d0e7a1ce43ae8d0b0da61cac359834302c2324c1c28ea90806397a502c4fb0d75280e5028a0300f934e69458d390e72195439e92a1048218c431192b7253e4acc35d875d146a4a6c6c283fb05a20b5463183ab0676336c95fc20725694a7e94f92b7254218c4120928b1a721ce432a873d25660eac35d833b0eba342c94d8cdb01e60b441da83e71cc54a7e95b92a10c6209049458d390e72195495e86bb05aa4a7a95ec73925654ade39e92b6a56b1ce439e83e725694aee39c873d0eba342c1db8c62a5731ef43b952b786860eb295ac21d1d354ace3ae84fb25354ac602691bb04320cfc00b91e6a55f155c3bbc05d0eee212a956c30507594a969528774a557114c0a885572553139c953c849254b223441a52a385aa01f2950d28b1a721ce436986550d6e1ad4395823d01ee119c0b2929f8eba4a6a94ec6610caa479c03e804905851efe44687bea53728cc51a807ca5171b6c32a873d0c524a2c35b85f304f60eaa94cc7390cc2195439e83eb07d20cf419d833f063e0eac16686bb0d6e0af431880eb00f94a5e27d807ca52b28bc36e84fb23ea16f42915293915e)) (q (ReplayFast.packedGroup 6 0x202e00f89611c3618043118a3d0d1a184c01f893d145a173c40589950e06081c15185ff058a0b1c4368949113a1fdc742480b807e24f45168039007a0cec4c281e712923afc405888b9bc21aea405c03f127a28b473385e1003e258470d86010c4628f402f85cf00d2004c1628e97101603147e5480b8e1a2584346833b130a3b1c37384fd00d200ec009805f1ba2031452a8f971b9e1bec72a82f510161b44406888a9d8f0b6417489a90e6a09241bc835305423b0e3f087fa9d7f00fc49e8a2d067626140f389490c0200e401e86b3051a0a4c1278ea986760eb2733c01f12c2386c036805f0c02188c00b8219147a00fc49e8a2d003201bc75f8ec31cce1aec76386990532277c21d914309824502733c961058a3aa419d8e670de22612754c03b007200fc4ca8207205a3d9474090d69ccf173c01d803f0e1a0cec4c28e97203a399c87a8dd11caa0bd418d8a55100e1b9c37d889109fa3aa276cc3ad05213b560e788f49d9f46ac3684ec380da017c3008623002e08644b08a3d007e24f451686b31d8e081c4ca833b130a1bc47614ec7a1ae100c8914ec3807e258449e8a2d03ce252400f8e1b0c02184c01f893d145a173c01c803d0d660a341498243049e0ddc4d4873505ba0d4c3fa88a910c2178c33589c109d6277c05a892a9d7f017c01f806900263a5c0628fcc85471a343818207244a0a8a74bc8f5039e24aa70dc3c51c361c1c52a4e8b91521f6a742c039007a0a341498243049e0ddc4d4873524f60d4c4ca82dd06762612300ce730c013a060ca88f49ce71b84737c03b007e1cb2735c2231d49396e035806903ad395617b84049c4b1a6c12a83dd0585388e034806d05ad386e1d983c514aa37c634b87589bdb00e401e86b71bc319641464ddd863e31fa4d1c6950c1d18063008a550e0e1a5c4d14dd187660f7c1f1833b135225844c2873504920b741bc840506a6200e8d388029b73091414f46018c02277c6d9c69909de1ad2417c70b0abe1caa300c68f0e6200fc49e8a2d0b9e20bc34a869b147a258437d83c50eaa22bc44188710c0232462b3872a8c031c346d98995040e1802417c68f0e621ad426f84f5138211bc64884c3105e217c45885670e561bcc386875507822652648c4231b661cac306855f192136ce384870b192328f421489f6927b174c49e496f8e62090c12789a907a24612415c86f112220aa49ec6290be1007e00f803b007e1b7439647839106219a396c5670a490d2602088950f0602e200fc3490e5a468464886330caa396c35d893d003e25bc69c87390e7a1d746d98db91cc536ce3198d391cde188c39d87390e7a0fd472f87291ce6114c6ee8dd101ae139441888950f0637845ad81c11b65378602083b9076e02f26eec73b0e721cf4074807d02ae0d0c19f8e1b07560b3495880c51caa023c1888e33169e334c0b78cac9b6705e471945db808202e41ed80ba86933244394872d2342324431986551cb61aec49e801f12de188c2ed87390e7a10041fd834905a20b3403e8343075636e475c43498e721cf41a480e900fa47d416b8145067e0f9c95a8ed91d723b54702804508a609ec070803309ca3a1441a82230eeb22343ba805c86931ce439e834900fa0d0c19f83e7075a3ae23dcc83903aa20043dc43498e721cf403882d51bba0d2476a8db31d850d2602082d500e21cf41a48ded036e06cc75c8e251c820eac086833b0275377616a80710e721cf46ee8de11b670eac19d8ece869303bc06780411bda3b646d98453010213941a480b89bdb0b5406780710e721cf4767833b063e07f41d58e971d8e3a04111845302a200d46f2c4e5254a01726eac05d257207a23cbc8651122227a396d1a1192218cc32a8e5b0d7624f400f896f0e5a34e473787390e7a36e43cb4dc7855608623cbc3fb1da91cb68d08c910c66007c72d86550d7624f44b7872d097e188c21f92070876009c01587970e721b7439e85391b72371c8fa85249b8f1cf416a840107f64aea6dcc3eb07d20b446ccc33f00f91e5e25f8d390e761cf43cb817f24ea38cc6e88545037a386a3cbc52b0e761cf438e87291a7239cc22985451c36010c0a58555108a22543cb8135020605f4719472d8e5a388a424c8450f1f22543cb472da342324431986551cb61aec49e801f12de1b4c6dc87291a72184c36e871d0a5615240ab807d019e0b5407780e90e5a396c8d08c910c66195435d893d003e25bc69c8e6f08020fec76192991da91cb637686690bb6173c3968447098237b46e88d9902a200c42aa8849108e223444b88350f1e139c243848f091a37c42f18de510ca1084448851f005a227c6e381f70e92065409182f71ba915b62b6807c9b7332443948db89c174a0442a4db99cb63bac49e8c91003e25bc32a86bb0dda19a431986130bb6173c8d0872d0dba1b4c38e8eef08a634e473580e102a2388c29585490aaa055c424884700fa223444b82d501de20d43c78db909ce00c42468487091e178c76f8ef110ca1084448851f005a227c70581f70e92065409182f71d15388e25f873b0e7216e269cc1611a7125be32a86ed0cd2188c30985cf0e721cb436e86d30cbe012c024804f09ba388c1bb87290a923afc4b7868b23961c04938886b1152218444c85e30e9210542c68520a3fb1a2c381927110da0c3c443c89d110e1b428e5c75d13fd) (ReplayFast.packedGroup 6 0xe6c0f390cb0806444a12ec01700260974397894d127624cc4a1869706fe092416e83b70d1a19941a9846d2435229e416875d114d378634c84ef0d75374631186950d6d229e034806d05ae0bcc01e8967129a0e4416381e70762444a416c3df1be10bd6187875d003e0c3c17a882d0e1a229c6f88967135a0e441db8dd0914f0ecc00f830f05ea20b41798069007600e400a801300be00f41c88dd10d2e03148f183ad2146432c8138fd91006229a6e8c6ef0e5e259c4d6824905ba25be1a9887b8fea22a43f3482d8e1a00e401e824f052220b43ae8df112ce23ec6e8803b007200f443d482d87be0d843ae8489807600e401e88fb12de24ba17ac30f003e0bd424444bb89fe15ca244c4890e1a37c425d86230eba290a25dc75d1be212ea403c883105912261c8870d1be21bbc6f0875d12ce26b440383b71bda184c2444807872219a42e7872f007e259c4d683b7100e122413985dd22953786334870d0e5e00e401e82e9049e0dd414681670eba23ec25d86a90dce47b427e858908da286c2c98749241615da25dc96711f612ec6e8c3c3125d12ee01d8039097617742bed0451f0e065487f44bb807600e401f903d21ea06547bf42f5861e0bcc034801300be0ecc3008623097615f43ae82f5148515f63ae857c8977017c300861307660c3c179806900260e443ae857d09120bd606283ad072200ec01c8015002600f401f829305221acc1218663096e05d417a900920323e6478c8183114d0bd600a801302ea0e4401c82f5097627de4018f4903124252401c181032a3ce225dc72f11aa22fc46b83530b5a239c0b7858f236d122633485cf0dde1cbc01c803f135a200c4b3824905ba0d4c23687f51152218444c85e30e92163424484bb138d15f61d9872f007200f412783df051a0a4449782c50d520d848f688fb08da073c4fb803b00723c54802816b0322286c2be902293ef00ec01f8e55100a159c396889d0a5213f428188510b1a15c450d48a7836622fa403c039007e200c23686650d321aac4f284b7100d21be2638013003216b491a480788de271a401c9ad12ce092416e83530d1a486a300c70d19210c3e18786e10c0200fc01d87290a4917860f3886e8bbf00ec01c8e031b62065473042f185e21b9a2dad2870bbd0c3e72d85b50d36180400f830f100e26542f0803b007200f439288f5100621ee81490cd032a3d7a2f0c03f127a28b430086130b6a1fdc4a4830f100e2654453898500d201b4035862300de46f434d801f0bc21aec404872910f5178601f893d145a180430985b50fee25241878807132a229c4c2866d0c4628f42e7801f1256178401d8039007a0b8c185836111ea25be0e78f432026062484748a78cda173c378838d05b6179417c886790ce220c3f54807861e16d43fb869b0c0200fc49e8a2d00d2004c02f801f114e0b1435d896f04aa0f743328807057d25be4a4803d13520dec19d83ab0806432a453c9490cda184c2e7833b130a1bc41c685e510ca22443e9826b0486091c4d4888985d20f741d8836c861f16d43fb89490d361804311803f127a28b4035806900da01bc00f81e7130a0cec8de830f0d761ca44a481e7130a202443dc03b007a00fc29286e510e30ebc185480980d2004c02f8255057a1994403c4c9018d0c3e3008623007e24f451685b50fee252434d801f0d660c3a2f0c7f7129226544d48db90ff6220c43d82470e6a1a6c153866507d211b4323868b0b66277a187c06b03ce261419d8995147a184c01d801500be00fc394872510060c3c2f085250a0227dc09f892b02623b54833480387660f043ac8a54861f26540f389850cda173c01c803f114e3a5c1878f4b21f212344e085a109790c3e162899500d6005402f82a70cca24ac09d846d061e26a4123837b24fe200c202430f8e0600ec01c803d05c6484c18586e714aa0ddc27e87310d121014404880711062244438887b111217fc32386d104c20c3c79248a78e0619b42e785e310c222a43fa88a71b7225bc4d44db9848e0dec93d496fa4262954405c7310d121d523fbc039007a0b34125828c8b6b16d4036805f0c02188c00b821912c228f401d8039007a1fdc4c2833b132a081c8128f591d02431a3fbc06d00d60bcc1a2803f127a28b4300861312c216d443789490de2007c70d87f7101521be37885cf0cda0b1c122838d0bca09ac43288910fa5202e01c803d051a0a4c742824f06ee1fd44d488a905ba1f9e3f382f88fef01b4034896f05ad16d63008623147a25843468613007e24f451685cf003e386c2da89950e06081c2ff886d10de21c444e889111061fdc3ef87f10bbe26144058e851292222e1638db8901725840348039007a01b416282d7053e090c1248291074226a22efc2db062516d6405803f127a28b473385df007200f419d898503ce25242da896f1115373e32c86ba92df007c4b08e1b0c02188c162870d147a00ec01f872912de373c37285249b9f01b402f8017043201ac00a86e7066a150c09e496f92c21a3401c803d12563b546e88a5507d61cc437d824f05220ddc20291790ea916d619d89850e1a007c4b08e1b0c02188c51e868d007e24f451685cf007200f435386b31d0a0a3414987fb0486093c1bb8883135221ec39a864712de093c4b0892b07d602d44ef84eb0b6a27042388a1292df1d6452a86fb12dd))) (q (q (ReplayFast.packedGroup 6 0x1dce3bc805c8ee31dcc02e47678ee20172008c76700211d963b280108d970f4c0b783550d9e1cc41ab86450d9618fc3aa908f9156214644e88510af10d4e39a835286b71cd41ad43558e6a0d521acc73506b11d2639787488eab1cc43aa45758e6615d22bcc7330af115c639985708ae71ccc2b945778e6615da2f2c5cf0bc917a62e785e88bcf173c2f345eb8b9e17aa740c0491d011dbe33d876e9817012c605425d8e7209726f8c7391be1411602492748feb19e43fa401f8e6e007a81ec24b250940b639b926ea057012c8fb5029809a4822052c0ef0149409e0279206a04b012c92645a58e6e169280ec73d23f1404e11791f29f9b00ec8ef4f87846a47527bfc03b23c90a160448284842f013410b4219809a086210dc04d0435087e026821e887b013c21e4441809e110221dc04f087510e60278438887f013c21f47598e721d6210ec04d043907de01e81f686eb1cf41ba458b8e76162a3a7c7370e9d02ae01c80aa814f00e405341e38bb2078a209c5d7082504ae01d812a8193012406440cd80920332308c5d50c2104f6025813c827f012c09f41438096050a0a0c04b0281032e02480ca818b012406240c78092031a054c039015102b601c80ac8277012c09d45f38ba617ca307c5d50c1d18362ea860c83eb00f40fa41fd807a07f20fcc03d03f107ee01e81fa884300fc210436d8e7a0db21b7c73d06dd0dc639e837086e71cf41b945f58ba617d22fbc5d30bed1d4639b87508e9b1cdc3a6474b8e6e1d2a74bc0491d2d396e3978e5a8b3b1cec2ce493d8cea24f23fbc67b0fed3d9639d92729ec7013491b4f5f807e47c27acc3891e8705bc8db917a9ddf038c7774ef19d860a92777c4471bc93bae06280911dbf024c3324ed58afe05e2207c43d0bae103c3734ec79e4a3fcc0c4904e9d7f00ac01184849d2f03ac2648e809d0b1b543954e818126031a739c25507ba0afa737c049009a0af2733c6290e5509ae33681e704d5396e39987311afd39562ec865d03f20a326c1c5cf0ba2360a3b7c2d50edd386e37d86fd1ad125be19f896e8be3463c2f84e0389ea16a42424ddd8a0214922b6c56d0b9928ce7c29043032a43f22b6c56b0ad9280e0c081951e8127b639581650689268e28986e69343140c373496f867a01f24b6cf4b2036068c87e496ba1ee3f2c26090f8914f012c026833491373ed478181891f2d21c67e69067037a4262404d0a120de06f47ea47ff803600740bb47f58d3213ac35d476f8d3213c435d44ed8d3218c427686b48bff17443468703040e17fa2efc03b007e2682244c76f0fe90c3e2ea88a684bb1c1c6f8417f861e1d74187817f0fee097400f87ff0912177c3728e6e8fb727dc80445df807600f443845898a061cb2244c72f12da24d44c5837f048e1c1c6f883b3120e16c42d985ad12ee25cc4bc847302de13fc923425d8ffe05fc187801f11121d7412a825d0d3600fc01d898b0912162436b87270a49162612a82e306ea23ec19d899b00d601a400a8013125e075c0bb83bf0bbe19942c486e689131f6c47d803f127a28cc376866906761fdc4a6869b0e5e01ac034803900da01bc1d98e5b06c224bc24481cf12d616343a4889b113a201420282c504ca374435d8da3237a20224b5c03912d6271c2ca809d1ea9222638392128fff0c3c0bf801f111201ac179806d068a1fdc34d803f127a1c3491c87ff07221bbc39786690eba26b44a6896f05ba079c12383f905f209ac3f5c7eb0fab220c3ea496f935a253416e81e7048e25ba444c2f300d601b41a2817f04aa0bcc3fb801f111126862b3852892d700e401f84f5097923363f7889e90df0624718425d807200f41bb83950fb60a4449a417f9ce60c3c00f825d02fd1f6e01d803d233d05fe3ae87db00be01b400b817f042e229c01f893d1342017c0368017042e00f401f899b12ce28cc52183e7135a0ef42e7868d0e06081c894910f06fe09242ee927b256e17fa3edc05f00da005c0bf8217114e01a401c8013003200fc43781c90fb61a5c88385bf0b8a16b42d982d7097a12148f647db807600f44cd89671316290c1de82e30d1a081c18583770742253412282c7053e101493487da90df017c036801702fe085c45389a30e0e37c434b8069007600f403688cd10de2542466c01500d6017c09d869700da005c10b88a700d200ec01e896b119a21be171830b07420d7c16b866510de1aea466c97f120e081c466905f026216c44bb48cd920e073c466496b80d200ec01c803d00da25ac48482e306160e841b082d71272234416381cf13a7424c80b81891e8d268e02f806d002e085c034803b007200f44cd89671316290c171820706160e8416b894d11f60b1c7b1902b032a43420bfc70d0676262c416817f0d2e1c343118ddd0c1d05fe009806900be03144a8897f120e25b400a801300be006403785ad0b6216cc4bc817f087a25dc4b9816f016a10a47df425d80da097403582f30689268638383e51be124ee124927a923b09248c048a78c461c244d142f584e6199212ece5b0e1a0c3c01f893d003e09744ac82f50fff1d7451942f587221cbc6f8882d0766268448e824905ba0d4c3ff880d10b201ac034806d00de16b42d885b3140627b44e9816f24190976386830f05e601a4036801f05ea0b5c6e888a707561d74034806d05ae19a42e7803d04ba) (ReplayFast.packedGroup 6 0x1dce410879e85971dcc3f282caa6c70f149b0c3b7077a32b29afc46908ce01ec03c872b06954d7622f843ea6b71b5c29152e38d0e4b8a431c16110c50d260428348a6b3112c3ba53578c9e198c145449f893e12ac3325355829e03f429781368bdb17b4210535382261b9a9a8c0fd02390ca608d8009013d0c76194831d0dcd4d3e04480a6a69b02540bb534b810202e405092950f094d2604080baa68f021c07280c6a68b022c07880a6a68708dc0fc5341847207da99fc2db05f11e6e3c3879b02690036930805d0f3a208409b800d0855379622980e11bc94cf606083eaa677492c292533982ba0c141a65337810a02e299ac225041d4cce2298ef8a6630574185480f8642050230ec773101e1872997c32102ae0d2a866c459219907a60ec81e8a65b09f40fb532b9c2a0bdc748532986f20e341c78a78a64f0abc07482d6a64b0e541bf8391175d4c8e18f82ab04394c86171932106e60dbc386923aa6431cf417183730cba1b9a8ccc73d05d2466298fc09d035d4c1e1749306a63b03b4056531b82aa050298cc0e701954c5e0448176a62b023c0bb531387b61a443aa5311837a3f2a97fc3bf25fd4c3e1ba82ef02854c36347930b8dfa1d52984c3e104aa484c36c8374a60f0f74982c25506e94c0e238849aa5fb498497e5301a49e1e8297fc1310e0a4bd2448c3e111214bf64258552874b0e943a652db826214cc21192daa5f705ac955c1cf25554ace0b792b2a5f30374273929f01454bde086813ca5eb0b6c18a52f38786091415052b386fe0ee495952f18e260f7c3ac52ab87864aaa977c2e90dcd17960f386f10bc94bb6322835aa5d70e1443f48838e261a8c44152e9879e092444652e784960a3a972c24b057d4b8e1258664a5c31c1c64852df88e61a4c26252dd86c61b9a96dc61125b307fc18b52d7a34a15d23b6d2430cc9191e3b68646a5ab0e2c0b692b2a5a719042b852d1810e00ba967c0b5054505ee0b6817aa3fb1bbc8fe52cd8d1e46ba965c66f23794b2609892c7885214ca962c15302754b0e1718372a583081c14f52878e06081c2ff8313a50e0c4a95fc2e306dd4af61768216a1af1a4c86b527f848e0e2493f42a1816a1a4c15046d18da2226295dc2df06314ae63f78314a56f323c2ba52b585be0d52959d1b706a94ac60ac8140a55711cc05a8575038e4a963d88858843b08cc10e48918d460954448527982e605c41b59278a53301d4210528b8a02148a942c161069549ee1d0828ea4eb05a41aa527386c205e2938c155027549be64a8770a4d307cc931c6810bed495e1238356a4a30d841f4524d85c61b9a923c373247709541f652398122033291bc24f203948d612c922584b6492a90fc08b2381486e0f6828aa42b1e9c0d552118a061482906c0eb057d482e2048438817f095c05f82bea41308d410b520782ba0d12901d1fb05fe04aa8fec39d0e9147e620b881700b919f633e874a8c5f210444a45f18c5e17c28fbc08f0189210623984ff10da21cc919928f108215e426281bd0a651f363b987cd041147ce15f82c104a6086a8f8c531107a214a8f7c15d0255479612a836ca3bf46f42ba51dda13614bc84f51d5811e03328e5d1fb025547162d085cca37b482c3a44767826e1e3c3b351b38b42107c28085590a4146c627484750cfe168492851ab8cfe49428d0c08f2089463e04780c6a31b19fc20f919ca30b19f463d518181d6032a8bcc80710a91a0e34185a70e95452e27f858f228311c42b8512988e615c2891c4710ae9444e3348748a21f09241ad50f581d2032a86bc24510b94336204843c8fcf1bc43f350c78ba247f2777c0471ddd428e39a92469eb31ccc9084eeb8e7a46c231bc72f0c6d39561238f589c0701247754dc78ba639525d9c4c71c05280e2e8921e929713e44a549a188e246ca48ec8a7247505ee39a817a915301348f7489d807247722f8c5d30be10a8e2e882a2912f038495548958e0249c2448c7391765134e02784d2911b1cd48c648858e762682416c7391059220e39c9238910306645014803832e200a43fc735123921f60268dc68e6308f469c44bb8e6212ea43bc73324c521ae0ab920290cb0f2490a4863847247121abc73506ad178e2e785e2823700cc08d45fd8ba217f20f5c03503d507a601a81e8883300dc20c4417806e105a051c0310145027e018809e814300c40504137808604da09ac043026904e602181388267010c099411f8066047a05bc041016d02ee02080ba8173010405c40bd808202f2105c04504150836022820c8413011410441238066048a20dc0370835083e022820e824300cc090411d80660472216c047085910be023842e8857011c2154431808e10c23e8c89d0fa11e8e44e87a290bf227443146d191521b4241bc8a910d5204e44088128f8322043e0478991021e2240fc881106d2076440881e9023223440847cb911a1f2a3cdc88d0f351e464468790901b223440e47f3901a1fca3ecc80d0fb11ec640687b08f5320343d4484190be21023d7c85f0f5d1e9e42f87a690bb220c92b47e991221fa242dc89110c92006400885a902f200440b484d9002213241cc801107120864008820901f217443b47e590ba1f923e6c85d0f991f0e42e87c28ecb225c3b247c7912e203a3bdc8950f8d1b4644286d08c8f21fc323477990fa191a02ec77b00b9)) (q (ReplayFast.packedGroup 6 0xa7410754a781a20282a52c07700e6075aa51c49f014d11162038445082d1dfe3bf80a0a943117403e40b9810a02e2a4fc72723f55276930884b2931526e0e080b8a9331c7c2ab542381e2508aa4bc4cf01d6031a107c5fb041d52560c081b103a90a4e0b2946e85130a243288292a677008c00e801500524ceaa49c5ef0c69204e409854ea923116c2658438a91f05941a5548d88be10f2a45c4ad014d522607691c0a90f037424680a0a90b090403e54838a06162aa40c7130eb151fe1198344a8fb18a433a86b6a8f71a9409e432d865a0ccc373544981fa5122a3cc08701ca029aa3bc4a7014d51d6191831b0dcd51ce11d91d0a8e324c4497807ca8df09041a65359808e4d62a36c015003a01f2a35c013003601f2194d295065151a624880a08817102c2105467848218d234fc69f0c1d519618291eea6cb05349b25463822a140c0be5461860a3f32a2fc08b011a1992a2cc53d28b151762f784208173130405c545b837a4cdaa17c033285d10b620385fb08594f8633d93e0a8b3056497b545781ca4702a2ac03901da01f2264c4c909a2199243fc379076e21fa158c6751b650aa615482b10cc9514e2978134a8a3056429e813ca89f150c088813ca89b136421c544b848208e42f9481d89b2463a215c5010ab61492001c81d24c2000c2155449833247fe0ea91ff0239511e22c84d9241546b607b91aca88b021405b480390063c4c0c28f18a85350a40cd81851b3d510e145829101de029aa20c52f1c5d50fe42f886ca87b023c914543ba6563b329e3d41b278d4d0e32e9342a8730cec9e7543781a637a29a1c29126860a3aa1ac4150a4904ce0a380fd026539eea0f8ee7089a3be2735ce7b1cd63a42a19c2f703d150c60a8814d1c1d50be9308793023950b6072942b810e0312a14ce3b030636b2a13c0d9284b020c04f53438ba617649a154238952029a998c34726620d2a73dc22b044e39eaa10c037006a3a1aa0fc45508a23b826eac1d91ba9048e0918770a83b03640708dba865332541944123992a048aa0ad4151b5a06547005415832e5052a0dc01b00c2029aa0cc307279d505e02280411bad032604380c8a82b066c6cd5413a8263ad41128ea4a82708b41138e929193117446454119cca0604721540f810237aaa06c07300e20d32a05c07900f60d32a04c15503ad501e09a88490a9d50160c19404a807054ca01540581b2020c0d8809f0eff1dfc0ea5403820a04aaa00c68518f54ffe2238770a7fb174c2ea82410c6a01e41a653cf8ba617649e753fb88063ad29fcc023014d4fde2ee8e64a7eb052409a53f3808e010c71453f1814e008c09553ef8daa1b842ea85d70a924fb6265843aa7d711ac31a53e98c8a15da9f3c23b05194f962679346a7c713fc2b953e185aa1aea7afc6831ebd4f7e37093dd88d6119429248c98baa175c29c843c8e0703c435d45b58e060ef42ff82070b69231e46388c900f9129625293db88c210829ecc2d327af090435b53c980764f229ead3d51b7e065470853d5833206746cd53d384360aea9e8c6310d6928be36a8469145d4f3e11c81f89bff100c6ff53cd859a1ada777c4c11ddd4f2e1208344a793041c9e3c08924510d5642c928906a94f162398574a4bf117c92f47778eee153a9e1c6490ca20afa9e0c81d1095497e11a925e9027204c42553bf8466086a9dec0ef2381305637786ed18294eee176825906d94ee630892090c194ede2fb823b23394ed60af8f7ea7671ac43558664a76313fc2bc53af81ee1ad2317c62f25722a829d6c6950c461ad29d5c5d50e2a4e929d4c525095a148a317c62f0b622a529d3c67707461d329d2c5010dcd18be3178a5aa597452c2c792caa5734e243ae8a9e8c5f4e2454f92b90c5e4e2454f85b315261a2c54d8761153a4e7631192e08c5f18bc35f8a9727122a7c3ae876115422a7434b85b325e21c1c5498a8d0e0a04c49d2842308524e729d2c47309fe14cc41f883b100e48cc261914b09be4974548462f8d7e2a5c9c48a9f0c261d743b08aa1153a1a5c9788623151a2a6c382862e8d7f4e2454f85ad25711af635f86490d794e8e33c84f50d6922562e88894a743070c7e4539f82aa04f28b8c6e50af616148b883748c5f17442d98a9314b610a4317539d8c1a2a6a977c71325dd4e6e0ab8140a2eb16148ba53998e1a4bba9cbc6e723f60b8c8f752ef8e7a4bba9cac23705ad4e4e174836ca723187c34a86b490f321e43e7538f8b622a829c6c3c10ea94e0611d81fc95334e0454c86ed27172a7c9c4c67718f54e1e36b85050e564e162328420a7034e048c28a9ea70719d431483070be54e063748a9d0c524b8495cc75d15411b0636386c12571280e2148a02a6ff1ce4389937d85c21b9a9bdc24706a54de620f893ca44b076c10b51898dca205491283728d0f1a1c8c4537787b2462a9bac83d25914dce0f9868105154b8e319817f00f940ae14e82088d4b044408786e6897b021c07291c1014e4d1c06284750d4a4b8a175c153027640ac17586e6896b03f408f44b1897a193c25a44a38962128c33247b981c21ee4270481585da09641b947c38f8620529b8c5fb04154dbe00280a0a6db1dec104829501894dae06c8031008603f43b88c9526cd4da6328866309714d9e0ca811ca6cb03fc0c0811c8bdb119433c85ec8fcb1ca43cfc6750c69) (q (ReplayFast.packedGroup 6 0x11ccaa155998cb20a3aacbc6752339565633d828cab2719ec14743a78d0a0e9c3a6559182d254e2ac7c0ab29d602342c5558d8f86540c35d558b8e221b9a421c6770e951fce18a87f310854b0612282c7258154fe3f0953eab1345dc3e75039830240e2a71c03d00760c2a86ec15329c541de86e9077036e3f82979c2c725e5561e23086b4ab0b08f4942555d89d6557427451db8e761a6c8ed52538d36494aa67c69b299d560e11882d6ab031ce43519252aaa7554c1ba557f86ca1992abec61f0d7113a633c84e8aaf73fb484281b721f955e62758475096d55de239816f0772428aabac169212955ce0e79094aae3068479a556f8fb221628f2c3e123c955b634e860caad700fc01e85f6a1f73d24876848d21d541061db8b389f073e0c87d8195208155a6a7882112461559e27a86790b36559623c84b8aac712347be55618ba21a2c239885caabf1a6c1f6555da4161372aadc7911069556612282c72a49555ea2f80aaaaab05a40e781aaaaa7093c1d8555185ce1b9aaa7c16f02d22bfaaa6c37506e20b8c1d844198bba1062590cb21039e2a2aaa5c1cf2315551eaa390fcaa9306247aa554786c243c2aa2c7090c19550e349885caa8301340278610aa7f0f0c150529fa53e13820d4c1cf02d606a23bfc3df246d020e04180d903061dfaa9ec16917310bc6015802d05e154ee0b69539876e09241ab5537a5022252a9ac66d0bc554ce1da92b4882f1a5420b45098a121b9aa98c183100545a68b4848d1f1d1f5e13681ab0f4e1f5aa97d24f0aed54b63fc85770c824a82a6dc16d17110936172824c8c871cd4429885925424a24321835a908310a44208894849b0934a6d425382de11cc851421384a6084c0f1552b82d205bc57e552986fa0dec54444e989d211d425c51d98cf24762a93d40d23a5549604e867304d9548e03b807105ad5486237849aaa3f03bc054551da0763df40ca90f0aa3719cc42e5519847a0b5aa8bc10d295554560d081a321e1544e1c78b40aa23093c17183a106e548de1d09236aa1f01cc038834aaa1b474c0399284aa170e4c58f550984aa0dc2819cb95169a081c59b44afa06642b40c48f72894312842578664a60b0f84982550782d6073c802550588e215daa21d45f014d219ea21808905210bee43382faaa0703bc0565501847a0d2aa7fcfe921e206dc84054b587ba52d2916c0272459491e923836ea9fb06c48724a3380ea01e40eb496d946625b40cc819d1e3553ee07894b0a9f303cc0eb54f7811a4702a7ac097011212e2a79d35302ed4b96147947925c953c615d9045058553be176944906e94ede9db83bd077e2cda9dbcb4d078630aa0fac5f7276e07d2a76d2812481142e17493070a1205cc285891d042200baa75c089015553a633d86baa9cf1f843f8521b849a486aa72d1d5019a02441b954e3820a04f2a70c693058e091432354df88f219e493c522788f2489aa6ec03d00da00ec03591c6a9b707b40f1464788e6191c15054d9849e0a2aa6bd449102953561c682c7048a09aaa69d2f10cb252e2a68c7070eb1533e125867b0cc9533622f84388f5f1a4405a87af0ea9526e1748372a89300940148176a3bf11c42c791dea6f702741cc8f5ca52f13e494b438185ba0e049bd52e38c624b8a006c043001949e639e9278a3ff05348ff538782925122001c0470005143e28793869bcb05446f2440f809e103a7acc4711eb142ae02490aa841f089c107549581ae526a9b5c149292945d60a4936a85d70414175457b8af645d296ac59325a9371e3258dc6a9971a74a65402188c20082630c04b18c112ae25484aa8173035c05c442d88a210b2a29c14b28a550ce1119432a80b0524a0253c780724f1a9ecc67b27b14d9e0a69366a69703449a55371844e4dc23f2c46b0fc9524e11d9492a8bb133c8c0533b824e4ceaa2bc46528b907a611181e8a687192c9a154278306509a44ac68b11294e4633a9390a69303449a4532d846e4cb2407c157101d21f6118887c90cb1cd443252258e2620b2547c62f151d482e0439456845f08bc91240c981ca0322326c4592415007e326801ea04f11648135013807a404aa65c70f277152e61ef939285cf0b9ca5c52e7859a4b9a95bc16d256e0d5a8d2d1a50ea9473e38b86108aa308f48e7454d8a9a016c2a847c381e202b220dc4510bba029c8e0848704be106c3e181eaa9271194a4945178a2e1b9a9e0d3c10a9d0036006800300021e7409b54c98086052c3ba54c780f601d434d82d683d7089c2ee81d903d50ad612b82b51dbd531607584cf231d204607f814f031a047220bc67b0d71001e01b88110eea001c20b54c381de52c2a60c0f109524d3aa5fc1b3288952f632486590515008601f80f1094e01f40108420a35b08fc8d654bb812e0254332547781e251daa5cc2e5005d52de34c84750cf21992249c66f08e2163c2494c6182aa3182409c44d0916204c20b524d8e7a49329bbc2a901d2380a368d1fd05b61b428d7c45b08750b060ad81d685730b0432c82b896d716c42d98b6a9ecb4ddc3d888b3235d12ae39d84ab01123d94a2f54b585d247923d7c7af038d52ce073918e8f5f1ebc45854b181124702a57c6d70e554d460a39350a95b151409e54ab82ae0c8409d54a9818e16bc0a0469f88721a7c21e5353822a4d4aa53c081294d461e33f9186841f) (ReplayFast.packedGroup 6 0x50f2b2dcdf31db60a7475256598d76595e234962aacab59543b08d90acab18543b08d8aa60311cc98056538ca2196435b56518d3639cab27c0f32a311f463e887dcaaa7554c1b7564d8ec2293ab25c7f7076159262809198ac8f435c42a5645949e1d8452a56438ebe1d745245641860a0d12b1fc6310c6601f2917c699009e012423a922eac7b1a743879540ac771a6432784c70d6955163119544a8e700f4a3956398552380a3d7c3db0f5d58de3868884a9cf029c056867b28bd4b1608292c4a943013ca50525785be0ed4382820706270c4caa85215a29e3e140d090429c170e1c04e92151c150a9618c94e70549382e1c3925690ef11cc43b8e0b2aa158d60ab92f6891321fc24494d4a24f081c893553f8772443c239824902de55dc2bc83fd2a7e215214fc68d053d58ce338839f0e914aee1e592baa2f311cc93a9179098922ce0ca8f7686b713fc45992ed06b622ac31fc63f0ea9167e33b859eac63116c21e562f85ba1bbc93e562d8c262252aa8c701244145ee39d865b09065542761c6fb1015127612482a11d8645ea1abc24906ad125624e8639092958ae2ea85d30c6958a61c48671048e1ff4451859302da1d243638358ac4f19ac376858f0e911de62e78735048e1de2975c6110c1e1034a66429f879224ec1038ec3053d21ee16e92eb070a1bbc43d56258466085ab11c23b03ed588604e8f34ac3f11c49804ff79fee06dc7cc561d8f4e228ab0dcfe521d206dc83d561984664cc231ed24f22ee15d42b9863d0d921d52980c5910aea4c048b952218d164882b0bc5950cde47f2b0ac089005d343e1d08d0eac271a441e287548a131cec28455ddabba2b341cb8d169a1f0b8ca718d0e9bab01146ea56118e6a46d2a70c3c329c1497634b925ca9db1b3c2b952e989fe05bc2bc51b582de11cca7687fb10aa4ba43678578a21f05bc23991b50f5648cc8c185790d9e443a687cd0f2a214ee634a93b8ac1f117c21d50d78b9e435a973c67b25cd583613a93bc9a1f343c91b558381d20ab4ac1560b87a22cda136c0e301ba09b286bc66d21ad58261c38bc886af0f3c1ab56078d360b34af355ff8b7e162a617cc29079a30ba130c64504c153b61249542a8fb164c1c591b8a4f319eca5e86baa4cb53b429952318e0221028d2d53710a9465e3ae8d889a231a6c8ec4d0f86d649e443381ed24611abe35786649a1b1aec23486349a0319e49294cfb8b36465a67ad1a5097533ae1e19264994f18a435e426184c2126a638c6970e0e17c25aac08f02e917c633a862928fa399c2f8928d0d692b1e9c48d0f2bfe4e246878ca718e21bbc563960716aa16c42d68cfb1a0205e40b58593259633ac2d083ad2171329e56393891a1e2d543ae8761039e344468685b10b5a16cc12e8cfb1a0233d419d83b302d6164c93a8ca710b204c40e25607a7120e5c687560589ea12c2a42c46929093d662c88673013a3d62b01c59324e95806385855b1ccd57fe3ae8d10abfb201c2624dd584463752afdc081016d57e60a0813b0e161a92a22c463007e01240748550a6d709fca615293836e034c9b59293288957de2388673013a126422687f8abeb056c7bf526f829e03fc93755f38d364e8aaf6c2e30e7a09541b994bb02ed4c0e0118071025549d627f91288ff31644981456f8ec21d7c9c48b112bba0ed416f86f90ade35fc5cd92750ff21fbc18a81312bd915be3af876127122c441da834f0e3a0c342b7816d16220fa45cd8179039e543484b51238b22448aaf3c6792bcd57c629485050841124e4138492a7b30b4c9ec52538e7a494aaacc3932ab110662288418aa2b0654a8a54ef84b253baa94c37f2a51476639d91d8a92b0214a4a557d8cea55f2abcc6792af1179633685e48da31bbc36855ef8cf21ada632cc5118ca10a462455ed8b5235baaf5c3cb167157a68c1893aaadb1c3cab641c58f620712af3c4f50d7549fe338927e83bf077c10f55e58d2e4e8aaf1c06d00d60d2aa8dc5d10d16546aaf0c61f0be956ee244826ea4eb0b7c1e59274a7d30f2c9f453578cf6533c12587f7059a39bc35b86bb2b764d5aaefc24906a557761be837f16214ad61be92b4abb70df41bc8aa8abb3102421052eda30648cc97655d78f224d429e6c67b0d364f32aeac69909b955f634a957caba719bc3348ad48edb1a643b654078296501aae4c5210a461074ae455d18a46149c2b28420a5db4bb42bc485d8e6a1a44124885cab9f573c0d3819f1e95573e87e819b1f0957360988bf4ab97090435e47e584821f92ae4c12900f9571e813854891674a2445987fd0ed613fc3aa863d0af1571634d82bca4df49bc08f52b582da4ad2ae1c16d2a0b1644a8255a78d32569aae0c0e30ee156fe12582bcab7b193c32b86b6a42b48543fe55bb84764a5aadcc4f50d7956de80d819f206956d605a92deab67093c16b552d8d361ad29f4c2df0e6605bcad0952d27d156c60878142ab5f19ec35b527da4fa0d4a93fc38924fe49f693e8748ab371a54acd55ad847a47d2ad5c16d0ae54f6611c94bd27b156a60148174a5a7227c44c92a1249e4b4aad3c4eb24b956963528142a9db53b441f55a3857208d48f9559b8cea566a9f4d3e906b5546e39a824708de546a767c6450c823b3c44655a187960b7c0b786428ef319b43bc559fa97605d2acec68f0ea9566e30f86b6aa87))))) (q (q (q (ReplayFast.packedGroup 6 0x4dac43d83aa84d709ac3bd83f52caa03bc43fc27f26d6546498383ae8ef70fd46cc86530dc6174c32585d91d9a0e441cb8aab06164cb435b426b87ea09ac43f877a84d709ac43fc7291a1921ee983951884d709ac12083f50ca6174c32585d527fa18d4b2b83a100ea52c498395190d7509ae12083f50ca6192c135887b2cae4a4435d487b9d5209ae12083f50072174c3bd833b067e18c443d82c501de21fc4b7929b059a26344a789af27be09aa43dd43907ea00e4329865d0c960a2c35d93df01e23a9c4b78b21058e39bc4b4477b8482194c37185d30c9617649fe965706164cb435d43f58baa24c443d8a05066e1dec18383f529264eba1fac5d90ba624c443d8a05066e1dec0fb830325ce366476683f51db14ebe37085d30baa5a3431a4ed987d63b6a3bdc93110f6281419b8d990cb6174c32585d50ef63b6499c93af0c6a595c23284b72a6e304468b8d4306f658be6d68ebb091a3b02a9bc65b0c9612dc9ef8dad1d763b0424694158ec235029efc37f072a2f529d7cdc31d223b341348c1106fe2f5276cc77b126221ec50286e31db20c2a93dc6530ba617542eb846328ce4e8c2104ed992620eba752c4650c693796b2292968ef724c443d8a05066e19742e9864b0baa0a44182877b27be18d2686c6e10a4930663b08d148ef71974325828d059a24c443d8a052ce6097c1798d99061a3a447528e6b03d207643dd877b041230641908edb07860edc5ad4c198daa1b8c1f58334940b366432e864b279e4ff476c83ab140a59ba43dc9311b32174c3259439067a0cec19f887b1832097c1d5966f072a3b3473f86312d164a6c0f3898c983336644989439067a0cec43d865d0c962c8414682cd2cd621fe19d8d990daa194c32d86e10c961754394968b0d66012c024804f131a29144b489af09ba152443f89e713fe54dc3fd4a2f8c9605fc5174b2186763664325894f07563044b458a05a64a3b3243dc6530cba192c502887b051a0eac60893251d4e1aec20180f51cb921ee2e980f305a20b541d58bad181230445db8bd5076e092433493252c5e21ec6d68e5d033a59c2502c0cf00ea1c7436a86e30db6175412f83ab2cde0e547668e7f1b5a1ca401a82651d8a3a9c07980e901ee0b4472e8ddb1d823d8c0a8804108a63a5411192fd1bca14ac260840f1d7924c66cc89312d223064686833b282a24c460c8a0505aa2c82502c6530c962812686c0750cba174c32585d5281a519c6e18d0d16420b5493d4d0d80e6194c2e9864b0bb2097c0fb8e9104ca4ebc75a4c19ad223664b2d825f2a32306468682c72d1d343632985d30c96175475a82411a195a3e63596698ec231a260cc25f2a3236642e9943906760cfcb47896712d2318c60c963f2cd15a3e19f833d1b32174c163968f1d6a18c494d568f8676366432585e1058e2634b458eb4a82b097c32e86e30ba60ec41b98fcd282a2c1c31785e11555596e32e864b2cb600f4035894d05220a341d0817f24d5596e4988b2112621974325965b06760e841488307282a5a3ab2dc9312d22596c1908d990cba192c9e79343051a0d8411e965d27fa18c419f963f28e2073c47e565d9b8638bca028e4eacb7366436a865d0dc6192c4538375246e47dc9e7828d2ce608f419a815700fa49ac3188edb2cb6597459c56919262197432594b52d222c8416683a1279e0a32b48c25f296a0ec419d9651039e5a3eb448b10aca32e6c9eec761173124c636a86e312620f7498394b5114e5184b2891d31b321b842e9864b0baa39e4120968b27ba18d2b46c46b0a495a2e19f92e2aca3194c32582d12ca25a1e07586ba926336642e985d50bb224c412f968700ea01cc0fb968b28ce0cec1d8968d1b4639741348e50ad1b194c325964f01ea1aeab45c6530c9639e4b2780f50d715a1e12f95192d0e0ec418191d31b46395c1328e50ad0f474c6d18e5d04ce395a498d68706ee24c2b43d6870cba192c5888a8b052250e4b44c761161d5a1e32e864b12620ddc1cb838f1822326c148828f060e5a0c6fc81a11b4524c64989681ad065a02b42c1f706060a3ab41c16129f15a06329864b220d24c66cc865d0ba6192c2ec8e791cba0904b4083a127fa24c40fc828c92630cfc6cc8e790482194c32d864b05aa1acc0bf963f23a201244b484dd1262373405a89e6ad030ec4608833b0ec2303ab3fce171b9606dc718567d846a0862437c86f1bf159ee1188f62acdf174c6088c9b1a2e0decb378e7eacf30af41f556758ca6192c35d56598ca6192cb2c52a3894e108211bc5d30bb200f411b92a303ed14fe2ea85d70a7e10f2b2ac6530c961ada6ccc6130ca6192c35b9675047a366430986530c96175435a96552cf6593494b83392cf15956b3a85d30baa59546c4567b948a185452856798dc2174c2eb926b281605940ae85250a4659de2d08420aceb184cb354a2f8ca6192c51786b49b33184c32985d30c9617546c58a5714aa364430a8d930d6a1adc517c33d145e03dc6cc53f7a7ee3942b39c65d0c960a3416682d31ec559c654581e7160d59be6c581e7182159b67748edd091a36dab35c5671d0959a60f38e90accf08d47b1560f8baa175cb0756658ba6176413d87eb846e07da17cc32f057d09ae16e86f1048e079c13587eb05f1598e2318522acc300249b3565f897e032ab2ec1bb036a37cc727943d821a) (ReplayFast.packedGroup 6 0x4cd66da932d1d5924de2e985d900aa088c11282271d0e3ab47739665265a1acc49b8db4846f055c0258075266a088c1128e87046e3ab299ac0cf00ea0c84768830d008a1f242e985d50ee214fc773946728721ca47438ee303b2114c8158ee101d6378a09bc30d1d3a01143e4879900661b5437186db0baa389c19a814701fa04cc09b852b2d2e3ab411295c100ea033cb47840f0ee2378c76e8299084e4cd2ae0d68d2b82378c0db8e64ad1f1b5437186db0baa01d406780eb081e5a3c3b8568dab82399406f81b10ee2390ca628ee1103a5a32ae0c5c30b8a3b8c77084532b815a5eb458de301d20abc8fb8e4303625a568e98e64ad1706dca6ed6831cc94c8e11e85d50bb2086c9918f63064a0ab41868ed11c4e378c0e18132a8e701141138770a68701140218e9d064a389a49bc1191d765374419809b0c961d342008e6502c203cca3993cf24d64d0c743826905ee24dc971547381e6058477086e306760c2cb4583f528e60b3476e84e5097e130487a8de2a9bb08f44238ebb0dc61004732816101e6471ca6e950128e6528438e87291dba3b8c2aa852b0a5e050471354a18bb2174c11c81f70ca6507c77386b327c23b84a39968ca83f4ebca0f844b01ee528476e542ba856378a8d6c0dd01a23b846f1804923595a4e06e8ee0ad23056ca7c47cd808a3a1ca1081d90f995a3e770968d888e3b7229fc443275e112c29f8edcad17110c3bd8e7aad0f021c9de5673810e0292b38d66507ea3aec12f819b013d59be2078edc870b0f0460d42f98ca619741c282f92ccd376606980df1bb1372e0db8dcaaa9f553cb35c1b103663722b2dc049009a0b0ab2cc3bf076a2d6ab2ac6530c961aec07a92e2ac8317542ec82310435561e07382c0aa9f38640de8dcca9b700ec2ec85d7011e041c01750c7aa9e536c5394ed9848e49f23f3d1a70fcd36662af8140870b17542ec8383846a086a102c205073a0e0c68b420596220e145664021840a008432985d30bae36649d190c71db201e4210553d80f201ec1a5553780f201ec1a254658c9631ea9fbd3f71cd150ee25f90269db3194c3258e851db14ff611e865b0dc2192c25c852301de47d2999d33308ae115477a5333a6663bea252c5d30bae12929fccef90bf63a829fbce530bf639e29d7c45108ae3b8a9b1c15d2c814cae2ea85d9277d49ee21d8edca18f0594329864b0ace3b66a8086b69b33081432586530d6e08f40108d9902ca159c1a54d99840a192c32986b7047a008436a86e10e560d2c0ae85249b2b1b544f68346975b172c7424a35a7ee39e24ceceab017522f6370872c8a5b47bc2d093f8840b3664394871d0baa00842ec82410436184c93d86b3175a008436a86530cb61b842e985d50096012402788bd133a28d452284dd0a92279c4ff84291b2a3ba474f8de71dda38a4229820501ae14b4a6490c7116e1bb43b14bada6c64ebc0108bad0baa1764120821b1db2474a5d6cbad24f61acc6cc86310e524caa9d7cbad24f61acc6cc86310e5209044b38d3926574cac2e64bada4f61acc6cc863104820084329865d0dc6192c0ae91f52c820b449f0874d07da30b45d68c6b06da0e5461983b51d6d4d8e93d8241004219743718295275e01c407993fd2c820fb41b693631cc2100475b53fda4f61acc6cc8729275e03cc2e6863126571b842e985d726554ebe14a927b0d66366431882410dc2174c32585d723ea0b5ca0092e302fe05842b6932bacee1cb293dcd990c621ca42ea80210bb2090410d86530dc2174c32585d70d76579c6f084fb0842583c99593af24f54f7e2018e64a75f00842ea804b133a29144b493ef040e27fc7518e1f0a5e3a7a995c5d30bae366431886532bce108437082410c961aec27d865d1cde49ee8fa872c9db3194c32e864b05a25a1c15e4ea782ae51b4a554b39985a0efc59c4de5848234e4b3a4d998baa174c12080210c6a01e41a54d0d87162f52498d46b238121fe235877a90df21bc43dc195030637da3bdc23f2c5500869c480208e07192c32986b487eb174c2ec87ea84d736d42478ee080431c0c135802114ae0fd46cc86530ba6192c2ec86b70d6a08f49968de50672057464d887b28751c0e135802107ea1b8c2e985d50bb209049fe8635164201d42358703265a1dec43f830a8ef7295c9e493390dc619741b98d170dc2148458895dd1c7605b42cc8d7e8e070904b2c426b8042295c1fa86530c9609acb4580ef0e0509ae010833b193650e41fa8d990ca6192c135932b12623b32135c0210676326c19f833d14ae0fd46cc86530c964f24135946510f6008c35c877b01e251b23bdc07509e6029a135c65d0dc63b341b983791a2d00861fa8d9904d61decb358d9907ea09ac3bd833b067a057401c86e10ba6175c31887291a1a148401084212cea03bc43d963f23a201244c6922f0722279c7608ebd0982376a686c15d23de008ca369423161f03bcb3a477b8cba1b8c2e985d51a1a090431a933900ce4f243bd83731c761d8468a953d161d3436329864b1a1a08f435b4d0da6723b341cb88fd0ef7197437193c906e65772135c26b0ef62c846868ea58ca6192cac34d0d84d61dec1fa86e10ba6175c210927b27512c862e985d504823a923bdc26b07ea1b842e985d7067a0cec19f80212cea21ec3bd84650e5228169d4842092631adc43dc0ef04fe)) (q (ReplayFast.packedGroup 6 0xb5c6ca9307075102c605e8ead01624f7a09bd4bf1bc502c605891d301da36d40d183f08163058405e8ead001e1ef40588e9d026e4a542b1820c8c3703b48e94563884a027c0408de308b7039c8e944258ba6176412f826526823a1a05ec0bd29b90fc62df8ee4817b0fc46f184251b6a020400787bd01623a7409b8045017a4a54019814d2ce2065474382230eea1edc0ea81bb1da2109eb4b81b31c4e545c721442587e2378c11e800f0f7a02c474e8137008a02f401985d30bb24cb40778e870446109413f936b05ae390c14a808523a639940a681b30eea1e1c05b44258bb2174c9968e8707e208f40588e9d001e1ef464a81190ca619743718ebb06160bdca19825f277a022472180ff0316046c0a681471cca389cb27886b05850fc600787bd01623a7409b8c95009204fc74396831cca05341f88039010e48a407d96731d760bdc0cb811a87e302c474e800f0f7a04dc09f80bd2d0639940a68c95252a36d40ca83f104be027c004811c87e33a1c11180e9047a0b5c99382951da21f3418683111c4e055ca80825d0782008209fc049047a003c94a85d30bb200f49e781f7265a0c0c179825f1b6a3aec0d08329284a051c721943d1c4d04de77085d30bb2038c06b80dd1d5a378c6da9673265a5a1c75d8e8704be50ca058c0bd1dc208cc7b180b101c6035c75682ad1bc502f62218426816302c499583251c4e051c18f8ed1268600cc930879d2646186a058c2331ec60a54995831f1da20c9471385d30bb202c43ce8789026e3ab41568de3038657ec05e8db5097e13049968edd1d0e583c1158ee6826f4cac18f8ed10ba608a4743920506060fc475d40b1a6560c7c76883251c4e08cc7b1830d0ca6197499181331d5a0afc0dc81bf045208b47328e431d0e3b9c073881d007a3b748f593551dc5003e08c86e10f32003c9958325063e0c347138ed1026606e473285bf0a4d003e08c80331d3a011409b813f1c4e051c49b85630ee2003c77080dd1b3236d2007c00f1d3a04fc7138147126e00cc02285630ee2033c07e8c61052a033c3cc881b08ce116c2348ee31dba3b9ca29852f0bf602c4218965f1bc5003e74e813f1c4e051c49b8033008a158c3b880cf026e04642128db51b32003c7704d998dc6174c2ec80e301ae03847568de31cca08f4996967302c2471a007c13f0ac6389c74e87c910363184233845b08d23b8c76e8ee70a5e4dc42fd800f085d318674e813f1c4e051c49b8033008a1e642b1877101fa1b5437186db0baa170477193ef081e3b749aa945306223b44b4b8ead01be5a522b1c5d50bae110c213856310ea3b9c2258b71a7da3b7243ac2410e52595a2b1c4430daa1b8c36d85d510ea3b8a212ce9d027e389c0a38937008a00cc36a86e30db617542b1842500f205940b08ee31cca03643b8842710eb11249f7966e8ac71e1403a80cf0ee2109c07580f51bc639940db95fa884f174c2ea8e7b1dc1109674e813f1c4e051c49b80fd008a00cc2b18ead10ea378c06d877108861e6436a86e30db61754ae081350a56103c76e8447084e109477084cf16e121d606d87852b8257ea2b1c13f1c4e1e142b18de301a25a2cafd4563826e158c11b8ed08ac73a7409f8e27028e24dc02287c90f3200cc1888209026607640df8e871c8600f4a5094c52d261dc211bc23d055e0d1499383e523ee544209fc1370f0a055c43a8ed1027e31847568d99046e36d42b18de3055e0314011813a846f1e1443a8ed1027e31847568ea7088601bc6cc8157026e54040258e9d008a1f2401985d30bb24cb474381d90446082cb1f8ee70bf63b7422e845b1dc63b840a782370ee1158e3c288751da204fc6308ead1d4e110c0ab81372a023a74022803301a205042b18ee3029e40aa753cd99047a3a9a6ccc5d50bae01d407480f701de378c7708db5269212fc260927a98c3055c09b8e9d008a00cc329865d0baa175c162822518c20af409d80231b3246b403a80c101ce03ac21d8e651dc23b740a693fea35b055c09b865d0ca60b1463082bd0276008ca544d99819e038c06384cf1dc1318663080cf01b60354a158db498c33a7411288751da2055c09b8045006631848d694390ee2053c6cc8ee2a873110c29f8ee704823a9a8d6ce9d008a00cc2e985d5235a1dc4221853f266b519c77351ad82ae05340eb8e6498c301a40398075058a59d463093de827f055c09b8e9d008a00cc2e985d5052a04fc75682250532378c09d8023018a01d406780e701d63994770814d0ee239ee2298e7b1dc61ca4a334875827e186e1fc8eac827f08f40ab81371d3a011443a8033069604fc77082370c363b8c0a78453205724dc3b8461b8e3a23243948edd1dce39ec2fd82270c3504fe0ab823d06961b54359935f01ee3a14a36853d027d08de07080dd1cca08368e18db4826f3a7409b820d029a053c73285c31dc508361908ed1061a1f2401985d30bb208dc49b91ad1dce14fca39820d03b23a1c01e93cf047207dc18192371d7640ac6f180d501a24cd2815c04b0baa175ca1e8e4306a22b1c2fd8edd09b21514220420da05608341048de30bf60a5406584d91db946b611b83211da2055c025830d008a1f2412094391d0e076481582091bc60a5414b80c51d5a004c043946b1b6a110c8d68770a87309042e985d9007a50e403e965708863b843b880dd01c6) (ReplayFast.packedGroup 6 0x39a426084e110623aac05c816902d6553c679940321ba0e8c2d880210eba35421a4c0d7015e175481390cd097e13842a288312a9e0d22213c26b1cda02bc329865b0ba6175c210807508b202b426e8e692802109a05bc26b0a32147c05b87028c2f38c46d1886f0322147c73a45638ac600042df861708ca3a923a8c52f280d109e26084268c2f192c32d85d30bae108425c80f50bb7075c253c03f0dc2174c2eb807900ee018c0388163094e10822dbc65b0ba6192c2eb84590842132c25c45638b7e15362e1854c894f5724253454d81da1b841608522894f1b8420e852302b651b40954427884e34842c98d1a884f16442ca8d5087e3056c8e142ad8ca6192c3bd86ba84d7174c2eb84612545080e0aa92f68403174c2eb8089095a4a64a45400d8096043405840098012000437085d30bae003423084a50842148c25385cb1bf239d40d18da2801b0024007800c8273409c2d790cc801f1b842e1800e826f08fc69c806329f1003e2df8522801b002402080010cb6174c32585d71bf239b406b800d08c614644649459084239d48b68e691c32121c25c94f5034a13040a380fd1cba029472b800f106a1382007c0330ba617643c88775023e088411482f303f23942006ce6d01ae00246fc80af0002194c32d86e10ba617542eb8e71029e003425f84dd08b24334210852b0a8a16dc29193a91c32008476a8da301fa06840408e5d06c239842ed81c30f3500367368e7108a600246fc814f026e035c00086d50dc2174c2ea90271cd2130400780b1021a152470c852f1a8a351c05b8e7927ee185c006830d265502de37085d30bae1194502400f800200246fc85d30bae368c0d18e752cee119438140098002147428f80b7001239d409b93c9001e368a09bce6d1ce202bc329865b0096013c40e8e1909ba272c73440098a3e196c2e9864b0bae056c0048421238612e2004c15b001102de28f85d30bae118421084a70b8a368c73a800f834e518472e4001801e381c1008e43020e04dc6f180b700023b9432d864b0b861704a2c8e650966389c3e681b7278e04e2100c1371bc602dc2e185c1119239947708edd01a606cc22380b909821e2c41c84e4827336d409b8de3016e000477285c111923b841358edd09824d2a09bc0b700023b940078e070092536c72181370272389c2e18e650292158c1008db504d6020a100c1370c96000432d84b328f104e60078e0707e202da09bc5c1016d02f63ad8b84816f14fc000c0010b7e3992004c07503ad00060078e070baa175c28d8ee30002110c229844916e23b82000c0010b7a3b82000c00f1c0e04dc721851b017a137c0078e07027e378c0698ee30ca6192c1018e270ac600043a886b48003003c703813f1bc602dc42280090f1e000409a40b78a9e3b8a004c0410baa1764422884b1d561e3c9308139026a08841868009043602dc1008e9c8407003c703813f1bc601042ea85d90096054c97b93c90a5615146da854d1dba00c442284c10eee206475584312692088414a820304323a7209bc0bd001e381c2de85bb1dc23b8c22980e1026e389ca018305084d04de09b85570a9e1c7c3a88ee6826f2114755884d001e381c3cc94191d0e508402e8221044608a474e8ead1ec60ab414a81368a9b174c2ea854d0a9e1c7438f8443266902f600780bd1c0d207636a86e10096013c2a4481b80924b423e6c00f1c0e067ca308eba8f7b0a341d847518baa175c295852f291a3b7230ecac719fa10a467b4563801e381c0d881b71c8604fc6f1453f8dc21482213c4011d751096082922887e30414a28413f8092536a090c5d50bae58c205ec1510a363b8a058c5d90bae00e4b0a409f84620ab47b1400f801e3ab49ef85c50161003e00794dd017a02c40ca81991b6a5304772400f816202f40078c9502321b8c2e985d9013e36d401c8089265a4dac7438ebb06160bdc0908e65029a046c07d80fd2452012c71341218c964daca6087510d6608f40b0926b068a233c517409f816203dcb4a83f1001e4a5409f8de30102027c12f80b101ee08f41fa8e8705ae0a543598ee7045604843cc8c950066194c32e814d023603f4713853f0eea49843c3879d2bf64c8c21382c2827f0fc409080b10d663b9c05e800f192a012409f808f1d0e08acb418e65029a0ca408d825f01f603f49148e2700d6388c29f813b2b060a5418687cd1d390fc605880bd01a20fc2090c0b101ee048406c9694824302c405e800f252a048404f808107e353146f1420d855e47da090c2f3279e3a1c05886b31dce08ac3cc803303ce04840a281651dc64ebc38f861c82430bcc9e78e87016208f435981e71dce08ac3cc80330ba649ac38e8e850b9639940a6861d11d6507a05ec0b1001e4a54721820d1b6a06241f88ead02421acc05e8ee68243003c721820d1b6a062407f8c95024102f600792951c8608346da818907e202f475643f181b61094a1240bd817a39941798613016205845d6926a817b390c1068db5031203fc058800f192a4a540a6942707e2046c12f84251d760bcc756823d01ee1acc05e420d9c86158c1064799808a4d0c9958e9c8ac702c40078c950b96172477188111dc90fc607f800f192a062c08d82f305ee4f3c743420d816203c472180ff001e32547329411029a046c17993cf1d0e0bdc75d93df1d5a08f4359827f017b))) (q (q (ReplayFast.packedGroup 6 0x425286171c1a00cc3bb413980021294004846128f25072001c00103d21294004813903d200042529333001a003c0018431001205443c6878f0c32017441c84a50a3e139c706478f8002129428f84ad1c1a382426094791b891e360f48001094a4ccc007843100120544019805d10721ddc27386168f0b59840504619806600d401886191b3510c6022820f27e5000e00481510002129400184310c2e138441a877da53a526230bc52b0012054400084a51dd2011c2978e2b02ae4bdc723854f0c2e38322a7c1810ef910c600084a5001204e60678461283a021ca45400382a2153c42288190006038406f84611dd23ac4218809f27f1000e2a7884b0b6e000c774400f800207a42e985d7001d00360048151000207a425285d30baa175c77c80e1001a409c22c90cd097e108429584870b6d00360048151000207a4252800d1b863be407093331de6011c0188771192a147c3bb8e150a5604e49b3815701f604f2006cef3008e002400081e9094a3be407081512666147c70a80330eee1dc409c8c95001a4d94727477d81fe50ba2b1c0010a3e07a62b185d30bae07a4000477b8ca619742ea85d90466086410d91e7063e03dc90645638ac6002230cd4191b4d185e295852f21ba38aa17cc1b305f1176e2ed8e4b030238422edc187033237da212c04b084916de22984e1254e153a2b1c1c90b9902e60d980b88aa7037c06c8daa8a9b05440a48e2c8a8b14bc3bb4045808e011474f44a784423d8c735446181c250da213cdc51c12383417cc4c10f7104e677d94411de5046e5688d2d0b263492072ce611ca2027c72981d901f6021c0728df90daa1b8432e86e31c32045c19a831126d64db472e830b06da1e343dd82f72866046c1c38c6c8013002400085631b9a04e42e985d703d1082612091f482731c0c23282ad0e52174c2eb84650842121c156871d1ebe39b402486530c9639c422986bb01d24ff497184ad028a368c2ab80dd255102de2e985d70a99003e22c967680130004004800f0ac602da09bc75d15e502de2ea84bf204e1b5437085d30bae39a42608e6d08c2129413584211b46121c01880d1294e1e0494e81370a3a39c422480b71c32152429794c902962bbc11085530c321c74b158e78816f1f2c6d180d1006202bc05b92c51cf20c3435982f91cae394c14c822504120764a0c8e50826f1b842e08522801f0024000800f026e39a409c85d30bae116421084870baa433402786e11cda23242a28e711c32114c21393a927920d247184427890e196c3258da30972529c28f87812bae37e209cc1391cd104de00085d30bae04dc0f4c4610bb504e62ea902704d612942db41378002175409c865b0ca602bc26e80010e06119401f88df1bc9003e00480010ca6192c00781e9026e171435a4137884604dc06880d5084e09ac3598daa884f174c2eb8465084202bc329865b09ba36ec25684a711be515411f8235084e3ac414c8ea0826f175c2e984650842108c0578617026e1df4040877a8efb02bc21181370c2e174c2eb84650842121c05d8785252a02843bdc4f5084f174c2eb84650842194c32d865d09ba36ec25688df094e2a4c2139454826f119401f81368c2f119401f82952cce185c7508299026e3ac230bc5d30bae11942edc4f5084107a62e985d71cda1184252826b0842368c24380310102034405087810efa3aac05d829503d2599c729829909c71acc72b41e98f22203473c80b71ce214746fc93511c3207a4107c325265507a673c844b08464fdc7298431053a14ac4078e60816f112c3e586e10a96148ca0c8e510456532470c8105258a52ac18683251cc2083c729400f8012137c32d84230ca602bc26e800f016e000473a85190846174c2eb84e303d21536232967689c739c421186d50dc238642a4852f15bd07a62ea8ae50ca6192c9fb86b9064a590205bc001016e03b42df85da816f000426f85bf0ba6194c32d864b0bae07a2007c423088e002400080b7001e138a20ec6e10ba6175cb318420801f163432d865309be00042e9864b0bae003c0f4c4b90842119435a400f8002163432d84230ca602bc26f84dd088e035c37080ed001e162c570841d094e237c46d85d515ca174c57186e103d2148c2b38ae71642185472741e98a3a07a4724441d959e02b42c7940115d107a6076803f090e10742709455106a08843df94c91c2e500ca0c873123ce0bcc1828e351c7238dc71d826303d1003e32d84230ca602bc26e88df2792003a271c65b0ca602bc26f84dd01ae174c2eb8e310a9a003470c88df279237e430b84630842121c9a88793103e138a30bc58d0dc2148a2a6c0d71b460204247929f0141109e11a82bc816f196c2118653015e137c26e80b70b1a1b8432d81670b16109ca328ae8884f163c57040b78b1a1b8432d81670b16108c32980af09be137422380d70cba1b8c27088311d5602e4a4a80b706ee0dcc55f816f15c102de06b808509c220c475580bb052a516c41a879102ce196c32980af09be137432e86e3016e109c1b98e211d6e3b141f588110b62437470044278b1a196c325842709722b3a213c58d0a9a02bcaa78e71102237e41829402816f170caa78e610a7a203a004c0af0002194c32d86e10012158c718861704d639b406b80b71cea162c0c9818d1cba37e428e8e7108a6109c243834909ba) (ReplayFast.packedGroup 6 0x4cc02b85c51c3104ce2e28e7080af036c068800300a6015c00085c51b9a395c73486b3013e101c29793f7278210ba090c00901ba000c736811d8b7e03fe00084150a7d02e600480d101ba17542eb8121088213646f44009801236dc0018da30002105437088c900b316fc29040099b3a000c6d180090a5e0162004c001080e00246dd80031b46014c00085bf1b7e204c02cc5c31b79002600185c51b45000e02b800101b2034c0018009283a365c359809f1b8636a402c8db7080e17ec05c8d9d298a367c08181b101fe10bc3b993f481ff01646db852f0b8236f205cc0d90012000ca0e86b31b86034c6cb809f1b5201646db85fb01fe0124a1e80b881ff00042e985d5007a047451140b98012036400180d31b2e027c6d4941d0d66370c02c8db70bf6197437185d51b3e03fc6d68373158e0d4405c411d8bba369a07fc00901b2000c0698d97013e36a4a0e86b31b8601646db85fb0002174c2ea96651b4e17740e98b8a817336c4157945c8013000c07080cf01721184b3980871d8200241f98ed281f7021c00440b98bb2000c2e9932d01a600042ea86b327ca37cc6e985dd00b602e407d887d041e377c6f58de70daa1b842e98dc90a9214bc0dc8b7681f7034c9f280b91bd6016c6f3800100061acc6f985d90ba64cb46e985dd0daa17546eb85fb01f61cac6c040fb8d661c7c6f940b981a64f9402d8de70002000c3598df30bb2174c9968dd30bba00e406785d508ce02e46eb85fb144a154205cc04d0aa1016e265800c80b31334006400f8dfe0b7c1ad400d8baa175c8d74009855e0312001c0df1bb2154c07093e51d61000600480010006147428c805904d64f540068553001e053420e84870172325402d811d26a236ac07d8d9d07ee52ac6d840b980120004001805908c600fc0b2877b080602e4004800d000201641358553001e053401980031d2651cc22588c91d5d02e6004800300b2003443a93fa80b74a5464a878480b30034b3a400f8012003400080030a3a37fa006c64b0002000c28c851d083a196c00685c109710036000826b00060024006944508c10036007936b000209ac00680030a32147420e84870012072402c8e0d1bee03fc6e281b301721e2c75588390f66075402d84e10692130470440b9801206cc00080030a3a175405c93372876382207fc001288a000a02cc00100065114007936b01de0004135800d0006118c01f80590aa102de07f81b323fd0166004814d0096013c02c80b701fa47fcb358dca816f000400185190a3a107424380091c52372470b844705f1003e07785d90ba64cb4000826b001a000c231851d001200fc329865b0dc60c2c00794450aa21184025804d009e137402c80b71c52372470e8e2109820bdc4ba40b78012000400185190a3a107424380fd26a247fc3c98795036e1f044008def1ba6375c6ed9433072a165a02cc00908c2000400185191dee37a471581b7270d003e000800301de118c01f800f00961542007c001000614746fa800902920004001851d04d6383428c80ef001a10742438463007e51142a88dc5009e06dc7048447084d003600080030a32147400493d5001a4dac0078e11033e3802007c001000614640048199032e3b22006c0010006146428e85db0011000e00081e9016e174c2ea85d9000608840078efb001a08b41138eb31d464cb409c8218801f158c0018221000207a425293330012194c32e85d30c9617542ec85d7001e08ac02c84ad08421164099932b063e0864107828f279e07dc996830325c90a3e6fd8e831c3a3a2407e81b90ea104ce2e985d928264cb473540598006003c1138563001201642b18003001e08ac110822d051e01541078132851f19742e9864b0bb239f4b4293ce826717542ec8219052a4cac186831f0012027c09c8dfb1b4e3a0c70e8dd3037257ec8cd81328273174c2ec81f72cca4b9a02cc13900b2015411085d30bb237f4a098da91cd6387c0ca93cf03ee0bcc12f8329280a1ed471b81d5036e06e46eb82011d3104e602c80550442174c2ec820f1bfa36a473593cf03ee0bcc12f9413032a0ca43da81d5041e39acb328e9507e63a64110865d0dc617542ec887d10d6545c1908e6b06060dcc71b83e503660abc6eb400f8ac6000c02c8055044200040f484a52666002432e85d30c96176470a800f279e07dc179830304be3b340cb81391b860a3c19487b5108e07541f98edb064a203c997852b0e3a1552192ce2f2cba06dc6f9820181d2083209cc5631c2a00240f48003001e4f3c1818ecd0ba6176499683fd1d69003e02a8009000239ac2538e9126560c7c14a8229061a0c9476d8eb51c5e06e404f81331be61e7494987891c9e57ec1008dc2801b3bec1158e8e800700040f4851f0006383c0049431001e10c400081e9094a3bd407093330a9e392400682011b7900360018009000207a425293332862383c77a80e1001e10c42a78e4900661dc464a8efb1dda4d643db803f032a45d49b381d51c5a03ec025943d295637ac0dd8ed6800700040f484a52666003c00680090006121c09c86170862054430c949c8c2f07a400084a52666003c2eb85d30006121c28f81390c2e108403c8075086200340048151040251e405380230efa00cc2a787771c8a14ac297813d1c2d1df60a88e091bee371405c877d0f0d185e218800902a2)) (q (ReplayFast.packedGroup 6 0xca60f58e2284d74e242038a550d2e579c9c4840714aa017c08b867902fe01bc036826b0c6a31fc0728377076658ac34b81eb12c200e401f86b31c4609cc25884b7074247642c6846d11ea26a45098249256d09ae9c484072bca29520bfd38902fd083621c831f239d07a634f84dc83cf06ec0e1906080bf4e2420381eb00be262c4c2895103ce07a43b089810b6216b4311897712f216cc4bf8701120e10bc4b941e980be4e244c281e90ec226020f4d38900be079c0f5895102fe19ec7118935058e0ec423141e7880e017c4c59389130a184c0f3897b0dda07a44c0817f0cf219ec4b88935072a16c42d68977259625e20f4d38900be1d844c241e7807a00fc1f9405f841a4e2420381eb007e24f402f8a5512c228b412e86f102fe19ec4a4848929aa079c1c689a90fa60f7c3f4933f1329017e01f893d271207ac02f81e904ba05fc33c835113722554383806d0bc21224309899f07be27b20f4d389080e0ca44e3405f80d601b41a2803f127a4e2420381eb00be259c4ac825d072205fc91283b30cf6254c49982dd0702079c3f3405f8cde121c9c4805f02fe489433d9325075609741d993890076004c01f872d0bbe16b4a31858d0b7e09ac45f81e911a9017e386803f127a4e24203806b00d2017c036806f2536324430992e30bc219ec4a64463807200f488c8f7504d244f2230c3e504b911660ca81811e6d0ea63a5868507510a7e124829e88970ba419a4437807600e44e94431840e5542217c693108110762de86ba880f4e243af875d03d600e401e89612c861a441e2817f080e19e433d89c11292388c16388f52ab202743e78f5b1d16079c20e888a86b7173c2e88a2d06b628f2216c38703ce56ec1c04427891e450a20ec1ff14922614187833b147a081c4ca44198d2a55121adc675007a00fcaf043518cf219ec49f43298cf205fa0f5c351083207ac3ae835103d6159c01f803b0e5a1b5c39584fd0bbe16342d0832906b626544e08a1307821bfc23885710c461dac51e88b11015106e37692ca84d700ec01c826b13ee406401d80392a610d6e0f5841b0eba0d6a20dc41906a10d6e1a8840706a21fdc4a4833b130a079c1a8817f0cf227043fb894908360cec01c803d06b6592c7ae441b86a20cec4c28377296a0de44d444198b46177a203c03f127a28b21fec7090c461caa1fbc30f12850fce33a85f486b7027447a43558a0616642c54351a712590c0f5434980861d9a17cd30705d210dc10a8717123907ae0f582f92712295217cc1eb05f25932194c503007600fc2cc8526864b079c9bd431180d601a401f806d00de589c49e929a85f307ac01f803b085627f449785df0b1a16642d085a311f6286c4e38a5502d619bc8a588590ed61ec445191fd13160cec4cd82f7877e552a147d0211ea6062484f426b807600e43ed4227844e149a116c6e9045719bc8ef42278b761492072c0e52bc50836035806d069907ae0f588832bc5082e1bf95da83d71c1c909806b007e00ec351803d00da53442ef872d07c6168c37291c70fee0eba0f4c8e711ea235c0b784712371076684b931120c907561aa857283a71b044294139a046552485041339e3240640c19008824319c476c41178cfe55aa07dc71905c21422072c2e129c502e619d96448167013402486630cae0b0a058d4a709824a7a051c0db04ca07ac3e287bf102e1e0420c800b0145021622c95d880b70f1c1dc8c3280b31cdc39e83ac80af1444373405184ea487a008c75d1599002600180111c32002400084150cb6192c2e28e2b01ae3724a3c85bf09650046028801100ab02e400040118b7e0042029c75d0ebe325a028c01107e20022008c0090006033c00084150daa196c370865d0dc6174c32585d900a638c40088e6d01ae038c6e68e570092021c04f805728f24cb4b398e53022e12cc7288e5d06e6146c738823d23ea106c73c80fb08be398419a8e690a920d44188852f19410046001805900a638c408180110012008ca118001082a1b840904011800638c400485d30bb2015c6e680d5010a395c99686b31ca2014402d801080a317642e9932d000210543598a351c62015caa780390ca6175c02696412cf600bc9838b5314d60e2c0b68e5d170209fc25587c2802300040018e69080e39e40288055006e394c9fb81d900221d9441087c9085a02cc10540538012000c00084150ba617542ec80531cda03940588057009a013c6e680d51cae4cb43598a3527ee2892072c00300a639b400481070002530405cc4150dc2149a029c0090006014c02a80cf0ba6176407240598012000c0298055019e174c2ec8059017239b4072c0d701c6373472b8057027e4cb410680e48173002406780592962500400084150dc2530405c81070a4d02e600185d50162015c026804f147e37349fb80d509c501660048003000210542e9864b0bb202e409980571b9a035472b932d0d6628d402c94010f8612a43a541338dc2002405c80232846000420a81218b82148205cc0031c62002406786d50cba1b8c73680d701c6373472b809f241659cc72994011cba0dcc07d8e61066a0c441a88caa80b338c4aa785d3171d015e01c85d90bae206a006c6e1286a0002004c009001a170406e80030b8639b2006c00901ba000c00084150daa1b8402b85490b5e003402c8e6c80af002400180b90242) (q (ReplayFast.packedGroup 6 0x2c649678bde8bb70d3c38e85f10bb617cc1638bd716322f7c2538bda8be72ca461d8c35094e30e22edc5db0bbe2a3c16385f48bbf17cc2ca8591058e316a2edc5df0bb6422c30bc48d1e6117d653e8a851502129c52c45f38b2a16445ff45f18be217cc5d28bbf14fe2fb45f88bf5072e164489345f3858e18bc6259301188517c661b82c717b1176e02185df006e176c227814b255e089411491108bc300b4a2484210b3248422dbc5b706c205e42d6833b07d116de8e980ed01e603d4073833b0ac616dc1f683e925ce0dac8cf82bd202655f48df45b780260cec2b191d301e603d40308c710d7a4f842db45df9f12458c8aa912f1fde457c13384c105322e8a2edd15b1f1e3fc4898916904ce0a645d045b78b5a05e4a249623233d165e03181d68a33081c28c458984ce098c7824581a26e44d42608fde8ac71a5caaf43d1985e0f5c1e88ca88aa7025c24245518dda444a2a7c7392b1514fe00986df05de0bb4127876c8a335544915930c8a13173c37882db110d138e37086d70dba569226cc14b0a5e13042db42eb8a020baa14bc16d28f908be14b822e885b091c216423781d208da24ec3cf093913361e7910e899700d46ea42618c760982256c6fd19e90c5637c831488c71a6423140b7830202da255c3c12cb112a632b92ea894f1a2c918447f8b2257da01fc47f007d0be61ee82f886f714041bd44a58e66191a244c72f0da111f6a5d91e288db1ccc969446388ea5572230c73329c111661be9554814305ac6754015876a4ad2002c48d000e1e040508005001600521cdc39f07362aaa0bfc39702fd10de38593a4885f13fc29992df100e20fa203c01302e6195c23e956887ef43147f881bd21190fce0d98fb28757192432784dc870306ec0e1906a86f7013c025855b0e1615221a8cf2d091e421a18ec30f0b990c46232841f0c690c3e1f885288537569c3fa823f09d619e434c847509d212cc0778415000248fc92982d6852f004c34d91bf0e12188c9e685f120250a3626d84d50cc904ee0ab944f063a04ec0a085470d4907ae17081ea84d7004ca4241eb8e324e9205bc0d3016d005e00b8b0d1af6164469f4017802e16542c78afa82ff0e441ca8a74826b51dca118528822f02242bf817681cb17f441584c281730a6c14c912c80df3f8c7ee82971fd901b6a1f889480d70c84afc932e80d34ce4386936280bf052c09a403f84ae030c04c403d8026154201dc013251900e633a86290be5006695a8c8f2a09005e56c85931a65005601b848d089a47e2009c01703d600f44ae80190026118400a4019803207ac00b805f06761d844ae4017807600643b0805f002e005433d817f007e49a400c872f1452173c33485ad0b66249450691b513b1005e00b80150026017c0f5803d0072251201ec7610031005e01d801700321d841638395002a017c01e833b124a16cc2d689d9093a283201ec1eb00260f9400a825d2bc500ee00c8761002a004c02f81eb134a00e619d8460802f004c1e183b71219005620381eb12ce005c4a682c70029005e00c80170cde101c0f58967002626b41db837f0492017c9c4806b00d200fc036806f24d24a6c37688fb0b2a49f416f80b91335005e20381eb12ce00e401e803f138e005416282c7129a0d44146866309ea12da00ac40700be4e2405c80190026101c4d6837f03d6259c00b806d042e578c4cd829f061e290a009c0190e5e017c20381eb00d601a401d8039007a00fc036806f233e0ddc1d0801312ce253447d8671048a005450d859301ca271c08b929b0b9e1bb43a488a12a8655e44f240e580be00ec01e919f080e004c47d8019002a286c1d0894d03d6259c1bb95590faa22843b08311149d005600c803b080e004c01f87610b12293a009c0e5105a09ac02f803b007a467c1d081eb00d601a4036806f0026231c16388c48027017c01d803d233e0e84135837b00d6005409d806903ae004c0f580c52bc600e40e78381126609740bf83610cf23b1c44d8955037a58821c0c26b00be00ec01e919f07420dec0e7806900d6075caf1806d03d6005c10b8039058e0fdc49c820704ba3d1480a8361031242421bdc1eb12060b1c47f426b81ca16cc02f806900d600ec01e919f03ae07ac1d08e2300720054009837b04d6017c0f5803b007a467c1d08e230072073c4818909077a0e0478b8f6b06c211621c0c195030640c41b0900686f701ac00a813b00be01a401d803d233e075c00981eb018a0e84711806d00de231c46888bf11ba0ef405a8fe11f8e3e9c1b081b11f6d09ae7a390171cae10dc0d1924d02ee160487240e58e0e1c4caf14019a71209ac4e0805f003200ec01e919f0742252447a809d03d6258416380e500d601a401c892b03ae073c7a3435b9e6a0ca679181b71e0100669c489a901ca00e401e801906ee0dec144894880330ca49c489a90032265403681eb002e085c4b0829f147a0d6c1878a4886b74e244d480190e3a578a194d389135207ac4b08019058e252433d817f2bc5006639a938904d6270400c89490ce6101c52a81eb12c20d6c2d685b3142624aca7089de8033017c9c4840714aa1c4c19d80e5003200fc036806f24d21a5c33d85b11be237b46f0831f0c6a10e48e740e5a71207ac4b0840714aa017c16283290cf605fc0728377074226a41db85b30b5a24ac4ef849d1425) (ReplayFast.packedGroup 6 0x11c42c885708077188c6e893ad2a821cac233803a8827535c0fb43a58e12106431184230e56152c29841a9874206a21d1c6730faa209c04e91a8850b041c0448f7f00c601c4017934f08ee104a0f9c5f1082506be7c58f670bf63e42036c6290d6900d614283a5006a01b20d4c1f30d0e093c34088672a2100d61378519035206bc309849727461a5c01a41a9835200d63ae8035006e23e451883970b2619a437685eb0f2e15420d4c035006e00cc2d988db13a2244c1cb85930cd21bb42f581a90f4e21a20d7c3a3006a00dc25f875d0aee10942d084f50ace19a437685eb0b9a218443481c9106e1e9c44a81af0b4e23e20d7c03100660e5c2c981ae8b4f16c44704425884a28c22bbc9c50b6616c44d889b3094e244224bc3a325c2125a28cc62907464b848c684978eba27121d1c66f0746209442d876d1046493c24b839722962384b0088e889870d048fa44978cde0e8c41388a11046493c238858f0e921b142b8406d874a0a1426188e5072e01b42c685a1092e26da036c8e500da26dc4728595072e125e2bb88b90b661d444e68a010dda125a036c3970ace09bc018803326f213d450085cd0cd21bb43b681c910d201b43d381ae89870e9414285670b3216ac2d485030a4609bc28c85a70eba16b42f388f913c6262437786010986165424b460188f217a627a867909720fc42e645e786761c042d6938311f2278c4cc8a310cd21bb43b6886110b620dc44f9221112a1d2410386130b2a2594af984c28b4f16642b385030a461cec01b800106ee0e541bf8391072e230c46988cb273248dc09485ad0ac64d5c1f645198b5a14622d2c08902e915de3ae8a188a331d744fd406d917200d401b875d0e8a286427a85b10b661d4492e89e9139a2804309806d0bd5130e2d689c4892f19bc3bd91950e910e96142826f11e2248c26189bd072e00cc28c8a0b0b2606a43d488a50aa2289c24b83a48a331d742d68a4c89870e5c01880330cde165449181cf035e1e9441383a30ef6282c2d589d6892f46c48c689d70c26129a142d38905090e968d989f0850b291c2b3828485f719ec3b787671b650a16523826f074a130c4a3803500660e9c515866d092e264c19d89830de20a141c682fa892f0e9c51585ab142200c401b8497115e209c28c86132b4e26fc3fc88f289870e9413785b314a61a2437d8035006e19ec1d38db31bc228ac30982cd12be0f143aa88af0f0614642f489930de20cec4c1449b8c264e8a24bc5b314a61a2437d938c874b09bc4ee849b0aee27d42d28993098628ac018803725c2294c1d285a712be22bc34d93cd0f06209c9d18947137e19b48bf846f0ef6125c4c1858d09be0d0c2e694f90d79130e214868b231a4b844df8a5308de0e942d3895f115e201c26184df0cea54b22d3c3c12619169624d86008aef20bc24dc26f13ba1a2c01b8001006a184c3148a2b1252126c4fa8429112a129c43688731422217c94785e70c7219ac33684c5137e251c05a91db12bd126e24d89930a3222bc96685b114a5146601a80370f064a042f385ff0cd619b44af89bf2c0e251a24dc68b006e000401a85b114a61bec1e38755115e1e0c2f486f11306007c0f5442593a2246c2d885ad13d6129c50043a78c520ac21d2c3d70a310e8e018803708e2163c24d430987165642137c425147609bc2cf8a0684df109451d826f11da164434189ba84df09bc4764285806a00dc37885ea84df09bc142839312810a162128a3b04de0e9c1c7897c84df00c4019826f0c7618e41428ac702da06b43d0924f234e15dc3678358850b09bc14289410ce60c244dd428584de199c21283a5147509be14286c5084a28ec0188037061226ec238849b104620a492787d90aee570c0b38ac704de25f43789185144109be2128a3b006a0e8ca8882e312820dcc121826e861310943418a3a850b109451d8031006a00dc0198773035a1e943c188270bd61fe451089bb0b4a169c20f91871f12411c85f83091efe01c4142477382d6247a212c77308491dee01880372a4110963be877b0eba29042d684248d0b4f4411f86848efb22ec3348a210ec21df23bdc78511421e0c3b68a210ef61d8451b477b91761dea3c2c8bb0e9215443748a210efb28dc3bdc7510eba29023b9c39711d91db601a80370dda17aa212ca070b2623b2035c15700d5004e00984248ecf004cb1f4765802645ea3a8c01318e11cd6009876c8a17004c28547318026537a37cc013252d0b9e00982e68dbf004c8b846d1802648d2360c013231115ee009857a8d3f004c6e34411802610422b6c0130ad91a46009896e8d0b004c69c467f80263a6a323c0130e611866009894a8be7004c92145f18026492a2f0c01323cd176e00991d08b6f004c775402f802600ba03ec01300f915160a58544894b1a4425642a3876607240b385b705820fc40ad94f900ea01cc03080cf01ce03d49c4856706764e0c00f86bd258a158c30986232caa579c9f086bb0ca2199c2f0821b2c460af41f283ed06d21c1c2d985ad0b6216fc28b843f06c2176c1518427894a109c8a3848d2289109e2488426894b3dcc7b7848b1ed90a8e2f884a5054617cc61b44a596ba2d9c53183970b010a8e12284a5016a0a8c7d38cb7026234a2252cd19195e34845678131073e41d2151c68d0ba202d425282a3196517c65eb8bbb1742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd683c94fd21590a768358fd1037a427209cc795027102e617a874507e62022037c0b900de0a7489f4875aa9a0eba439d04b1f1a0624861486f837206ec7d4486b8332067c0c390088ff349343fc4869a0de070c7ea485fa1f241ac0df909c90b73e040ca903e905b216c42f819f1059217e7a381a721c9216e89d90db033a3da240dc48f1e5102a604480a8902f205c40d8f7d030642e2426c193034e3cd240bc185033e205a424cb670b262d82423c39707262f4a048c091018d21063b08a6e907706040ca8f3c8fef1fdc7d048378c96196c259438d82fe2a241c68aa8905b066c7b9482b86c20eba14ec29d224920a639c94f2904b062c85047b780861eda3ccc047008641a217ac74520b90a0614082f48f2b220480881831e4104ce3cc81330f2a55c4802482386fa0e5c5ac482190de368c43d8d9b0302367a40dc19d030e3ce240cc05706021fe240bc19b1e8120567aa818f214102e605c806e8523192c32e8290850709d41418664902740dc0c090b4902350349bf950e901b1924acc480b9022202c4068f15034e408a408c8110336065c0cf8f20902354740cc819d1e3120360d295151ea9202e7a495152031200e22e843e900306247a847f982be472a3fbc19503323c42049c09301991fce2558b4307762d3a3f8c6a305791fb62f984dc8123009404893d28fd31a8c8f947e782de08aa0f9c1f3005d1f6e0dc81b71fd51ede02387b6800f1244003436986d21b9a3eccfd720e2070c87f450f9fe6406c0e18f9683b3143c0ec42f18bae0bc23c0c1bf21291dd67de81b720ad10be7d88381210507660ec842f1f6a070c827400b86ba1b9a003c0070fb200dc3ba8781092251a400591f88fb31e049b747d3809a08c403e47cd89fe4fa23e5c785036202da091c033024513c62788f468c0351ac054450f885e143c0dd81b91f4510ee3008c2c81c310ec7e380d11e8d034e06987cb01c11ece3d98fd08f97037406b8f0281c33d440688fd081a7036407080d31e191f2620784dc8f670e0487c479d8f661e747c9462188ae526221dc0d901a63c1a05bcff520c202dc7d3440988ca1024042862108751f1680f8ffd036e3e723dac14d0f691f0612b8edf05791efe0db905a8f771d948df830a8f731c548df47b780823eba06ac0d501b63c0a2a2c0430a891ed60a7814720d905260a481511ffd1ece0db81bb1ff11e760dc8f9a80d7261c035479b8a86138a10bc231042d1e66099819b10051e5e7e49095037a418a3cac18b031e3c52099c9f70265143e82a9097036e3eea217c42f038206d40df8fa4885f07640d981b11f550f662878528874b16fc4214005889a001217ecae50bfe2a4a172c2e305ca2b2c17e902c85cb0b8c00882e305ca16cc55f42e585c20b8c55683d905ca2a3c35185b114c216b45608ac30e0a13fc0988795085e2b1c1d2876115911e5616c87f2885f13fc21484a70a66184c41d93a32466452c55e42e585ca0b84171842e854b081c21482a4885f0a5455685ad0b622b0c5308ac1016a1c14098842f084610a4a658ac68f271a2c50143d985c20f643c9879507a60f2c55d479594e60f3452f479385c20f643c983b30db21e423c9c793079e0f2c546479394b60f2452f43d987660b8417186d914c22ab41ea83d9151e2b343c8c6a30eb11e3e27f91f124e91e3638284ff0b1e4fa218cc5d50e2e4df201dc7090075003e0b7800e84d7058407a826a854b02d43498319054a1fc432295fc8f171b942904095811e025415f4789809e117c10442eb85d643723c3c6a5273d17d62fa8a7e8f0b3edc84981b720a11df637e91928ef71c149644773a016425c0ca8f3a8edb43f4821818121791d960f0821a8eab53ac07c4745825a20240d881b71f851bee88084911ea11bc68638b5a8d4305ac252469d840e21da343c1890306406a2d3c4530aad14be20a938500020bc217cc2f91e9643a40d0901a85f3169c0cb82f880bf14bc02f45dd84d217740e9466d962e2f340b58a7884cb09947bd45898b123f641328f088c8710a48bc463b8ca21924b2d46398c72304c1ed8b3a8c730f5c1ec8b22870b0e146194601879a57aa2f5c57108e215cc55e816b16a10ace1598e970cc9179e27a91c48b4f22cc81a45198902120c01741d383a630243ae8518862b04c418a431785be4aec0b783168af3081c34683d504920b7c778888c8aef0334065802500e6085a28cd389180d131627f953e83a74e2460385b30b6216b45f781d317f10c5e97687ec83a72c6c5f381d3174e02d434984ff08e6146442a8853100e1fbc26284230852300c387869d0c2207fc2bb8bc307aa04c438283168aef1a74a9f92f1179d146628c8be683a72f9c58d81d30a3349d428c8a8283a7074c60286e90aee214c41e81d3180a1bdc27f81312b4214cc5e7842907c231fc60141d38d4613fc239870729a2484c44183b3179e2f0c0b782df02621c142bc81d30c8515de4418bc28aab12043b245318dce148420a80008a33164c2c88c070d062f721a2c07106890b6e1df82db0e6613fc09888870fda4bd2278cf27036e3c1a273c0b51ab50be680d819b1e350856350825507ba085498382f929e2023c16140c189e20b4406083ab0d75125ea2f94a281c7038c273405f82961554424805e88ef0dcc40a86e305de1cd2203c255260e0f740598406884b) (ReplayFast.packedGroup 6 0x4e41b0896c936719cc2e882450d1a0be24d8c09d1a6d0ef662e83bd19a526b6016843c93131bf44c44441a43211024d4c14b255d26963af8d8c89131c1424449a1873a0e7c5d844b989ea19e425c42438d16090a43cc8790849267e1c78c9a933717c49cc49898dfe26221cccc9b073230424cccc8507322fd24cac6e9132732643778d928f9f091ca9287cf249e469c4d04879aade556217cc8792ab100660b6801882fb43a47bb82f9030605f4857498b923e350a1dac6d70a4900661da801893131bd466449878dea1bf467e49858ec233f24b7c7611a05090e21485d109fe44a48bc897310aa02bc121928112de0b0a4c1c75f1af526063b08d7c92ff1d7c633497d8ebe35624bdc75d183125e63ae87611ab51da643687690aa125de1be953a8d3b164c34e4975877a1f4634687d08c8313fc37b842922521e3c42a92810e3e2252189c705040e0ef418944898dde0e743a4848911321904a97497388e6487493a49718dde08aa3e8d5590fa24b0231bc4ff0c6d14c636a853092df07fcaa84967823206b24b2c3ad0265258605691c104ca128c2508679011a12ca4afc2552b6525763b588a30aa11fe639e87f892b31a6c4aac2cd29d1254eb0995892ab1254643e83b0878b0f142524773891a4be2343c7730d0e3d2c0c08f1a929b3d74246911a817f40a405f494b8c9e195c35a494988521e3a4a3d3c324b125162f981f2928758ecaea49418e76193c32b8479288524fe0a487b5204124e69cc82e9127123464688b27076a2c9249cc6d106e924de1e183b9077e306a492d5f10a4514c637186e10a61217e492885e91e306fc7f69085037a42f20dfc8f11f8606fc7d9462d860e0d32315c62d0c5601f20eec1dd0fd524d674b86b10d564dda3e4c6990c461f22499c1bb03824282497c05b0fe524ae39286e69253194432c86b8924b24940da81b12105249685d81b920b521a60d981b11f51037e06f88692af522ee7a4819121291a0634088ba84cb03c449287c284c7098c88f82652271249690f849e92473d144918f568b3b1b5c290443b8a061674ac743858a06148a137c0f1269d099eae68bc884c7098c7b882692229098e13382631ec106be21d8384806300c40d7826e924717ec7a740a981e202a2102c20515551e76338879c923f1d7c69f48fb91f62c3248ecc3107a6582a48dc6510579244e3af8b969223067487448dd877232b243ec34311b9211e43e9529108d13de3b3872a8987130c8f744f389ee13cc03e490d820e567a275c4eb296e13a432c827529d12426239908f2b39241e33d9244920739dc0c18dc08fef1fdc7ea48ffa08642f40c48f8491f71d7c58848f98ca6192c15686b491eb1a5ca7448f382ca49aa478c1c103864172476c69b2b461ada306c6950c4e183206fc0df037206dc7f640dfa10a06ec7d940db81be439406d8f5481bf037c06c8f7288cf11ac23386bc8adf364c68b856f19c123ae16782d100f923a616982d500f9239e1dd83c5164d23961e18b3891c3193c32b86ba91bb0d0403e429788e20a5a2bcc0b50af11e7633481d285530094ad440599d020aa2005c05900160eb233bc6771f9e41a40de909a8cef19dc7df81b720b119de0d981b11f5d14fe23a8e80896b043498b444783321e721e6c6e30a7d001606e80048163111c058400f879a003a1b1c7332ac101ae190806a807719dc01d40c18d360302117c04d045d0a4e0a384b48227044c1b1414d8e520a4a0a4c14d0291236e019926e91af1a6c9ab450b87ba142a072c68b01c902c606e80b0910f384c4438e7683cf41dc0f38fa703723f1a46ac3db07a60e12469c187030636fa468c3bd076e2d0a02dc3c300b5233e82490c103123e2a465c73d25b9232679281a31fe522ce78181a31f2d078e33181e30be50f461e888b31a2a0f2466f48b387a231a237dd40124150aee32486510575137626e86fa910f06640c08e4c90d7526c1f6482581f222ca0c2c8c9104a21ac8118185202121ae4358193200920964648887032e2092464c8c9203221ac81d48c9910e43c40c090b8918f231c0c2819f1c99231e76581871c7921dea61880a8a331464a414139827221dc4638f3503464012463c191031a3c52462cfa11e2206247e14871831a21c2461c0eb23ed22fe0b4816b1a090ca60ce832882fb041c0be489fa292227c7b945dd9e8e432486f90db0bba439a45dc1ef0bed22e62ca859119a120ee015842087530ea41d642fd85fa2ac2070cd5708e635da06ac0d501c12006400900d10764272400c8011076060c78e48019002407a459d3e700f9227e89d91170bba4512446d24d02f11376247848b1e990216042840b09b9086610d888304310da63ab8368870700941c1488b8afe49ca152c3d505490d8e044836302e9216e42d90f8910f0694435818d21291fa663f88830fd122064908207121521f6a948a79072a2b2a43dd54f2cfd21de4408139030e067478940d581be0352438c1a3034a3ce23dfc20b26520e4c5d7429d853a21c40d987be90e33f040d88fb090933f7c85481bd20e9205683f8fe7037a42d2404c8490b2a21242c88b86855f0abc87a47cb902e2054878403d81de00f23cac4d52c711e1637792ca8eeb21c43ba81b303623eb23a2c27f2a050fce3c283f3036606c47d343f39f8e06f483040b78f0a1f2c05b81bd1f8d)) (q (ReplayFast.packedGroup 6 0x40e0068005060a5034296400582060012072c3890241001608e8004814b39846ef81b31c7d01160778600800b159c00240418082027c022403d8cba192c9e787bc800b0294002815d09be00f436a864b0baa1cac30986b30482378427a86f911de207447188df11b21c04214846f01c9020e00084152c5e3b046d68ddb01623af202fce5d1c7638840d88001082a3974b178dad010638ea002c443014a506402f85d50bb2001409f8fcd05e60cec9df84b7258a011a25bd41701a6063c38e8001006e12dc95784c1281e36f225bc18f007a12dc2008e510446394a25bc001082a196c32584b70ba658bc73f814b03ca2b52260c18f007a1c7400080370ee24abc94a8ef5290e36f2002c64b00be1d34052941908860a4400084150cb612dc01e865d0dc6174c1b988472c5e3b046d68e7f02a22b5453d81e50009054672e81511d890a2ea0c8001082a1b8432e864b0a5a03bc4fa85a1051602aa221c0a502ba173436a872b161e192c02f874d0b42506c971414b9cfe132c74a40478a9a052a020c0470082379a0c7c001089a113c77a405f8b9a59d405285a300be063a134c4c11ce1063e36a872b04820c148f7801d02ba192c0c783b10d664b8c32993e0831f1a7c1d8414b9ce2052c70c403d807a040e2dd8530807b040c01e96810e3a000420a86d50ca61974371864b0baa17642eb872b014a0574a0c818f1efe041ca30813f0a62166419d836d0b7a4efc3ff817701a601fcb3a93d111d60fb42d8948d0886368c72e8e6d13b239441348772888700042608151089e110a260cdbd03363b12221d417000200dc95785571096207c2218ea104463a32221c001082a225c272966d091a13046cb418f8daa02940ae872b0482040c01e96810ca61974371864b06e6234c18285bd18f60ec48f7869f003a4f4447441038ace0294b40818f01fe168c081418fa7921b6c2d0941a8207029401e86530cba1b8c1b980ff060a16f41d8805f29d1029600084151179017e329864b014a03bc13f801b27a2254201ed6810e3a1b54325818f007a14c42de85bb0e5616840068c7b283651e4956967501de56b4296878908860cec962887b1046017c71d81031c41017e4118ec51c42017c75e403d831e3b543c085a5003a5a0432986db0ad6170401e94e88db71b54329872b0b9a1accaf3826e831f5a0436d818f1042192c63d92ac831f50a44de8da3031e38c2469c8d31b4639d40c88e308db73b54298c6db0ace14c23e7c291108d0e1e1c387ce821b04342d24a2b84fa4e52028c0ef00a2539a463c8c71cee38cc0c98e5e9453381475c81971cc52846171875706dd27f628a94749223244406f49df82f24d3480e4911ab9e24447bb48d391a6392c0ce8d9e91db4f0c47649298d2e1e7a357d3910f3d151eaea89fd291a24a226ac8e12ba9133e26a8699099e4ddc35d45438a8e150c92646a98d521aba4ebc08d2ba9243601388b2919319d480948b38cea19e42f693db0d79216e22989d689e713cc4f548378cb21984328890c90073e3c40190c48fef2344343432386460fa23ecc3eb07d20cc4adf47c58e7647823c0c001082a53aca7d88368127199414680928afb4194795818320a90606023804303021e6220bd19907d9025e04b858702ed0e062be89df03721f620cac85b0f8a0e043d981951e1906ee20b896d0376070c46480de882f1fdc20b88b2836b28440da878120c50946012801b0046094439a4a278cf61a5ca2180f127c128960b68b56944702e43ba848b05392886099857f1015128e2518fc8943705a484a8a19a0a606dc7dc4a13834a3e5a0dac1b9036a414a508d0e920f606c48574a0d819a4c0c06549e993d244323cfc6bd0f3e1aea505cfe520f606f48574a0790e23c640c89008940b19e4ab24a038d76280635e86950c6927f649486052ba927ee039807727e127de08385a489432d5c0b68b8480ab015425049f5804647bc29249df93be41c24f8c2bb24a5156e41786230e161404215855b2b8d063681a90af031a453a4eec24f243d0a3e4ee828e93db06347da49eb8ca2373a0c0cffb030241624f4c1831f1d2796304967c93c7499c8a74417833a066477e421fa412105c10f449781e2125a4dcc1a703263c4a4a0d2a709c924fe2808548814743ac05190f288ab1cf4abf40a3a1a6432c0518f488293052422a48bba1b2434411190c8909b196c4a0481784f20a1c33247cb9efa26e485c47b58f96205c42688ba88af425c0c6901a88ab1ed449f814b1fe5114622a845722d611448b049df9e66065480149dd93ba3c7c0c1900e93bb06540c08f3e93b32764885844f22012766229844d2205115622984549383270487749d388a6274a4e5cf0f13963f4a22ac44d08aa459a4ebc449089e457222bc44f08ae45924e9c44f22a1274602180411f51273687490af030240d24e5c1951f3d271e0bf8bb4938b114c22691529027204c87649c1a07242da4dfce3d1cbe060c6d749bda85239724ddcf79216a060c87649a1871e2682251cf9903023ee2028c0ef00a2128a4dcc18920750d1603983449363056c8e544a1894214a24d0c37d072e31d2401c189209900ee34a803a8883200c220406d8cea01b24ccc9a113310e6e4d88c0087330e641cd839d176d1f460c08fa085f319cc12282f8877b300462e8d7919a60ef43e88d36936f) (ReplayFast.packedGroup 6 0x2554267944303c62e6c0438b8716fa2d6448e817a83c70fac02d81d921ba1a1a08bc5b9127a0ebc423811703c62e6c5a08b67171e2c7c5ac83bb0859078e000801f127a0bec386833d192207f4318809f0d2206d499e9475063e0c6c3e4850703c50bee28583e90369045e99d833b02860fa40da8b9b170e2df45ac921702f50296000801f0b3216e4052867b05f6094408b9511067e12da08bc117267605da052c0010b3216e4052811707621b049cc81c4822f0ff4a24922d1f9a1cb436b85070822324498a948d2ba903066c58c11064a326a052c5990b7205f400f933b06760b8c0a18117248e03040528b8716fa2c7c59b84ff10f22d9a060c3fd06860c1439686d70a0a324427b948d0181029600083ed014a076432884ce899735fc6088267839e083e0b5961e822f0cec99d81430b3216e434c82e307fa16340b3922d012e05dc08b808f2baa523421e8c910d7a01d403d86d705ae1cb404a83050766083c1118d351a8634b41488d3c8447073c87d82230726099a107cb9b172a2e1c1488b7c838b00041d8801f038a083c099834529cd0f062a8963303a50e0e000947900a202ac35e83830579071632c85632a9905f6000801f0b1a16642dc81c502f2132c1d6817d0e1a3244318833f05f6472c39681330dca51e4055808d0f9105f61d689a102f216e400f893d07d2142c0da817d078213645b0417d80021a6433d876f12aa0944a2188d102f9142e86e879b0e59132e0bc85b9127a4cec19d814307d2132c1d78847036a0f043ae8b88878305e442383e9075e06d41e0875d16d10f063ae83c0899719ec3b784ed10f90f0619095dd04561b1c3768b912566342a0e2c0010b3216e434c83fd038a0cec3869399192214142838631067e10f417d83b129ae1b044cd808f0fd907162cc893d0b1a07141e084cb09b31d7426c44b780021a6400f867b0106093c483895507da53bcaa98735082212da26ccb89072e358c6698c8d09b2233497f44d9ac2e154464343c18b720ff400f933b02860f04265c75d1a6d0f063ae83c087af000433d951108fa48da1e0c0010d322e246b18cd302620e5c0e783bf20ce418c832906b091a0d7c1d083ed1e4a51e4a73805101560234aea91d7057907162cc858d0b720ff449e81c507ae1d741e043d78d3224f41eb895502fe1d74260c2db0dde1bb464943d78002007c49e83ed07ae53bc33d8083049e0944aa98735239a12de083872c87832da46978cbb1a7631f40b5866907810f5e26083d70dde1bb431c8c9287af12dc31c839d12e24b2c0b58b4507ae2cb2260c4c10dde1bb460a8c9319021a8459e44c1896e13041cf839d13322e743508b12898319bc965822b0e9205ac44c8b7922ee3b0a25bc39905b507161fe893d267607141cb875d16d234ec4ae8442838b0b8c2dc869908e212dc04a83b3072e1d7416d86c50dda15c45c88cdb1aca21640b58131039e071204ac25529de0dd40bb9315012a0b0c167821a896f11c439783ed246e12dc1bb875d05b61bb40e98c631366361216dd2cb05b608aa25bc2e313be491a256c6f725b512262d985b1159e49d4568447782d64f8c9e2857508e23462221c16b27c64f142ba84711a4616bc69743f5a13242742468f34879b56ac2f543c189fe1222190c16b0de10b6e0b58b7e855b05bc959837f0d8e08aa148c68909590a2e39c870725c209a6000815d240624aa111cf2520d61234833421f8262413a10bcbf717c6452c600420fa48e4c8408491ee840b2c4456e8af515fe08143c28aaa83bb484c3174059a1ea00040748058831f0efc8c54153a25210945ae4151853a0abc42f414b8ea6235205fc0ad2a0601cc05f413f94ba0e4453841218d0e51e40ec40bfa8f202ac05682b9004a02fa082c001065a0fa2081c3c70782297a07fc3972a2502961f68874813f000409d4099842e087a004c6d70011020e33d83cc80bf09c40ee40478512227a020c2890bb900f638282da806f1cf423b40218e024992009c0d709b10036224854480131434285400590ee0612000c0010b82000438180050ca6192c43f86ba800303fc002800100ce16f447c4003958e2a141c48b0a800316f42dd85a30b7e0024010803d001a0414a0192c50b32011c000832113bd000608281530026063c00080370cb619743718373013259d404f83f521ba52b42958041108e39747628e7f02a23a5400182230eed011e01e802100be0032004c021007a194c3258047001a017c35a80092cea04fc00282ad08be01d403c80a501050026b3a813f000a09a438182ad00f20014156845f00ea0024052c23d2a02211ca5a82d68013002400084151d8258bc6ed8ebd09b2388202fd4190521011e010803d008e003432e86e306e6017ca0c87ce810f208c25b40218cba00f4371800d27920dcc0c786d50ca6174c2ec81030026500c96285a1010e0bccb3a932d2a06097c10783210eb20b0c01080a50296208c090414b82a2052a052c05b0149052e72e80030295040e01e800d279259d414582f30ba617649968047001219743718373031e1754221825f11520b340a5942d10f6040c25bca7106fe2982221c6530c961684ac641038b42174c2ec932d0012197437183730baa51e4a81887b04be22a4411814a807b0014081800d007a06ce11e9338807b0c1401e4121800a04763af875d1619))) (q (q (ReplayFast.packedGroup 6 0x5a220fccad915f629bc5738ac9153a2c2433785d12c2107d656c8afb22962bc20bdc01f02f607d41fe893d03f22c446c18adb15fa2c145858af3159613fc238866b0d1215c442a876b10ba1de454f8959151107e60fa893d03e21d74aee41f58002007c0fa85010e164e5c21541f587fa07d45888adb15fa2c2c579847109fe15c43b588b11d860f1c53841f5927a07c400f85b90d321d741ca839115162aac99d83d683e31d740e6cadd15fe2c1c20d8af481a72bbc57c914b15ad01fe2a887490dde2a9201bc0370b5201fa052c67b1a1e158c91b407f806e140403f80a5072e0df41c7839301a61d7c0008c0d192e344c91b8959082d034e00083772bba326c608873d267648dc33d81eb07da158caf6407f81a6029403f81cc83c7184c30a9597171d073606980a52ca1072e33a86b881a700dc052858d0b5216bc069875d023f06d44ac898302d6072c37a811f278a1dac458931312fd072e0b58d592556319a050d2a5014106d64c1875f02d630340608d3e835b05ac5f580c11a4104960b58be90182347a069c5af0b52034c0928d5d1afe04a622188590f6202844ac8c6a824b16a43b08d7d1a82110c0b5866f0ed608ac451899324d212ea069c5a9096e1d84069411f9aa23484624816b08e24b5c98941019a9e35540b586ed0455034e2d48d7d181e3504221816b013a21643d489671bb902f61cb950a8177594403fc75f0eba2e5a01fc16b078100de2cc80a50b1a16e434c803f0cf61dbca7489551b6600dc76a807f017a021caee839701760df468240bd8b72034cb2880bd1225034e00083eb00b6034c3a2868703c64374267857d1c8206c473140d3939a43740da407f800219ec93492630d0218ac4d083ad04fa09c409989bf024a1cd201bc0010b721a64a7482d3058a25543b7867b0b1a1cf4041824f23da510c01b80d32a220dcc1bb807f0eba260c05d891280ff01fc5cd8d431afe073c0b583f481a7059ca248097267607e4433837702021d740698b8716fa0f1459b410180fe2e6c6b78d7f18d64f8c0e783c310b24644202407fa82a13044c04037800219ec39e82510d3247b412792630d0209ec2f985f1006e041c292403f8b3216e425f8e5b014a163401f8ed5075e211c0d6807f0eba244c08082f3023d0406080898280ff211c1d781f127ba04a403f88991146026c92787a70886116468341ad8d3219d46f085f72b1a04cc0ae830724d5047e3df811f1a6a34146b98c8b17fe0f4c216411f82d604041e090b710aa21643c192890d96344c6848bd30e3e1792080c16b078221544298859104e1ea494486cb1a2633fc6778d0917a6261c27f809d08fe173c37592a11eb206ac0d681cd0396040408f955b09c902f605e875b02fb2e345b2841b16f504a62a884bb03a619cc69d407f825201fc683839b218e3ce203fc44306421dac451807e82530e7c686407f937642c479c8551091a34ea01fc599014a163403f8129007e271c1d894d703f605f43ae8983122605acab9417d83e20ec42dc82fb27b900fe052859900fe04a40be81f51226000439e85b90d32163401f94790156540caab83ab04b61af492f82bd028b260c05dc16b017500fe2dc858d028a0b8c99d898302d60f0405d876b04aa22c4aa683b3007e3b0c4d28303042500fe0b583c101761dac01f88b1128a00bc7618435134907d63ae817d8b3205f40f8c4b7173505f62cc80f98ec203e20a2c00105c61cf4099924713fa0dba094c5b90cea04a40fa83b129ad04a600086750bee1cf499d81f10e6a1b44183852481f32e646a08d7d04ce303a060c1cf2c3d01fe39e85990b7202942c69449245a53ac0be807f076207ec07c80c10732244c0b380bb296a4094111891e81f351240fd83b102ce03e419e831a81f351240fd83b10eba07f203fc0010b3216e439e9449245a05f434c80a526764d3498a87350fda199c09480f900fe244c5cd407fa6764c540b385b90d32163425b807f0fc602ec69a8d7b17fe316c37a895280ff0004211933b262a4d3404b94eb02ce1cf434c86a908a201fc0a282c3042a07fc70d89a50d12490491188ad032b0f1c76141458b1a034e4c180bb87821dac458897f07b6129498986f51ad501fe000873d269a025c354817700fe4c540b3858d204a262405d88ab24660f044c140bb8002034c1718699097e4c4c4bf82c3012a0b443058433249a1f4c28a8145032a139441a8831253a3aac05d89cb0c420e0225bc4cb1a8503e607c82178eba4f72094c001245a512493981290d7a588ca46919f0c0a14544464129a8921fac25b40f98b324c54a75922d2892059c2c684d90d7a03e4b11948d0c4e176c0948217233d13662cc944902ce16343f584b713be085e1bb875d09762264451924f0f4e110c10b81cf22e634da25dc7490aa21ba46c444b780021cf4939919f025227f4a8043c18aea12ec2388d2c873334d46b98c8b064a2ffa060c0c11a850cf63ad8b1d16ca2e341928b3e86372e245b48399132a08aa17dc399132a07f4a8186bd1bc2184c3338749114222643c1924f0886085c6ba85e5191907f61cc899503fa1dac45183c083fb110c10b8d371aea0c94646417d80021a6433a9391056207d4267948d26761fb2052c01f014a05ee3858c910a02045e134842a814b00040528ed502fa007c2c685990b721a6408b867b0ede) (ReplayFast.packedGroup 6 0x4e144a193bf015e0284221839b124635e2050c8590ed61ec445181c70aa20efc66d404592b2020ca8883ed2aa500566a18d7f1822110c2388014806f00042d7870b105e04ec2048548802b027490740038b1a00dc2d886970b5a16cc00a800315fa2bcc5388ae909fe49d442987ef107a00b455c888325e22a7ca9f8aca805b1a5c1df8705026214cc2148b0b0e1e0ff42568b0c8007005401b85ad0b6616c40018a6714d2298c532914b10aa1dac94088a30ec229bc49e802d14d6021cb13402da44a297c38383fd03ba10c45364003802a00dc2d685b30d2e16c42c6800315a612245688acf10a613fc3f7883d005a2abc44192f1152254fc55e402d8d2e0efc38281310a6610a456b870f07fa12b456c4003802a00dc2d685b30b6216340228095005a02840018c7f0766034c4ac876115e22b242628a9c81a71d8403f40038006220c0694003812a034c4ac800303ea2c245438ac92a362152069c76103f100b601680a18ec22bea016d225012a11bc34b80a10e1e4e4490981dd005a1d8439781f5150e591c58140a1845618bc34980b50ec22bc43218b08812b1d845734093a4fe2a0203fca871caa2b22001c6e900fe1ba40018ab3158249fc53f40038dd24b2c320800280ff2b7c558878d157d01162d985ad0d2e16c412e893d25c209441fe86130c62203c27e8507008a01fc57c8ac315d62b8457b837f0ed2225203fc3b30cde45043b588a300fe0f944ac85f5108e3954b138ac480ff0cec348807f27c2211a022c70704ba489444481dd008a20fc42a80d322822bac570877b1569011600086970e721f8494082fd25e617d433d88f5144e4f84701847d02a1005601b85b30b5a16c42c68045002a34d45b38d2d1a4211dc0b588590f62073c0508c3f1106063c65c4015808a00dc2d685b30b621634049809516fa2e5c5c38b7524ea11c442a885925024a2409e8b9502822d644bb8015166e220c5a64141a7222e3c3878b870e662dd434b9225242600b459b90d7163d04f60f18894812b000401b8045012616b42d985b10e7216340e7809502f222fc1fa8a27108e0ebc84a4095827a484c4ac8094827b48940e7869703021c3c9c8802d02fa04f46a88c5b1ae62ffc2378693016a173c17c82c70282396209ec1cf02d6587c0d680a1175500863678020812716b42d985b10b1a1c7412e92e104a20ff4309880f0a2a024c5be8b8716ea2e5404cd1a524e9024e00081490e721d4c3b188b5116e325494e81cf13b2155c83690212206442c149848d05e60e3c7a990ef144e0ec2022c0370b6616b42d88045012602643b08b648133163409e8179024a02641d7413d8b1a04f404cc959013104f609e9213012b1c3c04a413d8b1a02663b08d331a3e028461e4093800216b42d985b10e720264049813d11ea289c4ac81530e2637c41d987610cde2e1414b8b5682a70e5c1f288d102a6453209ec0010d2e1ce41d7813d29ce02ac0fe8075004e31fc106950e827b0e5c87d84030ec22e1458e838716ad024e0008179072e1a5c39c81cf01261c3c63f8125075e23d414091e9095104960e78397212a05ac0b4896e812705e434b858d03fa43ec1d683af267649a433d88f512b2024c35a90f505a6184c31a822300f204f40a84099872e16cc2d686970b624894138870f2722484c016812504cd00b6000867b23da12a404c802d004a1212092d3910e5e16343b08125042611bc050869317fa35c42e782f884e316b40c0415384f61d84931815284cf1d840a9422b92b20252109c1cf1752083c62c4125824a353a0fec0010d2e1ce402894e700ea01cc4944181a44a0d1c39c869726760f5ca87953d012a546435e8241125105460a88775016a06020a0d0f52a06548c0a08775053a06062468f011dfe06c4781417da89248b49dc843900ea01ec22f82d70d7902569128697242622441f086d907624cec04a417b80021ce41b4415382fa2e12080c13328f2128a049c66f03fa040437487491132493c8d38477061233ca022c0370b5a094428a84fd0e3a0ff401a85b10b664b849ae8739013e18c4309893d04ba1a5c2c68397008a48944448093043a06040bd8b631652054c2a8417b872e073c11180a11a4a32cc0bd8d308143028423b418196ba32bc68c8d1d186a073c0bdc131040e417a022c00107fa05e402283e512b20ebc099805113d60e0a022c181029218c4319893d0e3a0cec19f831f0d2205ec1d680cf27c2212c4e0881302664e0440f885b255e1394a3c80451176100c2c040938cde0e5c49e825d0b6616b42d892251112024c109822b02a61d242a886c716ee2e2c1898b4882a7228444c9281249e054c5c185ff168d0946145872c84572cbc596841b1661084e2d985ad16d62dbc20d8b6c81270004912866f072e0ecc39786970e72073c109846f044602d4349822b0e92154436182f903a619ec47a8a27049e4f8404990fb2b5a49cc44d422b839e228444c88a50faa4a0492791912ab211dc20282c529d22f042ff8bfa8447088c2a88c5518be129c626422391422264940924f08ee312c44a8c56842719bc1cb81fd04261d242a886c71aa64a1c6604213839e228444c88a50faa493c8c8955908ee10145f282c511e907f66228c430836311a0bdc0010e3a0cec4fe89a1075a270440981490b4d00de2cc80370b1a05ec08ec8fb023a)) (q (ReplayFast.packedGroup 6 0x3e6000939881cb000424f40d78002380a05ec001110902de00091fa815f000429a4093800247b2041c00111390206000847c80ff0004332404580021b9a01ec16b278900b620a84928007168400140158cf24eb2007d3e3254a063a005c46d0e91000e00785b10006003c0058015007a16642c685b3008a2bf45798acb14e254ac57484ff27c6214c3f7883d005a54fc55c8883153d011628985990b1a01145758ad115820ab453340458b66193434b8739008a1c3c63f9391239255b430883b3270a0b6419581e124020bc447a82e5108e01fc37486f70c6e020203fcafb00fe29ba022c5b30ec207e44418044810329a455a809315850116573804514dd00f62cc800f00164b842d98613007a2bf45798a7115d2129c06b403d8002003c39c80030e0e268c16c85b30c9a4b842328613002a144c2cc800b0b1a1a5c12e875108320ecca3a852f2ba60b9443e837f27c217d412380e506a61bb43fd8ae316020d8c57b4015802a000c289851f0b32003c005858d0b6619349128081007a2bf45798b0d15d229c455c8b0b09fe020c93a403d8b6619349128081007a02563b08af08107214c37b9374808b2bec0fa8b09156e13fc429870126e900f62d98095007a29a4537864114d900f62d99225008a1d8457d8b09156e2a9c2e886ef0079005600080030a26147c2cc800f0e72002c38392e10b6622249cc81dd249a268c30984650c9a4e6c16c82ed29961a5c6f88751068a0ecc0bd835d06ce102c06580150cca1aa433d85f5058e02dc09f8580802b2ac49438ae4801f003c005811c801f000c00785af003e020a007c0150b32002c2c680af017a2b6c57e8af3159613fc8a088590ed64a24458859915fa1bf40078ab906762aa41bc82dd077618fc1a9400f801e29c205ec00b0b3200543ae80af96222b745668aff15ea08148a5833b10b2577455d9289127636e4550895915150056005811d0002000c2899399002a1cf42cc800b0b1a020c01b80af020602f456d8afd15e613fc8a0876b11623b0c06bc3fd161502f600085132732166439e8083006e1d74057caf516222b7457f8a731576452c42987ef25fe2aac9908377074e073200ac0030016005408e80010b3248b439e85132732020c1d39537084100560058015023900fe32886590d690056000800300161664a24922d0a2649340b3873d0a3e16349cc8083006e1c2400a803f06ee0e9c0f88b1115fa2bcc5858103052100fe91b919f28ae08e415881f6802b000c289873d01061664a24851f1116467c11c803f074e07da005c0150b62000400a80030a26147c0058ed5015e4dfc1d680bd026502be001801500163b542d9851f0b3202f409983af015e25641f287f6817b000434b8739144e5634028890d015502be00086970e720ebc47a895921ea0a041f28ebf02860762005c0010006144c00a800b25de16cc32685130a3e16640408347008b000434b924d0eae48dc022954d261227ac050d5232a01020634b870f2392183430892132579011691680450d6a19d4a9e8420808b524c8cf8001245a154c2f684548017000400180150a26147c3839399249a0d140008707249a1ce434b825d29ce05ec0058132802b005405d8045000619ec00f80810107166428980370b710206000801f0d320e9c0404045802a000c05d801f017a10542c685990a2600dc2dc83a701061d745be8b8716ce2c7c27f8471013a19cc022408396d22e6c5c48b910dda0b6a022d20f084900fe0008037273216e41d38044802b005476a80030b32147c289803f010619ec4ac83eb00b61a1c090809f0caa28a43a286ba8107211c1d78133015602b4a81802700ea01cc35e93850d5e1a6c1f5805b139900fe000801f006e0ff42dc90cd0d320e9c01f867b010313b42678084807f211c1d78101026602bc4eb80aa802b000c2c68599014200fc04085af023e16bc20a8d7f1aba04a400a40818b3216342dc8081036a25640a2408180021a6439e84150b1a35fc22188592322005433d89590106093ca748db30cca31ac162847b039e0f0ca2b85b706ee101200acd43002a19cc608403f8002028400185130a3e166439e84150b1a1c741fe9399006e433401a85b9097e1a641d3804501f2386c0e783c7220a04ec0e282f326420ddc01f8a151a6a35845ff8d731aee33443398953013a1a247618f6518b622bc4558255104e1f541d187a30706098424a81e5263e035c147403f878e073c0b5803f2a0e18f484f909d212e21640a787a10aae0fb43d881ab108a0a540e3808101ba267209dd0cd220a1c74a24922d204a53ac9c2842102921e6435e894300f24efc3f58237219e3d2c7c190f901ba4aba07ccd431b1619ac00a40a18002000c28985990e7a02848cc80370eba03e44ac83ed01a748dc1a340a18002000c2cc873d0b721a643ae80a101f219ec1278db30cca119420581a9132a0e5ca0a876105b635f2050c0010006144c3ae85990b720ff49cc83a7219a0284022c67b008a13b49168420814300040e79105074e144c9cc83fd0e3a1a6425f83970a3e166439e84150b1a034c0e282f3014234dc50e839b180235d41de866f0aa209544508383104e1f541d18801051e3cd478a826103ca035e13688da8143073c1cb816b0886541c84f909d0142053c2ab80d71281034e1d381cf072e059ca24922d29d6) (q (ReplayFast.packedGroup 6 0x1d841de83c10bf60f14028833b014e04ac4b241258166006c1cd801d0b5a05dc17e873f00c6018422881d723820ebc09987b50a3e14541288124835b16b42d985b12c7a087a059c5ad0b6616c4b1e82fd035a02cc10f83df8736242c4908917122a241434e8918843f01841cd806303ae006c00e8177009610ac0e783bd08860f7c212816b043e263a212c01b073600740bb83bd085601241ef842902d6256c2188fb4877b0134024804b08a90bf69c4839b003a006c024804b085e26ac1de8175125a10ac0ec82fd075e11441f283eb084a16c4216442f80c601840eb938907360134024842f02ce24b43ff81cf0b5627842d485ad13f2295c37e87af0d1e258c7b2846c885f4e244968049009610ac21780b9271210dc2fc84590ace156421a842d93f216cc2164459a7120e6c2e685e709de270c22c8591086a16b450b446d9c4a265a217d3890736073c025804f0b76166450b816b209e47744fc85b1085d118634b807e88bf1d6c4934459809e00dc20c842d13f1115682f8fc5037a4242228c24b059a1a6c737442d885a2782217c9f9006e10cc21a40b387c202ca1efca090852273a0d6c71307be10ba059c0b30c7606b2221c99112ae081c4f74437809e28fcb1e841908690f161e28a3885db163c17644338e7e1d74219443594961d7c52b443394a21d8452b4431816a2202217c2e9114d10b62148a3e87370e6c9c488f6884b013c0268695239d0e6e212839a8857013c024804b0ced10960318061009e007400d8049009658f447785b111c623040eb85b30b5a237c0bb84290ced10863ae9414882f1d845f942e785ce0112105c20b082e2684565441786fe0e444d08aa28817092c16692e7268e496a1c3c6ab1019003e007840b192d003e0078c890b5a48f2007c00f19061cfc02985b11931003e39f8417001e31cc59f816f06fe10843fe876b276211cc8be41d582de13fc16f83cb070e1d0c0ea4421801e31cca9c9533182e220c637400f8816003c20bc0531931003e9418aa7167e073c2058c9702d6164c91285b118de003c641440b909e31ea204c5bf067d0fd63d987db085d052e0a581ae823f047c2a092b087b7180c26b935c87af117c4f2860913590f4e66483bf16f50f164ed892713e6129c50743a789f64f821d1c0b906c253fa1c0c94d223900de01b882e85030fb42b182bc822f4554ab19158806f157c00a801f0a0200dc280870b022d005602883c5074613d400f80150e161c8c0a282810b9a166c2dc4281878a0e8c00a86d70e4603b41c0876702b64ea20a2c67908ea1a643fa814505024ef21c0c3c501da165a00ac0150ace14041c040158b4219e427a801509a6007c1d3828308c50e9e02885b908f20d5402885670b7216141c0c3c50746007c13493a880a313d41e286972bce0e0400f8051074d0e0634b95e7078a19e41c080ef0b2d0f1627a85a10ace179c25c968311c10f0650489d51242256c2668ac6877b018c03081d68007000c2e643bb81de28aa1d1c3bb2b7213d44a583a3097203bc8e943bb89ea0e8c1d3c5670b990e8e417859b2b4e13d492e85b887371d7447e4399a0fe206c840438fa0a621a483143878e0a1f3208fc11f18150e0e0b784ff054211cc42887dc8703441c2e286850d690de605b91ee82af055c13842f98b7e16ec17c4143823e050a0fcc50103f1046e43583708127024c9c48d2c81271d74697809319ca2d7c39f8379110616b46588d2505be046c95940938eba34bc5af89b50d2e489465887611a561c1c2d988890b5a1d4468c8c371a4a349c2e7866908c22f6433d8093070231e42b392e10c2616d41fe8d28870354440a785050aa50d661c591b7048e58a41ac876b29d90de66728d2d06f2349c61b86690b9e1d7469785b30b5a2d7c68c96111a490de669689b50eba1d8469787511a550da695c8aa1151e4e2c1bf8369152a296c54c86970d7e2a5c9658a9109ea4e8c30987610b662a745498015094e2a6a1b4d2b9271d0d9e09d834686c71b742914321a18e2b341908d0686bb27ac15e435388ce24a20d7d361035d0cfe2dd8312867b1d74555432d8cf6024a195cbc7178a2ef43208bbe863725640c78e9720790c4e2d182f886133cec0dc8f22860716f44ac42fd839e0df4aba42fb82d6289217cc5bd00050ade8c082b704450bc6075918e85db05bc8dc42eb82d605b45ac400180021f12172c0010a850b7600089f080a3000402842d980021aa215ac001092d0ace00088368563000440b42ad800226c214ec0010ff10a5e00089608527000449c4291800224aa147c00106590a360008934851700046884283800213aa140c00105050996000826484fb00049be427b8002232a138c00128f509b6000879484cf00044084261800220a211bc001103101ae000806a845700043e0422380020aca109c0010f0d083600082ea83d700040f5420580020a320fec0011a0107e6000854e83eb000421b40578002015a07dc00101f507c600094e683cb0004b1b41e3800259220f0c0012bf1073600088d6838b000492941b5800252ea0d6c0012b01063e00094ce83030004913417d80020ad20a9c0010a2d054600094b6829f000492641458002517a0a0c001099104fe00091ca827b00049a9413b800251d2094c001293d048600093b2823f00043524103800212f2080c00126fd) (ReplayFast.packedGroup 6 0xea41ba86510e96554a062d1ef004603a411e80c526c64c1c1d4411981ba1ed4182805c81fb3cc40c1906e81bb561c02e40d185d62e1a04dd00103123cc2035c0e72811010e02181190136017622d81388087046404d81390086170c40140438232026c0c4813900ba01ac82e85c510e6010c01984ae80d7046404d806b027101761df88fe8087046404d9683027100ce04d81190312231409688f108a6037402e90a700860c7c0c4805d214e026c08c82c503421f2c06e84df01fa051c01980d10d7a3bbc1a488cf0a563e1a021c09b0232062409c81a10f9652940a3803300860c3409880d125fa1c7494240d1827208a443190a480bb026c08c80d10272051c14c82250066010c8e980f50b8621cc401845300ba0b2c41c809d01c50d160b0830503ae549c1a2870d055901aea52806a81e303c40314451ab6e06640d290e886031b64180813e854b485446287cb03823d040d0901080430a940988429004110e618985cc826f09fc90f95190d360a5a028d38915e604dc57a8ac106fe025417e85ad00a22bb4575809304c21bb43f343598a1a00ba09bd389026d06060c0835887fb172418943cd859a092caca43a5872e267a1c7c4f5002a2804af342ef8a0e0bbc022438182d6448a0e5c6290395027e1e682fd013d0d760b085cc813f102404f8883079a1c1c35185c30e5605849e582410b8a1ce42d88143074a16b43ac871d07fa18c44ac83c508220a8c01a8251019e039c1d7884713a20d741cc822f0f761d940a98427070208a41c789d313510e3e131866d216d027e44183cd0b620e942d985ad090e1c1c39c81430ace4b842e6824108d21acc1ec9363240e0c1c03280eb01e205e414487b5108e027c5608aad02620e3a1ecc3d90a450e9624383a5067e19f43a7856725c21734120846926c624921e6d3890b5a1154228843909fe220c243845719562d64565859105d60f3442c87b105ed115e3b084558b6610e429588830d4632a46898d0319ee1c142c784ff24ea214c3f7883d16ae04c429984230c3a1c3c63f861107664b62228c7611a0910e621c85b108874e2467f44398b62261221bd0dd2562138c29140e584f203921a7c34f00b6410221ac76d24da115a219c13d0b49106638c827c881b106431186950cf60cb46d993ad081a13e421c432593d609acb2941fb83f60c92033c69b05c652d412a873d0cf60cb416692e729b2486c033812b268e01143dc82bc88630b6c3cf40d78cb2194407580d6885f188c3848c9084c34e2453882e70eba29ca052d5110efe1ce433d804f036a029413042e78b66027e9c48a7110821ce438382e70a0220bc04f82690ab50b9e532939d14da1a2c9c48a7114ce1c0421492e10c2617f443692330b5a0144534914b14c5006e00d82e68813006c20440038036000a17cc01b05f1029600d80a48627006c189433f80360cfa216c01b09e509ae00d826a8527006c149442b803656b2212c01b0985104600d84f687bf006c43e43c5803623aa1e0c01b11d10ef600d85188737006c41241f3803607ca104c01b04110dee00d876686b7006c2aa43598036343a17ec01b0ea1002600d800885b7006c37c42518036515210fc01b0dbd06b600d86d082eb006c360416d803615ea095c01b0821049600d856c8167006c33f40a78036191a03ec01b0c31019e00d85f280cb006c8fa402f803600ba031c01b00f901864ee9368809f13d402783a10d2e4bc433c86bb0d6a08fc03080f305ae2224942406180c21a5c33c86b50d7608fc9788051291d018600d93a70005013e02786972bcd013e00a82e323ca1a5c978804f2a220282027c04f00361ce434b86790e6206d43ab8260809f1a5c12e82e323ca4bc491b80a0809b0c143da404b8272202c1b081ba803701842cb801a809340440de9000803705b400d401d885244aa00dc0a701660e6c0318061009e007400d804900ca019c025922f0cf213d44f381750ffe51c42d4859b08f227fcab281fd126225a40c080b50d2a291421481cf1f9d012e1cd82fd016627242ca80a700c60184026801d00360124032806702ea1ffca3885ab13ce04947128969016a012c1b08397039e3f22025c049009604aa092c0b300920e6c05387ff00c60194030806728e20bf44e4859500960494095c57f01bd0496031806500c2019c05994710736029c3ff801d003605d417e89c90b2a0124025812b06c2253c1cf857f29fd029e05982fd0736018c030801b0092012c0328067024a05b4a3881d9035a029c4e4812b0b2a253c05c809d0b32287c0b5835a835b018c0328125002a0d2a095c0b308a20fb2092c125016610cc17e4125824a0ba41cd806300c2007419d812b035a0dcc4ee8132835b04941cd833b05d202cc17e837702da263437781e506f6287c00a82db139105b63ae82fc824b0bf439f8125035a3aa40b641ad824a02cc17e873f0092012c0ec83eb08a20eba092c0b305fa04940b681ad134e1d6c4d741ad87360124025838b143505b605982fd00c60184032806708be51c2092c33b0736018c00e812b02660054a0d40b3ac7a0bf439f839b009e007400d85ad0b6216cc0bb80b3024a248448b8915121e2464214838b0b2605b485983591202190422889271d520f7a092c0b300360e6c00e85ad02ee16cc2d8963d05fa1cfc0318061024a06b40eb842b039e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc27d84f905e209a42b183ed0d6e56bc46482bc808f17149d3800700ce07cc2e082e308d21ab43538047060e13ec27a8269248e0c4c020818129d606d2023c46905c60c2c27d8208808313bc2dc40078b5a001c0208047020e1d5c4ef4047800e011c3ab9236808f07cc003871305c6543c18591e50e1e1704a8c8757203a594ca4983b480832844003c2e3009e170439e804502da05d40d68505008202f409088b3000e03d416085bf0a5101062638552800f1cf417181f3009e01140b6812d02ea06b480e94b90d2e01fc8f280a9076614148168007058a535c20480810082589440586ad1166033c1ff8403060e177c051404183ba0b1c11b8a88800f019c39e82e3008a14140f9804f025a05d40d6901d29721a5c03f94910152001c20480810d6220b2003c2e323ca1cf40228175035a4074461806729724e6c3db85c103e6013c096869700fe04a405482f3000e0c2c0e0826b008203540a481228083010420090e10892438a020d135089244e2003c73d05c617040f9804f23ca04b40228175035a4074a5c806727361a5c03f816d118604a4054851502a6535c04082e70cea1ac43568041047204f4023800722710706185826b205e100480b4129808a141434b8221266209ac9af950f00ca04a429488b3010105860e08f54808307dc998400781aa0104278913303a2001a09ec3ff08020102067c3ff0521019e17181f900cd01fe171832d025607b4b0c824c80cf04f40f982e300fe019c06793312a020904ade40cf80fe0b8c0b08373027a531480e83ed0ac61cf49d591bf057a08f416d407f8e7a07aa033c73d02c204841718373203a07cc2b183ed00fe5314067823300ce4cc20b0c6590ca204f416d823d27ad03de07b823d12bd04f609e93a700e207cc2e0815d02c2277418981b59016047209ec07900e209a409e83ed203904f6171837300ee07cc39e94b52662019c34d94c5057a1ac409081b50b0e48b45d94067a96a0b8c1b9901d0e7a0aac0ed91bf2b361c540fb813d00cd07ce1a1834105b5049e093851d03e50a46201954684d703dc9ca4269866e0ce40314007889e001a131c3c129d109462c982608457058403e4229ab960e3a0bec257045605f415f421384261d743b084e718d1084e109875f18ce02d46ac421398d602d46ae414d834226046bf413f87d249dc1f5412f80b60d3c5ad40cf8c92246a04dc5c3070900ce0a58033037a026a019cf41202200cc82e407da9f252941a681d701ea00340a686bc806b08f4168803500fa049205ec73908c1014e02983a4816f10844c540b1a29e42040e18fe8801b102401a800d002a02c427d80f3194e0f62058d1d3006900e6053964f298e0b0a01ac035002a0c4c006862907b100d618980bd001b007c00a815d001a10e427d84f905b608e41898039027d0036b41871d085e00d49c4815d0026007c01b80b11922104405b82ad04d218c413580cf01da039c9cf8307060a0bfc281851511c227acac9840f0f9216e46f882a306e6211c890913b22ae456c8408229001902c600f80150e4a1af427d84f902520b2a009c58d1086004c058829c8027004c2b3858d09f613e4359842b017b52bc29140b1ad06004e2b3842f0b1a210c00f8015006e1c74177816105d60bb430986310c6618a4135872506f609441ec88e113d60ab410980cf068a0bfc14883072b26103c05e87c90b7237c41518373108e02c4404881500263ca478481bd1e71004e0c8848f216e42cc82980131f7102c63db803505ce17d40288849102a098c1648589138a4abc097907d073202c479442ed8ace163400f801505da1af2175c2ef02c2159c2c6801f002a039c1bd82eb0d790bbe2b3858d003e00542e682ed89f60bae27c82cb827e19d4733944b00ca4d6a09fc3df07b2057409f842510761672152cf0b1e5606dc7a5421f843e053a14ec56700050a5e06d948903090a4617f815284db1a0c5448015046f1d845434145828a13a2111c3af009e0ec2007c223001e0cf2112c4ff062d088e9c48aa8801f4e2455482230ec2003a111c73905fa1c1c20480150ace0de41ec41f58c22533430741cb8cf6378447a85b883833cc40db81b11e2253147a041af839202e40c3832881f319bc23882ec81c7038c07c41a18eba260a0c4c45113c5060e4db880a81d3136c074414b805623120a3c3c711cd0506288829c825b1cf417741298b8e0ff208cc6630a8d042e0e586ae80ab0d8c02a41098e6625ca074c0e904d903f633c84b281f32ab455c838914ed038e071838b2c11038e5dc839f1955037690f829681b7281c3e540d9854a21c44dc8a0681a30f440d7814b0eb6244a062c4a105f605a46814069805642e40e08fe88063393439b8068805700ac01881030df601a639e87390e760c843ae805d917e0342018c02b1c9a040a015c05d2b0e01743da830500ba00ac01191ee805701748f794970b9a00c4a4b90c300563d0485080d90f6a393402e82370a76147485f844d091a01a486084450f8e20cc07184e1215a12fc822406988ba5132018c05d023203743da8903041a03f40ae830523de008c085810906ce04a4148813f0a420ea406280f900d21c2406d822128fe27a44818141288e04b4018800c828307d4a0685af018d04b688481831f15035e268822301ae050208cc0dd00ba1ed408c91ef0212) (ReplayFast.packedGroup 6 0xeb20eac1850866202a0e8c6d301ae1f620e3d3bb0551022e4f5808b2c19002e0058b85017716b4084400ba712002c5b985b30175002e0058109a71202ea005d389048a2e5c33883950b622dec382825109fe1a4c08486c30d9a002a0c8d389206506060c08e33032236920c0c1870301070682781911e4906d61d180de830306746d0414d9faa00c405c8fc3041a1f42018c8570061038e7da81911e0502be0c0819913d902a672081871cc5014e39e93470196475491c87b5027201c41808374805f42ac0f34003a71200dc00180af01c616c42d782f90b52053410b859302d602a402981c912f200bc42c87b1037e071c1d981b4837f4e2410941b5a71216bc00182f9015e16a42d88037029a164c05480e300a63fb4b4183f91fc505fe2c992fa806700cc4394121a3024c642e64003a71204842e280af0b6216bc17c85a9006e06d40e0800302f205fca5a950c82ff49ccb41894680074e2417c85af024216a42d880af006e06d40e085c512b2038c0ca8217037e05ac0bf83af260e000a0bfd389217205fc42382e304aa0dca0e0d4b3005506d62c9819482434e2405780e30b6216bc17c85a9006e04842c98053005615640d04053a71204842c9821701be02e49398179000e53fc1ce8052835b00ac05c40afa71216c401b80bb0b5205340b585af05f2073c05783c70ebe35640da869b035a337437f92cd121222bc45586c50f0648cc1c08d3f2c0e05f49d191b3181a105430995351b0d06d69c4875f1ab211cc1e3821318ce071c3d787ab0d9221420d6d389015e1d7c2d8803701760f1c0e785a9029a05ac17c869b035a2564606961f1a7e05f4af393a308ca0f142b0835c835b4e242e284f5002e428487e83dd02f102be9c485b1006e02ec0e785a9029a05ac07182f9015e338438c81ad07660ee41e18d1718d61cf417494b506360cd40da83b10466070419c82da835b4e242d880af19c200dc05d81cf0b5205340b582f9035a06d40e085c509ea13e427d80b704d216441d290a12a8e05e20e0d3890d3625642e68c112d06587caf38d42836b1a6c2b0855d0a7217041e2916f0d761f9435e41ada71216c40578ce10e3216bc01b80bb0b5205340718559271235740e7816b042631ac0e387ad100e4b7c211893e815f4e242d8803701760c341df856f00074e2439e803705f20d1ca8782e323a602bc001800709ea0c141d087c303050686a6294b30b99038e9c485b105f214f4071820d28064b1442b8031034216449c4833b0cbe17a405b41a1a712038ca0192c5067616c42d4814c832b4e240a641819f2e061c7ca40e3a71214f417c928a813f4e2404f8013178e1d845e4409fa712027c5e5875d1791027e53b8b150b5a4e2404f8b9f178205ac2d982f90b622ef40548bbf016a1a4c7e191792892108c21494cb1789027e5e0809f07c216c44448c7f0b660caa04fd38901c62ee45e48761178e16b400a8bc1162a2eec04f80f882fb1a6c33c960709ea579cb0284b305a253da0bdd347057905d69c4897c82db09b453d40d781ae0ada04fc3b9126e0efc04f8c9c82a712ac3f98149878e23720a3d345056904be0a3812e827b465c6c3412d87160f3c12485931e850316190875f018900ee14691810076525a094c13b07d1049e2dd800c82470904a4741218342260207bc701129103d6120835281ab580c13040cf90ca323c9d840a9a3aa00aa051c59302d646f49f1407fa3aa3f2c1b08fc8808f1c1439781d50e82011a033ccdf0eba337202fd2190879011e16f83cb09fe3b3c97484ff2b4100f629b841880771a6c0be40358076331c2d8803519b500ee5a4803b2712336201dc03b19b614ac3b08cd7002a09742d985ad196a0ecc6608ccd229621543f08807007a32944448c2525e656d40e98429081a335201ec37f01f100ee3af8cd7006e004c00a8cc7196a00f466684ff22821dac458875d19b200ec0ca8cd4807b167c3ae8cd8806b00dc3ad8cd6805f164c01e4007800e10e41718007005e1af42338035041201cc288873d13d6019a01ac2e3000e00bc35e824108ce27ac80e830b0e7a156401a94d30276140c0e585b90d32042c2094035800e00bc35e8241006a523a017c02f006b001c9d3829c805f00d4023851b008e00d42888035008e0b8c39e800700be08f4017806780ce4072017c2e30e7a02bc083866304b609644af803f005e01d42828127008a181421f85ab2699017e023803505c608f49d3873d06de0dcc4af80ef0f6a015c3ab811c806b0b8c11e8007006a1a5c8f2922500be028c1a5953d2a4606a433d807f0d6a472431a40a385c600d48f28697047a001c05182d707be19ec9e840a3806a1a5c17191e5244a017c11e80a3203a05ec2c2800700da0c2c16a84128147257c1b5825d2a1d017e171830b047a001ca8883732a46017c036834a806b0b8c18593a7000e00d41b9865904aa017c1dd806d0266047201ac2e30616001c01a901d007e017c2f781ad044d00d60038439006a0b8c39e80ae806b0b8c11e80070e7a011c033840902da16e4051948f006a0fb2051c69902da045436b820106d61cf418f8097245a159416c81e880cf011409d8727291d011e21c800785c6019c00380470d561ac407b837300020102023c00705c6011cb29901d06e6028c0ae84ef09f613e417882690bc20a02051c30b2ca6)) (q (ReplayFast.packedGroup 6 0x16b40ff822515f5025608e85b100a200441bf836904920edc2d985ad04c21d84573809515f502d6059876100220dfc2d8805106f22a1c12385ad15f613fc2d98ae72aee0982059c379023902460068729068215ac2e580b30d7901963148c9080230aa4032801101220cfc0638051016a2b3439c800b0e0e16b4009801505fa2b0c0bc826102ae02e41c08ac5055e1bb417a83ff2595031e01b8064816b1d74154409180ca01e62e1800c80230aa42d9801080cb2b243b082a880772a0415b858f02d90076578801d16f60b5c01d8c4f0b6616b46a4817f1abd00ee00583b305ae00841f18cfd19920b7c96a85ad1abd007600e8d6c80430f84005401d8eba0b5a005c02100161e4436b8883081231fc2d987390a42019403c88ed003a03ac063890d007501e600588830d4631fc2d9807500f602443f440658042002c3c8840926b60b44032807909f2075c21c406585a20b3c03240218aca002c2e08223003b002c35194d118fe1aec49486bd046a0aea005c0b50b6616c463f825d0b5a37c40058021019e102400e939b042204848c080f50d79011e2c98cb28043011c01040cf84ba00742e280c18d7a0904942401d803a02d412e9584816b1c4c6f84047808e1d845c98b7b16ae08645b9404784b20bb417f824d24ae0bc2010cb2d16660bbc5978b2b166a19042c982e6803b37c437985ad08121a5ca40825d032231fc2d885b3003a00840238c21183e309c611826b18521904253858f0c264e8c60e4047832200741df85b30b6231fc12e8697290210242d68df10de6008487a8211204a437421a8368804346ec87a82c50042033c12483cf01c2011c05a82a11fda1f743a395e8808f0f3c0238d4701820a7c3a3912c808f0f3c02381311a9a081c06940e1858a038465f812d156103861e78249016a0a847f68fcb0fbe1f743a3883d230612741ab95df198a333c0d886cf258d033e56380cf1942328c64f8ca90c82163c253849b1939033e1ea820721aa3f6c0db80d28043033c563830b05f2008422140cf84920f3c067830104d20e0c18340cf819e0a3411b857905e5033e1e7813101a6081c070826d02de033a00ecc7f0d2e52048dd8409032216c42d981df04b20bb417f82ef08820f2400e41df84ba077c3b08b3483bf1a5ca40825d03220b1463f876117262d2c0ef8b5684331d8492b8b4a842305e40ec41df86fe0a7a0c8c06f1be1025627f825280df1d5c005403f86c2001c7bf401793d6492401f400b8db2084400b800b06ea093c32c8651005f593c883400b8e26005c204870f04221b641ba81df049e16cc05f80950e0e1c44017800b0ec20c4c220801c8017002c5a5402fa736076200bc7110e26409436c85b3042202fc387821d0e0e025436b8267068e48dca8c802f0ec2013c2d6840923a6005c03780df166900be1a392372a3254f421f9025043a0c4c00e91d3005e100c7e590d521ee0a64190401d849a064400e82f0842316cc38786d90d46095498285ad0422023c8c794f100e653bc10c42118b5a53bc10842238ad20f12108c2550d461c3c3f182c3046208620f4c09d03e5002e58e800b1669034e9cd9072812b1d5c04a40c19a8e081c65e4095812a1c1c38880c1082e07a2060c7130e0e034a05fc36f23aa0dd204ac7130e1e1c1c38880bf0182013c0498223042208b404a82aa845b25d411b87611acd088e66487610601084617d8761189d03063838713068d02fe108871304be0f8405f871101261b64982816723ca0ddc38384090b5a088c04e822d05fe0304146422d8b2a1d841e98f8484470aac578822d15d5084636c91e504be088a0e8c69b0cf6092c4ac82b50799006e39d869b0cf6063c12582cd12b20c6c24084831d2e0af40e883e90422006a0f6c38919e21d740f64021840e1a34010438983da0e043b08cec870316c404981ed05fa33a437686690b6616b40098ce319ce49d43b588a30e920e5c55e436780560d9c09c437b832a0de62b3800c822f109c1ff81168513422c30b908881e352f4144927927b256bc23480f086df095491c4165841a037a031c46b02ca018a1b3c20d01710d661f481fd07d9006e39d835900350d6e2c1835a827b4e2409e4067a712019a14ed3890539088e9c4822286bb4e241c640b7a71202da02ed38900b903469c480d084174e241054353a7124a4207fd38901fd0d3e9c4897e823b4e2408e4087a712021a1a6d389138d0d2e9c489a081c34e240704349a71222e21a2d38910110cf69c4887486734e244234337a71220aa195d3892aa50ca69c485de802f4e2400b4321a712319218bd3892a990c4e9c493b6861b4e241d7430ba71232aa183d38919a10c069c48cca85ff4e245be42fba712314217cd38919f10bce9c48d4a85e34e245ba42efa7122cda176d38916990bae9c48b0c85b34e2460642d7a71235aa165d389172d0b269c48d12857f4e2457e42b7a7122a22156d38915710aae9c48af285534e2456542a3a7122ba2148d389170d0a369c48d6084db4e246bb426ba71230aa134d3891985096e9c48ce084b34e245ac424da7122e52122d38918d508de9c48d6884674e246b74227a712345a110d3891b21085e9c48d5c84274e246084201a7120ec20fcd389168107de9c48b6683e74e2465c41eda71233ba0f4d38917e9079e9c48b1e83bb4e245c741dba712) (ReplayFast.packedGroup 6 0x1f40bc858500bd020e05881790022076c041834b0b563f3403b40e1833e0694287407782f215fc42b801914420624086810300ee111c055d3a120c5020e0ed80b102f2215c00880e113ee15fc041875703a9020e058885701c205e42c3808907d61a6c0c78083298602ac0398071085a0a2a072c3eb07d20cbcae240e1816205e400881db14423f3405840d5833a3ca40db8f0881a702bc0a640d1803224cc0a640b183b602c2063c19d030e0c22058c4090456082c00880190f6a0614463940302060252051c15500f9021e00185b88103061409c80e5050e051a02ec67b00b901de8a79081016206e4a5990f08087068c021406d81de04da034c15d00ed018e3948122806b0d341ae402d8482018a00ec857276a041c21c86b10d560202004c3fb001600641dc83c707860efc01a808500ca007412280c7296a095434d802d02e6002413d85ab064e53c2016c73d00160c6ca5a8201010e085411082550d3600640ca9449005a07f49d181510256184c05d8419094e08ca016c00b032a04740b3961f016d007639e800b00321d84634821506364c1ca5a8d8f010e059c08e8201005a065403481eb003901a62c9867100161a6c3b0872f0146587c12186ed016e356c8d88d88805b4c1c0b382550ec200b41458675016e04f42ca91732c3a1542032c0670ec2096a01ac01907f20fec1e183c70772002c01b8013002a01a40b3803500ca01b4097824506d2314c6208c6305d219bc37680a303ca0dea036c01f063653ac19d8201296a071c00881ed17aa31dc0fd8d0a806b007c1df83c711ca2aec12d8cbb06361a6c3378051013a45cc3eb87a50f52191441388a50932154426f806d006901a600f83c7001601a40a988e52a12095418d833c80d3002c0348293025d01a600f801306364c1c1868011024e01a2063c227048a4c1c12d40c5831a410c0c590bc817725e40ba821680b303a402c40a785120d44248848b1e5d029632a86612cf102660f4809e810f0144109408592f6089c3af82c880ef08e4316405f82b6058c204852280ab13bc34c80550672017c21c85690aca098a02fc05506721dbc8e940558812021c27786990b86017c04583f101da0d8c02a81f080bf13bc2d5817900ee021c51985af0022170c00c869909d2036c0ad90dd29f2075c6f089eb0d7a042c07383ab010a017c304878b0b3a188c09f9255066a03445054087803216ac0bc84ef053a0474062957280f7164405b40778b5605e4277869900f601cc03b94a504c610e414e8339023a031471e80dd0f6a146c099406fac9e001a02ed40b1bc213bc05388f3087100b620381c480330de408480190ec201741bc810900321d842d8801d001e00b433c867516ca106c5c6402d805a01bc1bc810900321d8434b85b1003a003c35a8613047e021c5c686690dda106c5b285b301a602643878625014a10542f18861249e0352052c5a101fa12c425480ef0fa615a418e40998b424fac1888439061e12c2043c37902121a5c01686b50c2600643b085b1003a4e445c985b301a6094404c402d80de0de408480190ec216c400e800f09be13d427786b30d622d94069858f083649d45c68855005a4672037c379021200643b086970b62007400795e716ca01bc27780d3010e2e142c79275083621545c692810cea566c35b962d1725021e1bc80ba80df0de408480190ec21a5caf38b650b62007400786bb0cea2e3420d805d8b5a2e12027c8e1235608a200cc5ad0b620bfc1bc82cb0dee098400583b30d2e0a4439984ff00324894176805d0a9601bc02795e7018e179c0fc80ff058a07740e48509100a1012037c37900324894037800b07c20bbc2d882ff052213fc130869703ee21e40f380a5068d017600c85b301a60a442d882ff06f20b2c37b82610d2e01749d183450f1e03dc211956d0499017630985b105fe13fc399837905961bdc005869700de48941f085b305da0bbc06984730f26093430f81dd0dd61c84449888f21ae14240f380a503f1006600583b30b620bfc12c80190b5a0a4427f85b301a611cc02e82470492079cb0382ee803300642d980d2803300640fb405d8522017412c40198b5a16c417f846f04b20a4427f808711060bb400c8260810f16c417f829109fe002c1d9825905de092402ec261010e017485140d385e21d841bc8b72812b1e5c4348a1880a301442d6837901a50146028875d151601440758095001e03843ae837b17ee13fc0b5857310b21dac3d888a305ee15443b0809f03a6303c032c70d00c903ae2c9837a81c3014401b80d38ec21d7460740cf861a053c1004051819e002c1d98051012a003c1bc80d30ec22f8407c8bd081a70de42d980cf012a0144010876117c22fa45d4858f25f62a1a067c09506f2121c028800f0d2e16c4af380c70f3a074c3768761003a028c0b640c78b42461c20f817d0776581204ac76106f22c72028c5ad0ec20de45fe400f872e025408e839100a20e5c0078095072a01bc3b08697014a2a1a04ac39100a20e5c00783770122001a028c397002302cc2d980b306f216c4028809505d6004415180c70b5a0afa063c47300160ecc27f826125d254fc42983690fde0f8c15682df062902561bc8761012902d62778958812b047405a80950496004439c800b0b621a8c44183b300a2098455b83a7059a063c2d98e810fe2))) (q (q (ReplayFast.packedGroup 6 0x3402d843880f7000402f94a5146600348e9968301da020a00dc0270002017c00c80030812002c00d80a50b8a25641f5812f011202140b4809f1c8216ac03d409f837e4c647dd4089805623c200dc0270016102400180010032022400d8367035a00ac068827f04f24374072843480370064000800b081202140b4805f00f616ac00d83eb025e10d484b820d0162031a03dc087032a0a0c03d4089801619ec39d80310302021c13f8de0804f009c02bc33b0455009e01382e9074202241958057053902260138409011200641b08013101e06b204ec85702f2161413e409981a60062044c33b03c6017a041c67b13d6468c07b40738d361e7a036c067067101ae392806d0d79019e0c783e680cb00641d9880b285a020c07080de80a34094987402d805a0dd2027c00b016500b6ad881d88023173423386bd005a013c3aa400d80ae019c2e0800d0b8a10240328857041a0064a6285c50812002c27d84f509de014405b80bb002253fc0b0819b00d63f52008c59500e603547a48fc9013a03ac973801080e7069c0cf8f0300d703ac973834d000e0ce202bc857003253142e085c5081201ac02b820d02ca01cc05581a7033e13ec02895cf1e4a070c781405780ae202a039c5c510ae1024a62801900260592035d4610b82015c1bb85c5081200244b6406790ae49cc1b085ad0b0a04a2032c80b0b82015e044813480a327dc00094b0803b002c043869909de1024916801d00a257d42e19107116614a2028c05f0e7a0dac0a8800309de00740e594eb08120ecc0c193b508710076204805f06c25a0c00e800105aa0b4c092401da986102400e880a809b0b8c998804182760db201dc5ab23aa0d52010c23d2b950046109875f05b1003e005800f12b2015c39e873b0022000c020400f8016008401d80510016006400780110292073c3ae8cad002600540b48e0b1975003e00f803b00a2003c0058019006e004c00a875d157632ec0e7809d081201341078cd2809b0064026802b00c6563c98e879b0369018e015801906ce3d04788931b037a3cc2026d4eb1efa49440048f848077006415681cf0016096c1e3803b04d21a3c026873b0b520c0498588ab0f46015c04f83930efa0c2c12a828b0132008400981ab02ce003420485c3256206b202bc67b0496074416689590636035cae283e9045e0002026c03b055a002c043403b8032002c15681cf016a027c2d5830702d6587c0f980150041009e19d805e804301943af8066801716c42d686970e72008491287130812009c005861b0075002e00580210e721a5c2d685b1244a1c4c2048027294a28cc03c805f020216cc0ad850529f210c418f806a8077171400881792d06072c186833901b5009e02f82e1002205e402685c100ae04e40ea830d06a653a2010c37900e6008400080a1081216c421b869701960304039840906f2009c0008021003216b439c80b907e60d1c03185c1009a0da4163803a80c710e403186bc819703041bc8073001616b49398007068d03061bc950c808f0d2402381f280e70de42d8800b0b5a1a5c39c84090eae54340394075ad060302039c05f02f2004402685c10286004400c80e70f6a061408183e502be02540e68338809b173427d84f503e2013409c40278b66008491285b10d2e032c87a8577019a01d40398071004e10c4035c70f03e90166327805901b100a603594a502aa53e498d927107da00dc014810f02220954ae2800106e6086c38a80ce807b056401e811f066609c2074c53f0971039e186895907c9036674b88e0815f06fc7f240a5a6364e7c088820302aa1714a7c80a50e7a544414789eb062d02960aa81d701da01aca7c85c526364e7c088820321ba006400880a50b7e036418688e12bfe072a052c101020a0cbc052405d8b76037c00982a5001616ec2e0853b01be0fd424780b7140a13a42dc40458226215c022400181ea0d1c912811d0002017491280868003489408e800101ea549a000c409000202bc27a805a819306d47ea81971f4101fe00c807f0332067c7fb407f942601fa057c00101d20f7402e8019244a06fc1d980f5016e02bc9da818304de039a057c01901fe03240a680af280614740af89fb05b6288a07fc0190e7a060c1b39403141a03fa000c0e907ba017400c9225037e03d421c812109f613d4000814d015e500c1aa884d01ff06bc07140018cf6093c1b0800104de0e1a07cc07b032903a607480f9049e4e4c1bb922501ea01740048295003206fc17480bf01fe549c7e540ff839e0062074c73d01fe0c6c074405d81ea017207fd22501fe59a412240ff8e7a0c6a07cd225023903d60d480f514665294b4185c501ef19ec50140f58742001a075c4bf037d03a63ae834e81cf016c2cc85cd01da0b041c2405b8b52166428185650ace15a407480e700b6098c1e086bd24f21a5432c83db047618d4a49937303de0a1429340e98b8615a42b285ab0e7603a42b4856506aa195c13140e98b0e098c33d818f07821af432c91d50735016e2e185690ace00642d485ad0b3216ac281873b268e039c13f828704f2516400080e90636037c05d811d0d7a0f6c02d83a128dd016e00c89f700b6111c4b540e982764942073c5690aca140c1aa8cfb0906195c47082632a3d00f601e811e816300649a389f703b102aeb0d808390de02aa02fc0b10106) (ReplayFast.packedGroup 6 0x1c00280030812171400c931b12b20fbc4978089010a05a404f8e4120aa16ac0a8801a801f0024008951100160014009803700321024007931b07d20222007c40900120044a88800b001e0052008c00b0012001c002805f000210240018013005608ac00783ed0021005600e8005125e0f9c21a400f803e002400e869b060602044ac400980120c3439e8007067a005400b801d000a002c009803708120fb409c80290042003a00ac0170012001c0028015061a0cf439e856301ba01c407781e100260cfc0134015802a4c7200bc025002d008600c801d000a018c0a580430091005e00e803b00120c3439e8007067a00140184009800e005c961801d00420ce40044021800e00b498e86792912023405e8005004649c49058019002e4b0c19c835902a6282a00bc05f000e0dc400b8021005b0074204818480431cf400280ed0ac6037200bc01d006a002620480da800f00743308659002e001c00480410265002600386590cc2010400b801d06ee001c186835f00121a1a003c0170cb2194400e800704f209cc20e8138800f198c32c832d00be005c003801d026609d413b834301e1005e00386630cb2005c196809100bd005e04886590ca2017c12a802e800f198c33080050042005c01680330cb2194400380f3220d001e003830d04aa54641928032800f00cc01e8021003a001c02380da800f001c01a40478b7e00ca01ec0ed243d00ce01986590cc200f4020c265011500f600e803b881204e2019c021002e198c3308005005b00040c7800b125d0086002800b005a48ec00580210cc619643308651003a00141f3806d04ae0a9c20e8296805b198c33080050002019a010c00506be0f9c125830c802f1964328801d081210d400b94a5220e03cc139895f06190076204802107e20072010c01d000a006496281ad0026008490581d9005a1cf4018c5632a1e0372016c005258a006400e81ad0042482c0ec800b07d1008600980190016001400083e902a607640548102803b0074274800b2ace021a00ec005258a006400e8013035a5a44013401d800a4b14010801d004f000c0058019000a06b4044802b0b8a1af44f588e106aa021c26a8f870501007600e80258b8a001403a401d8042000c00292c50032007400d8025087213e427d82092b7a0d52012c5c10a2223842c54021ad2206cc3da401d8382061c0ce8f22803700140238131012616442ca828c802f06340628193034a402a008c02d0031001e95f8338800b001c02b8004800f001c0068010800f001400d80190006102400385c5003a0cec9838201006a517400b8184803b006c00c830d06721ed40c2920b002f437404a4007800e004614e8004800f1024002801b0676080402f807d006a0ba4038815b01b60dcc03080ac800b001400385c5002e00440ad94f90036002c4f588e106aa021c00e830d00a90076170830506e5005e00d820100be01f4a5a82e906e601c400b4011800e17142e184092d06004430d800b11c212e41c280f8802300140039683002217142e18409003200ac1fb801d006612ba00ec0050812001c005803100364c74a448145004a008c1de80868023001c00180a50145001e0028409003600640038139030a482c100830d01321cf49129307003a00440df80d109de10d401e8438803b00142048019035a0046002801b0812001c0c2830d260e489409c920b0132004400c4007800a1024001801b00324374003830d06721ed49058094800f001400c8409000643740d6873d244a4c1c00e800700b200ea00ec01d244a001400c8409000643740d6801b0876001e0038086803b001498392250032102400190dd035a06bc0718011837e16ac003c29b01f100160139225000e021c9168409001a215c14d8011000a0d9400e8205262a19d408a81072ba100760018007004e4894043800d08120044002963506ee1a6414d801d294a28ccb41879f09aa1af438b86090895007600c80f903690016174801b296a0db49a689eb020e593c00240118036009c912800d00061024003808700220a6c916836107ba00740378de11166008405b8329022d008621380b680231a649168857241653aca6184b51ce6054423195ef06d604641eb844a800f001c2d5802702e21614204800d10ae006c00c804104020cdc18c804d08725144010801103764684029846700e500460b9920b277a0042026c5850036010406780070812170c9ad40418b0a003401382e910ae006ca5a804d2c9e27ac020404d8b56009ca5a82e929ca001c0b88409001a489400c843928a206fc032807f0191001e0068027003601740268439000e4ed2026c01b004e01742c2806910ae57d40ad94f9294a0c94026405d860a080201cd4eb016e017426e81b9014d009e0bc85ad0036017c07d963500ee041c5aa80270b560acc19c830d00320c8c19380ab00720ae409780ae80ef006c18681790b5615fc2c2833910ae04ec04d8076803701ec00d80a1010501ee00d807b0143015c00d809d801a0a72013c09d00bd006e005802700360284127811a8143006c013801900be04bc1f5833b014242bc0b480848143017c19d837d0109009e983805f0496006c16692e70d36009c205817b07c60cc4043835b0e76063a013c69b059a092c013925b063e56fa013c0c3292e256200dc027003601ec041c00102f2)) (q (ReplayFast.packedGroup 3 0x215c0048005258a041c0b28013001a025c00084390a3a050407e8038801f00141f48009000e00fc0af800d08710026004809d000d0026004873d000e0014000800f2a1e52c4405833706ca00448c780e90b560814001922d0cea0454ae840038006001c006808f05c600140bb80970b56087c8d080bf0e361af430382dc80230064002804b05ca0142007c005068d0026003800510ae0fa40a98179001a000c0c4896d0b0a161c1868045056201ac34a871a800f00240078007001619ec00e80110d360b344ac9607083a020405b873b110e16440ca40118022002400395110016102400a4007801e002400895110016) (q (ReplayFast.packedGroup 1 0x4b14007800113ee2d540bc800d0872016c00c800502a60c344884001801e001c00481070002023c0bb85ab001a068414e80032769000600c800f000e) (ReplayFast.packedGroup 0 0x27800100f20092000c00b0812001c0048107000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31748 : (runProg 6 (evenMask 217) (s31748,get4 s31748 0) p31748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h92 h96 h106 h111 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31748 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7049,(R u1 Z5 1)⟩,⟨Z922,Z4625,Z922,Z922⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5171,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2639,Z6130,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3823,Z7253,(R u1 Z176 1)⟩,⟨Z1117,(R Z4760 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z5384,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),Z6364,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4052 u79 79),Z7462,(R u1 Z395 1)⟩,⟨Z1320,(R Z4889 u78 78),Z1320,Z1320⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5561,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3013 57),Z6715,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z653,Z4302,Z653,Z653⟩,⟨Z1505,(R Z5030 u79 79),Z1505,Z1505⟩,⟨Z2328,Z5854,Z2328,Z2328⟩,⟨Z3375,Z6850,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7077,(R u65 Z27 65)⟩,⟨Z970,Z4673,Z970,Z970⟩,⟨Z1761,Z5213,Z1761,Z1761⟩,⟨Z2694,Z6194,Z2694,Z2694⟩⟩,⟨⟨Z250,Z3877,Z7303,Z250⟩,⟨Z1153,(R Z4783 u78 78),Z1153,Z1153⟩,⟨Z1957,Z5422,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z6426,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4104 u79 79),Z7527,(R Z465 u42 42)⟩,⟨(R u92 Z1373 92),(R Z4920 u79 79),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5661,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3076 u28 28),Z6744,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z669,Z4398,Z669,Z669⟩,⟨Z1531,Z5061,Z1531,Z1531⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5968,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3451,Z6897,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,Z7140,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),Z4705,(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1817,Z5257,Z1817,Z1817⟩,⟨(R u53 Z2731 53),Z6260,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z317,(R (R Z3976 u78 78) u79 79),Z7379,Z317⟩,⟨Z1180,(R Z4817 u78 78),Z1180,Z1180⟩,⟨Z1984,Z5458,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z6546,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4169,Z7660,(R Z544 u79 79)⟩,⟨(R u92 Z1435 92),(R Z4950 u79 79),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2225,Z5706,Z2225,Z2225⟩,⟨(R u64 Z3170 64),Z6775,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z719,Z4506,Z719,Z719⟩,⟨(R u32 Z1560 32),Z5094,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6016,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3493,Z6926,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,Z7190,(R u68 Z160 68)⟩,⟨Z1082,(R (R Z4737 u78 78) u79 79),Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z5301,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z6314,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4013 u78 78),Z7427,(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),(R Z4851 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u48 48),Z5508,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),Z6606,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4246,Z7803,(R u92 (R u68 Z589 68) 92)⟩,⟨Z1476,(R Z4994 u79 79),Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z5794,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6801,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,Z5135,Z1594,Z1594⟩,⟨Z2580,Z6068,Z2580,Z2580⟩,⟨Z3540,Z6973,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z7058,(R u1 Z12 1)⟩,⟨Z938,Z4632,Z938,Z938⟩,⟨(R u65 Z1689 65),Z5182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6142,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z206 65),Z3837,Z7268,(R u65 Z206 65)⟩,⟨Z1123,(R Z4766 u78 78),Z1123,Z1123⟩,⟨Z1929,Z5394,Z1929,Z1929⟩,⟨(R u53 Z2817 53),Z6374,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4062 u79 79),Z7470,(R u65 Z421 65)⟩,⟨Z1331,(R Z4895 u78 78),Z1331,Z1331⟩,⟨(R u121 Z2121 121),Z5575,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3027 121),Z6721,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,Z4309,Z657,Z657⟩,⟨Z1509,(R Z5035 u79 79),Z1509,Z1509⟩,⟨Z2339,Z5861,Z2339,Z2339⟩,⟨Z3386,Z6859,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,Z7086,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z5219,Z1782,Z1782⟩,⟨(R u120 Z2703 120),Z6206,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z277,Z3881,Z7333,Z277⟩,⟨Z1158,(R Z4797 u78 78),Z1158,Z1158⟩,⟨Z1965,Z5428,Z1965,Z1965⟩,⟨(R u120 Z2892 120),Z6456,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4113 u79 79),Z7597,(R u106 Z482 106)⟩,⟨(R u92 Z1377 92),(R Z4925 u79 79),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5675,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u92 Z3098 92),Z6754,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z675,Z4414,Z675,Z675⟩,⟨(R (R Z1547 u78 78) u96 96),Z5070,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z5978,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3458,Z6907,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,Z7154,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z4722,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5266,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6274,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,(R Z3984 u78 78),Z7399,Z330⟩,⟨(R u32 Z1193 32),(R Z4823 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2007,Z5478,Z2007,Z2007⟩,⟨(R u57 Z2921 57),Z6554,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4182,Z7683,(R u4 Z551 4)⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z4960 u79 79),(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨Z2239,Z5722,Z2239,Z2239⟩,⟨Z3183,Z6783,Z3183,Z3183⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1564,Z5100,Z1564,Z1564⟩,⟨(R u112 Z2495 112),Z6034,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3500,Z6936,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,Z7195,(R u68 Z164 68)⟩,⟨Z1093,(R (R Z4743 u78 78) u79 79),Z1093,Z1093⟩,⟨(R u68 Z1863 68),Z5311,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z6322,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4025 u78 78),Z7444,(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),(R Z4857 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2058 112),Z5526,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2947 57),Z6630,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4252,Z7833,Z602⟩,⟨Z1485,(R Z5001 u79 79),Z1485,Z1485⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5809,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3331,Z6819,Z3331,Z3331⟩⟩,⟨⟨Z885,Z4589,Z885,Z885⟩,⟨(R (R Z1602 u79 79) u96 96),Z5145,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2584,Z6078,Z2584,Z2584⟩,⟨Z3566,Z6997,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7064,(R u1 Z18 1)⟩,⟨Z954,Z4641,Z954,Z954⟩,⟨(R u65 Z1703 65),Z5192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6154,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z213 65),Z3861,Z7294,(R u65 Z213 65)⟩,⟨Z1127,(R Z4772 u78 78),Z1127,Z1127⟩,⟨Z1942,Z5406,Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z6394,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4073 u79 79),Z7497,(R u65 Z428 65)⟩,⟨Z1358,(R Z4903 u78 78),Z1358,Z1358⟩,⟨(R u106 Z2166 106),Z5580,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),Z6727,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z661,Z4336,Z661,Z661⟩,⟨(R u32 Z1513 32),(R Z5046 u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2357,Z5868,Z2357,Z2357⟩,⟨Z3415,Z6879,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3689,Z7109,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,Z5233,Z1790,Z1790⟩,⟨(R u120 Z2709 120),Z6234,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z289,Z3885,Z7354,Z289⟩,⟨Z1165,(R Z4802 u78 78),Z1165,Z1165⟩,⟨Z1970,Z5445,Z1970,Z1970⟩,⟨(R u120 Z2901 120),Z6470,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z512,(R Z4120 u79 79),Z7623,Z512⟩,⟨Z1385,(R Z4931 u79 79),Z1385,Z1385⟩,⟨(R Z2210 u47 47),Z5682,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6760,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z706,Z4469,Z706,Z706⟩,⟨(R (R Z1552 u78 78) u96 96),Z5079,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5994,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3467,Z6911,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,Z7176,(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z4728,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z5283,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6294,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3990 u78 78),Z7411,(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R Z4840 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2013,Z5486,Z2013,Z2013⟩,⟨(R u57 Z2929 57),Z6570,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4190,Z7742,(R u4 Z564 4)⟩,⟨Z1450,(R Z4967 u79 79),Z1450,Z1450⟩,⟨(R (R Z2265 u42 42) u48 48),Z5730,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3208 u128 128),Z6787,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u32 Z764 32),Z4529,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1568,Z5112,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6044,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z6940,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,Z7200,(R u68 Z168 68)⟩,⟨Z1103,(R (R Z4749 u78 78) u79 79),Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5335,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6330,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4037 u78 78),Z7449,(R u68 Z373 68)⟩,⟨Z1282,(R Z4873 u78 78),Z1282,Z1282⟩,⟨(R u120 Z2066 120),Z5531,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2955 57),Z6640,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,Z4266,Z644,Z644⟩,⟨Z1497,(R Z5007 u79 79),Z1497,Z1497⟩,⟨(R Z2316 u47 47),Z5825,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩,⟨⟨Z899,Z4609,Z899,Z899⟩,⟨(R u32 Z1608 32),Z5160,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2607 u122 122),Z6088,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3577,Z7027,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7072,(R u65 Z23 65)⟩,⟨Z966,Z4645,Z966,Z966⟩,⟨Z1735,Z5207,Z1735,Z1735⟩,⟨Z2675,Z6174,Z2675,Z2675⟩⟩,⟨⟨Z225,Z3873,Z7299,Z225⟩,⟨Z1135,(R Z4778 u78 78),Z1135,Z1135⟩,⟨Z1948,Z5416,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6414,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z440,(R Z4092 u79 79),Z7510,Z440⟩,⟨Z1367,(R Z4909 u79 79),Z1367,Z1367⟩,⟨(R u106 Z2173 106),Z5654,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3041 121),Z6738,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z665,Z4365,Z665,Z665⟩,⟨Z1517,(R Z5055 u79 79),Z1517,Z1517⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5956,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3424,Z6891,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,Z7132,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4700,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1813,Z5250,Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z6246,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z303,Z3942,Z7358,Z303⟩,⟨Z1176,(R Z4811 u78 78),Z1176,Z1176⟩,⟨Z1974,Z5452,Z1974,Z1974⟩,⟨(R u120 Z2908 120),Z6536,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z518,Z4130,Z7647,Z518⟩,⟨(R u92 Z1423 92),(R Z4936 u79 79),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u111 Z2220 111),Z5696,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6769,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R u32 Z1556 32),Z5088,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6004,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3475,Z6922,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,Z7181,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R Z4733 u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),Z5289,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6303,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4004 u78 78),Z7421,(R u4 Z345 4)⟩,⟨Z1235,(R Z4846 u78 78),Z1235,Z1235⟩,⟨(R u111 Z2021 111),Z5497,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2938 121),Z6584,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4230,Z7755,(R u68 Z581 68)⟩,⟨Z1472,(R Z4977 u79 79),Z1472,Z1472⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5750,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3259 u128 128),Z6793,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,Z5129,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z6949,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,Z7234,(R u68 Z172 68)⟩,⟨Z1110,(R Z4754 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z5354,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6342,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z384,(R Z4045 u78 78),Z7455,Z384⟩,⟨(R Z1310 u28 28),(R Z4878 u78 78),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5540,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3003 57),Z6666,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4282,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R Z5024 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2321 u47 47),Z5831,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3357,Z6842,Z3357,Z3357⟩⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5166,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2613,Z6110,Z2613,Z2613⟩,⟨Z3593,Z7044,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7051,(R u1 Z7 1)⟩,⟨Z924,Z4626,Z924,Z924⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5178,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2645,Z6134,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z180 1),Z3830,Z7259,(R u1 Z180 1)⟩,⟨Z1118,(R Z4762 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1917 117),Z5387,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),Z6366,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4054 u79 79),Z7463,(R u1 Z398 1)⟩,⟨(R u92 Z1325 92),(R Z4891 u78 78),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5563,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3014 57),Z6716,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z654,Z4305,Z654,Z654⟩,⟨Z1506,(R Z5031 u79 79),Z1506,Z1506⟩,⟨(R u111 Z2332 111),Z5855,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7078,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4674,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5214,Z1765,Z1765⟩,⟨(R u120 Z2697 120),Z6196,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z251,Z3878,Z7310,Z251⟩,⟨Z1154,(R Z4785 u78 78),Z1154,Z1154⟩,⟨Z1959,Z5423,Z1959,Z1959⟩,⟨(R u117 Z2847 117),Z6430,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4109 u79 79),Z7570,(R Z466 u42 42)⟩,⟨(R u92 Z1374 92),(R Z4921 u79 79),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5662,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3086,Z6748,Z3086,Z3086⟩⟩,⟨⟨Z670,Z4400,Z670,Z670⟩,⟨Z1533,Z5062,Z1533,Z1533⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5970,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3452,Z6901,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3724,Z7141,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4706,Z1023,Z1023⟩,⟨Z1818,Z5259,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6262,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,(R Z3977 u78 78),Z7384,Z323⟩,⟨Z1181,(R Z4818 u78 78),Z1181,Z1181⟩,⟨(R Z1998 u47 47),Z5462,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2916 57),Z6548,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4170,Z7661,(R Z545 u79 79)⟩,⟨(R u92 Z1436 92),(R Z4952 u79 79),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u111 Z2228 111),Z5707,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u64 Z3171 64),Z6779,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z722,Z4508,Z722,Z722⟩,⟨(R u32 Z1561 32),Z5096,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6022,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3495,Z6928,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,Z7192,(R u68 Z161 68)⟩,⟨Z1087,(R (R Z4739 u78 78) u79 79),Z1087,Z1087⟩,⟨(R u68 Z1859 68),Z5302,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6316,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4016 u78 78),Z7429,(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z4853 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u56 56),Z5521,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2943 121),Z6610,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4248,Z7804,(R u68 Z590 68)⟩,⟨Z1479,(R Z4996 u79 79),Z1479,Z1479⟩,⟨Z2276,Z5795,Z2276,Z2276⟩,⟨(R u64 (R (R Z3285 u48 48) u56 56) 64),Z6806,(R u64 (R (R Z3285 u48 48) u56 56) 64),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩⟩,⟨⟨Z859,Z4549,Z859,Z859⟩,⟨Z1597,Z5137,Z1597,Z1597⟩,⟨Z2581,Z6070,Z2581,Z2581⟩,⟨Z3543,Z6978,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,Z7059,(R u1 Z14 1)⟩,⟨Z940,Z4637,Z940,Z940⟩,⟨(R u65 Z1692 65),Z5185,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6144,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z207 65),Z3841,Z7279,(R u65 Z207 65)⟩,⟨Z1124,(R Z4767 u78 78),Z1124,Z1124⟩,⟨Z1935,Z5395,Z1935,Z1935⟩,⟨(R u53 Z2818 53),Z6376,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4064 u79 79),Z7474,(R u65 Z422 65)⟩,⟨(R Z1339 u122 122),(R Z4896 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2126 121),Z5576,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3028 121),Z6722,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z658,Z4310,Z658,Z658⟩,⟨Z1510,(R Z5042 u79 79),Z1510,Z1510⟩,⟨Z2346,Z5862,Z2346,Z2346⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7095,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4685,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z5220,Z1787,Z1787⟩,⟨(R u120 Z2704 120),Z6210,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3882,Z7334,(R Z279 u78 78)⟩,⟨Z1160,(R Z4798 u78 78),Z1160,Z1160⟩,⟨Z1966,Z5429,Z1966,Z1966⟩,⟨(R u120 Z2895 120),Z6460,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4114 u79 79),Z7598,(R Z487 u78 78)⟩,⟨Z1378,(R Z4926 u79 79),Z1378,Z1378⟩,⟨Z2189,Z5677,Z2189,Z2189⟩,⟨(R (R Z3099 u122 122) u128 128),Z6755,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R Z1548 u96 96),Z5071,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z5982,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3462,Z6908,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7159,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4724,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),Z5277,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6278,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3985 u78 78),Z7401,(R Z332 u79 79)⟩,⟨(R Z1205 u56 56),(R Z4824 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 Z2008 111),Z5479,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2922 57),Z6556,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4184,Z7733,(R u4 Z555 4)⟩,⟨(R (R u92 Z1445 92) u96 96),(R Z4963 u79 79),(R (R u92 Z1445 92) u96 96),(R (R u92 Z1445 92) u96 96)⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨(R (R Z3205 u122 122) u128 128),Z6784,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z759,Z4520,Z759,Z759⟩,⟨Z1565,Z5101,Z1565,Z1565⟩,⟨(R u112 Z2498 112),Z6038,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7196,(R u68 Z165 68)⟩,⟨Z1098,(R (R Z4745 u78 78) u79 79),Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z5312,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6324,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4026 u78 78),Z7445,(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),(R Z4868 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2059 120),Z5527,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),Z6632,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z603,Z4254,Z7835,Z603⟩,⟨Z1487,(R Z5003 u79 79),Z1487,Z1487⟩,⟨(R u112 Z2285 112),Z5814,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨Z887,Z4597,Z887,Z887⟩,⟨(R (R Z1603 u79 79) u96 96),Z5146,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2585,Z6082,Z2585,Z2585⟩,⟨Z3568,Z7003,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7068,(R u65 Z20 65)⟩,⟨Z956,Z4642,Z956,Z956⟩,⟨Z1706,Z5193,Z1706,Z1706⟩,⟨Z2666,Z6156,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),Z3862,Z7295,(R u65 Z214 65)⟩,⟨Z1128,(R Z4773 u78 78),Z1128,Z1128⟩,⟨Z1945,Z5407,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z6402,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4077 u79 79),Z7502,(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z4905 u79 79),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2167 106),Z5584,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3038 121),Z6732,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z662,Z4361,Z662,Z662⟩,⟨(R u32 Z1514 32),(R Z5048 u79 79),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2358,Z5872,Z2358,Z2358⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,Z7114,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4690,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1797,Z5234,Z1797,Z1797⟩,⟨(R u120 Z2710 120),Z6236,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z291,Z3886,Z7355,Z291⟩,⟨Z1169,(R Z4804 u78 78),Z1169,Z1169⟩,⟨Z1971,Z5446,Z1971,Z1971⟩,⟨(R u120 Z2904 120),Z6474,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z514,Z4122,Z7644,Z514⟩,⟨Z1386,(R Z4932 u79 79),Z1386,Z1386⟩,⟨(R Z2215 u47 47),Z5684,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6762,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z707,Z4477,Z707,Z707⟩,⟨Z1553,Z5085,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2435 111) 112),Z5996,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3469,Z6913,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,Z7178,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4729,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5284,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6298,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3993 u78 78),Z7413,(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),(R Z4841 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u111 Z2014 111),Z5487,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2935 121),Z6578,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,Z7743,(R u68 Z574 68)⟩,⟨Z1469,(R Z4973 u79 79),Z1469,Z1469⟩,⟨(R Z2266 u42 42),Z5738,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z6788,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z766 32),Z4530,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1569,Z5113,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6046,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z6941,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,Z7218,(R u68 Z169 68)⟩,⟨Z1104,(R (R Z4750 u78 78) u79 79),Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z5337,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6332,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4041 u78 78),Z7451,(R u68 Z377 68)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨(R u120 Z2068 120),Z5534,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2999,Z6646,Z2999,Z2999⟩⟩,⟨⟨Z645,Z4270,Z645,Z645⟩,⟨Z1498,(R Z5009 u79 79),Z1498,Z1498⟩,⟨(R Z2318 u47 47),Z5826,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨(R u32 Z1609 32),Z5162,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2608 u122 122),Z6094,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3579,Z7038,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7073,(R u65 Z24 65)⟩,⟨Z967,Z4646,Z967,Z967⟩,⟨(R Z1738 u42 42),Z5208,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2691 u56 56),Z6176,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z228,Z3874,Z7300,Z228⟩,⟨Z1137,(R Z4779 u78 78),Z1137,Z1137⟩,⟨Z1949,Z5417,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6416,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z461,(R Z4097 u79 79),Z7523,Z461⟩,⟨(R u92 Z1368 92),(R Z4915 u79 79),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u106 Z2175 106),Z5655,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3050,Z6739,Z3050,Z3050⟩⟩,⟨⟨Z666,Z4366,Z666,Z666⟩,⟨Z1518,(R Z5056 u79 79),Z1518,Z1518⟩,⟨(R u112 Z2376 112),Z5958,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,Z7133,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4701,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z5253,Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6254,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3954,Z7364,Z304⟩,⟨Z1177,(R Z4812 u78 78),Z1177,Z1177⟩,⟨Z1975,Z5453,Z1975,Z1975⟩,⟨(R (R u120 Z2909 120) u128 128),Z6538,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4134,Z7648,(R Z540 u79 79)⟩,⟨(R u92 Z1424 92),(R Z4937 u79 79),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u111 Z2221 111),Z5697,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6770,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z713,Z4493,Z713,Z713⟩,⟨(R u32 Z1557 32),Z5090,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6006,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3488,Z6923,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3749,Z7182,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z4734 u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),Z5290,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6304,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4005 u78 78),Z7424,(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z4847 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2023 111),Z5498,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4236,Z7759,(R u68 Z583 68)⟩,⟨Z1473,(R Z4978 u79 79),Z1473,Z1473⟩,⟨(R u106 Z2271 106),Z5751,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3265 64),Z6794,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4544,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,Z5130,Z1573,Z1573⟩,⟨Z2560,Z6062,Z2560,Z2560⟩,⟨Z3536,Z6962,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,Z7248,(R u68 Z173 68)⟩,⟨Z1113,(R Z4756 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z5360,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6350,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z387,(R Z4046 u78 78),Z7456,Z387⟩,⟨(R Z1314 u28 28),(R Z4880 u78 78),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5554,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 Z3010 57),Z6682,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4290,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1502 32),(R Z5026 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2322 111),Z5835,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3359,Z6843,Z3359,Z3359⟩⟩,⟨⟨Z915,Z4617,Z915,Z915⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5167,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2623,Z6114,Z2623,Z2623⟩,⟨Z3594,Z7046,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7053,(R u1 Z8 1)⟩,⟨Z926,Z4628,Z926,Z926⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5180,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z186 1),Z3833,Z7261,(R u1 Z186 1)⟩,⟨Z1119,(R Z4763 u78 78),Z1119,Z1119⟩,⟨Z1919,Z5388,Z1919,Z1919⟩,⟨(R u117 Z2788 117),Z6368,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4056 u79 79),Z7468,(R u65 Z415 65)⟩,⟨(R u92 Z1326 92),(R Z4892 u78 78),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5564,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3015 57),Z6717,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z655,Z4306,Z655,Z655⟩,⟨Z1507,(R Z5033 u79 79),Z1507,Z1507⟩,⟨(R u111 Z2334 111),Z5856,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z7082,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4676,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,Z5216,Z1770,Z1770⟩,⟨(R u120 Z2698 120),Z6200,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3879,Z7316,(R Z275 u78 78)⟩,⟨Z1155,(R Z4793 u78 78),Z1155,Z1155⟩,⟨Z1961,Z5425,Z1961,Z1961⟩,⟨(R u117 Z2848 117),Z6442,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4110 u79 79),Z7574,(R u106 Z470 106)⟩,⟨(R u92 Z1375 92),(R Z4922 u79 79),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5672,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u92 Z3087 92),Z6749,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨Z1535,Z5064,Z1535,Z1535⟩,⟨(R u112 Z2388 112),Z5972,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,Z6902,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z7143,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),Z5260,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6266,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3978 u78 78),Z7388,(R Z328 u79 79)⟩,⟨Z1182,(R Z4820 u78 78),Z1182,Z1182⟩,⟨(R Z2003 u47 47),Z5473,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2917 57),Z6550,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,Z4178,Z7663,Z546⟩,⟨(R (R u92 Z1441 92) u96 96),(R Z4957 u79 79),(R (R u92 Z1441 92) u96 96),(R (R u92 Z1441 92) u96 96)⟩,⟨(R u111 Z2233 111),Z5719,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3172 64),Z6780,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z728 u47 47),Z4509,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1562 32),Z5097,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6030,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3496,Z6933,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,Z7193,(R u68 Z162 68)⟩,⟨Z1088,(R (R Z4740 u78 78) u79 79),Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5305,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4017 u78 78),Z7430,(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z4854 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5523,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2944 121),Z6614,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4249,Z7806,(R u92 (R u68 Z592 68) 92)⟩,⟨Z1481,(R Z4999 u79 79),Z1481,Z1481⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5806,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨Z877,Z4550,Z877,Z877⟩,⟨(R (R Z1600 u79 79) u96 96),Z5140,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2582,Z6072,Z2582,Z2582⟩,⟨Z3550,Z6992,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7062,(R u1 Z16 1)⟩,⟨Z941,Z4638,Z941,Z941⟩,⟨(R u65 Z1698 65),Z5190,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6146,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z208 65),Z3854,Z7283,(R u65 Z208 65)⟩,⟨Z1125,(R Z4769 u78 78),Z1125,Z1125⟩,⟨Z1937,Z5396,Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z6378,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4066 u79 79),Z7479,(R u65 Z424 65)⟩,⟨Z1341,(R Z4901 u78 78),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5578,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3029 121),Z6725,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z659,Z4312,Z659,Z659⟩,⟨(R u32 Z1511 32),(R Z5044 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2348,Z5866,Z2348,Z2348⟩,⟨Z3412,Z6870,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,Z7099,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4686,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z5221,Z1788,Z1788⟩,⟨(R u120 Z2705 120),Z6214,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3883,Z7339,(R Z280 u78 78)⟩,⟨Z1161,(R Z4799 u78 78),Z1161,Z1161⟩,⟨Z1968,Z5430,Z1968,Z1968⟩,⟨(R u120 Z2897 120),Z6462,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z493,(R Z4116 u79 79),Z7601,Z493⟩,⟨Z1379,(R Z4928 u79 79),Z1379,Z1379⟩,⟨Z2193,Z5678,Z2193,Z2193⟩,⟨Z3105,Z6756,Z3105,Z3105⟩⟩,⟨⟨Z677,Z4418,Z677,Z677⟩,⟨(R (R Z1549 u78 78) u96 96),Z5072,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z5990,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3464,Z6909,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,Z7163,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4725,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z5279,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6280,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3986 u78 78),Z7402,(R Z333 u79 79)⟩,⟨(R u120 Z1212 120),(R Z4825 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2010,Z5482,Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z6562,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4186,Z7735,(R u4 Z557 4)⟩,⟨(R (R u92 Z1446 92) u96 96),(R Z4964 u79 79),(R (R u92 Z1446 92) u96 96),(R (R u92 Z1446 92) u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5727,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6785,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z760,Z4521,Z760,Z760⟩,⟨Z1566,Z5107,Z1566,Z1566⟩,⟨(R (R u112 Z2506 112) u128 128),Z6042,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3505,Z6938,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,Z7197,(R u68 Z166 68)⟩,⟨Z1100,(R (R Z4746 u78 78) u79 79),Z1100,Z1100⟩,⟨Z1871,Z5313,Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z6326,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4029 u78 78),Z7447,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z4870 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2062 120),Z5529,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2951 57),Z6634,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z609,Z4258,Z609,Z609⟩,⟨Z1495,(R Z5004 u79 79),Z1495,Z1495⟩,⟨(R u112 Z2287 112),Z5815,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,Z6821,Z3339,Z3339⟩⟩,⟨⟨Z895,Z4598,Z895,Z895⟩,⟨(R (R Z1604 u79 79) u96 96),Z5157,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2598,Z6084,Z2598,Z2598⟩,⟨Z3574,Z7005,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7069,(R u65 Z21 65)⟩,⟨Z961,Z4643,Z961,Z961⟩,⟨Z1712,Z5202,Z1712,Z1712⟩,⟨Z2668,Z6162,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z3866,Z7297,(R u65 Z218 65)⟩,⟨Z1129,(R Z4775 u78 78),Z1129,Z1129⟩,⟨Z1946,Z5410,Z1946,Z1946⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6410,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4080 u79 79),Z7507,(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z4906 u79 79),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2169 106),Z5585,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3039 121),Z6733,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z663,Z4362,Z663,Z663⟩,⟨(R u32 Z1515 32),(R Z5049 u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2368,Z5927,Z2368,Z2368⟩,⟨Z3420,Z6885,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,Z7128,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,Z5247,Z1803,Z1803⟩,⟨Z2716,Z6238,Z2716,Z2716⟩⟩,⟨⟨Z301,Z3888,Z7356,Z301⟩,⟨Z1174,(R Z4805 u78 78),Z1174,Z1174⟩,⟨Z1972,Z5448,Z1972,Z1972⟩,⟨(R (R u120 Z2906 120) u128 128),Z6486,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z515,Z4126,Z7645,Z515⟩,⟨Z1393,(R Z4934 u79 79),Z1393,Z1393⟩,⟨(R u111 Z2216 111),Z5685,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6764,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z708,Z4480,Z708,Z708⟩,⟨(R u32 Z1554 32),Z5086,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2441 111),Z5998,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3470,Z6917,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,Z7179,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5286,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z6300,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3994 u78 78),Z7414,(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R Z4843 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u111 Z2018 111),Z5494,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2936 121),Z6580,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,Z7744,(R u68 Z577 68)⟩,⟨Z1470,(R Z4974 u79 79),Z1470,Z1470⟩,⟨(R Z2267 u48 48),Z5740,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3237 u47 47),Z6789,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z780 u48 48),Z4536,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1570,Z5114,Z1570,Z1570⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6048,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z6942,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3794,Z7228,(R u68 Z170 68)⟩,⟨Z1105,(R Z4752 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5338,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6334,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4042 u78 78),Z7453,(R u68 Z378 68)⟩,⟨Z1296,(R Z4875 u78 78),Z1296,Z1296⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5537,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z3000 57),Z6654,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4272,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1499,(R Z5010 u79 79),Z1499,Z1499⟩,⟨(R Z2319 u47 47),Z5827,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩,⟨⟨Z911,Z4613,Z911,Z911⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5163,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2609,Z6102,Z2609,Z2609⟩,⟨Z3589,Z7041,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7074,(R u65 Z25 65)⟩,⟨Z968,Z4647,Z968,Z968⟩,⟨(R u106 Z1749 106),Z5210,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2692 u56 56),Z6178,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z248,Z3875,Z7301,Z248⟩,⟨Z1146,(R Z4781 u78 78),Z1146,Z1146⟩,⟨Z1950,Z5419,Z1950,Z1950⟩,⟨(R u117 Z2843 117),Z6418,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4098 u79 79),Z7525,(R Z462 u42 42)⟩,⟨(R u92 Z1370 92),(R Z4918 u79 79),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u106 Z2177 106),Z5658,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,Z6742,Z3052,Z3052⟩⟩,⟨⟨Z667,Z4368,Z667,Z667⟩,⟨Z1519,Z5057,Z1519,Z1519⟩,⟨(R u106 Z2379 106),Z5962,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7137,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z4702,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1815,Z5255,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6256,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z306,Z3970,Z7366,Z306⟩,⟨Z1178,(R Z4814 u78 78),Z1178,Z1178⟩,⟨Z1976,Z5455,Z1976,Z1976⟩,⟨(R (R u120 Z2910 120) u128 128),Z6542,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4136,Z7650,(R Z541 u79 79)⟩,⟨(R u92 Z1429 92),(R Z4946 u79 79),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u111 Z2222 111),Z5700,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6773,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z716,Z4501,Z716,Z716⟩,⟨(R u32 Z1558 32),Z5091,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6010,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,Z7184,(R u4 Z158 4)⟩,⟨Z1070,(R (R Z4735 u78 78) u79 79),Z1070,Z1070⟩,⟨(R u68 Z1853 68),Z5291,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6310,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4006 u78 78),Z7425,(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z4848 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,Z5506,Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z6602,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z4242,Z7797,(R u92 (R u68 Z586 68) 92)⟩,⟨Z1474,(R Z4991 u79 79),Z1474,Z1474⟩,⟨(R u112 Z2273 112),Z5752,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6796,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4545,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,Z5132,Z1590,Z1590⟩,⟨Z2576,Z6064,Z2576,Z2576⟩,⟨Z3538,Z6967,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3808,Z7250,(R u68 Z174 68)⟩,⟨Z1114,(R Z4757 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z5362,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),Z6354,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4048 u78 78),Z7457,(R u1 Z389 1)⟩,⟨(R u92 Z1315 92),(R Z4881 u78 78),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2083,Z5556,Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z6713,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4293,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1503 32),(R Z5027 u79 79),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2323 111),Z5836,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3372,Z6844,Z3372,Z3372⟩⟩,⟨⟨Z916,Z4618,Z916,Z916⟩,⟨(R u32 Z1620 32),Z5169,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2634,Z6118,Z2634,Z2634⟩,⟨Z3595,Z7047,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z7056,(R u1 Z11 1)⟩,⟨Z935,Z4629,Z935,Z935⟩,⟨(R u1 Z1663 1),Z5181,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z6138,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z202 65),Z3835,Z7266,(R u65 Z202 65)⟩,⟨Z1122,(R Z4765 u78 78),Z1122,Z1122⟩,⟨Z1924,Z5391,Z1924,Z1924⟩,⟨(R u117 Z2789 117),Z6370,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4058 u79 79),Z7469,(R u65 Z418 65)⟩,⟨(R u92 Z1328 92),(R Z4893 u78 78),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5565,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3026 121),Z6719,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨Z1508,(R Z5034 u79 79),Z1508,Z1508⟩,⟨(R u111 Z2336 111),Z5860,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7085,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4681,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,Z5217,Z1773,Z1773⟩,⟨(R u120 Z2699 120),Z6202,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3880,Z7328,(R Z276 u78 78)⟩,⟨Z1157,(R Z4796 u78 78),Z1157,Z1157⟩,⟨Z1963,Z5426,Z1963,Z1963⟩,⟨(R u120 Z2891 120),Z6454,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4112 u79 79),Z7593,(R u106 Z476 106)⟩,⟨(R u92 Z1376 92),(R Z4923 u79 79),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5674,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u92 Z3088 92),Z6752,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z672,Z4412,Z672,Z672⟩,⟨Z1544,Z5067,Z1544,Z1544⟩,⟨(R u106 Z2391 106),Z5974,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z7148,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4721,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),Z5262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6270,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3982 u78 78),Z7398,(R Z329 u79 79)⟩,⟨(R u32 Z1184 32),(R Z4821 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2005 111),Z5475,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2918 57),Z6552,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4181,Z7674,(R u4 Z548 4)⟩,⟨(R (R u92 Z1442 92) u96 96),(R Z4958 u79 79),(R (R u92 Z1442 92) u96 96),(R (R u92 Z1442 92) u96 96)⟩,⟨(R u111 Z2234 111),Z5720,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u64 Z3174 64),Z6781,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z729 u47 47),Z4510,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1563 32),Z5099,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 Z2491 112),Z6032,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3498,Z6934,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,Z7194,(R u68 Z163 68)⟩,⟨Z1090,(R (R Z4742 u78 78) u79 79),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5310,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6319,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4018 u78 78),Z7432,(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z4856 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5524,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6622,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z599,Z4250,Z7810,Z599⟩,⟨Z1484,(R Z5000 u79 79),Z1484,Z1484⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5808,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3327,Z6814,Z3327,Z3327⟩⟩,⟨⟨Z882,Z4552,Z882,Z882⟩,⟨(R Z1601 u96 96),Z5142,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2583,Z6074,Z2583,Z2583⟩,⟨Z3563,Z6995,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7063,(R u1 Z17 1)⟩,⟨Z942,Z4640,Z942,Z942⟩,⟨(R u65 Z1700 65),Z5191,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6150,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z212 65),Z3859,Z7293,(R u65 Z212 65)⟩,⟨Z1126,(R Z4770 u78 78),Z1126,Z1126⟩,⟨Z1939,Z5405,Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z6382,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u79 79),Z7492,(R u65 Z427 65)⟩,⟨Z1355,(R Z4902 u78 78),Z1355,Z1355⟩,⟨(R u106 Z2164 106),Z5579,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z6726,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z660,Z4328,Z660,Z660⟩,⟨(R u32 Z1512 32),(R Z5045 u79 79),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2356,Z5867,Z2356,Z2356⟩,⟨Z3413,Z6874,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7108,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z5232,Z1789,Z1789⟩,⟨Z2706,Z6226,Z2706,Z2706⟩⟩,⟨⟨Z281,Z3884,Z7353,Z281⟩,⟨Z1163,(R Z4801 u78 78),Z1163,Z1163⟩,⟨Z1969,Z5443,Z1969,Z1969⟩,⟨(R u120 Z2898 120),Z6466,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z500,(R Z4118 u79 79),Z7608,Z500⟩,⟨Z1384,(R Z4929 u79 79),Z1384,Z1384⟩,⟨Z2198,Z5679,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6758,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z678,Z4420,Z678,Z678⟩,⟨(R (R Z1550 u78 78) u96 96),Z5074,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5992,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3465,Z6910,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,Z7173,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z4726,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5282,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6286,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R Z3988 u78 78),Z7409,Z334⟩,⟨(R u120 Z1215 120),(R Z4838 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u111 Z2012 111),Z5483,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2928 57),Z6564,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4188,Z7737,(R u4 Z561 4)⟩,⟨Z1447,(R Z4965 u79 79),Z1447,Z1447⟩,⟨(R (R Z2264 u42 42) u48 48),Z5729,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R Z3207 u122 122) u128 128),Z6786,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u32 Z761 32),Z4524,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1567,Z5109,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6043,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z6939,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,Z7198,(R u68 Z167 68)⟩,⟨Z1101,(R (R Z4748 u78 78) u79 79),Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z5324,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z6328,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4032 u78 78),Z7448,(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z4871 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5530,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z2953 57),Z6636,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,Z4260,Z615,Z615⟩,⟨Z1496,(R Z5006 u79 79),Z1496,Z1496⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩,⟨⟨Z897,Z4604,Z897,Z897⟩,⟨(R Z1605 u79 79),Z5159,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2602,Z6086,Z2602,Z2602⟩,⟨Z3575,Z7012,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7070,(R u65 Z22 65)⟩,⟨Z964,Z4644,Z964,Z964⟩,⟨(R Z1734 u42 42),Z5205,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2670,Z6170,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7298,(R u65 Z219 65)⟩,⟨Z1134,(R Z4776 u78 78),Z1134,Z1134⟩,⟨Z1947,Z5415,Z1947,Z1947⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6412,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z436,(R Z4088 u79 79),Z7508,Z436⟩,⟨(R Z1366 u28 28),(R Z4907 u79 79),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2171 106),Z5586,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3040 121),Z6736,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z664,Z4364,Z664,Z664⟩,⟨(R u32 Z1516 32),(R Z5054 u79 79),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z5954,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3422,Z6886,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,Z7131,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4697,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z5249,Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6242,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z302,Z3889,Z7357,Z302⟩,⟨Z1175,(R Z4810 u78 78),Z1175,Z1175⟩,⟨Z1973,Z5449,Z1973,Z1973⟩,⟨(R (R u120 Z2907 120) u128 128),Z6534,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z517,Z4128,Z7646,Z517⟩,⟨(R u92 Z1422 92),(R Z4935 u79 79),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z2219,Z5686,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6767,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z710,Z4481,Z710,Z710⟩,⟨(R u32 Z1555 32),Z5087,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2444 111),Z6002,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7180,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4732,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),Z5287,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6302,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4002 u78 78),Z7415,(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R Z4844 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2020 111),Z5496,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2937 121),Z6582,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4220,Z7750,(R u92 (R u68 Z580 68) 92)⟩,⟨Z1471,(R Z4976 u79 79),Z1471,Z1471⟩,⟨(R (R Z2268 u42 42) u48 48),Z5745,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u111 Z3256 111),Z6791,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4541,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1571,Z5127,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,Z6944,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,Z7229,(R u68 Z171 68)⟩,⟨Z1108,(R Z4753 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z5339,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6336,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4044 u78 78),Z7454,(R u68 Z379 68)⟩,⟨Z1305,(R Z4877 u78 78),Z1305,Z1305⟩,⟨(R u120 Z2072 120),Z5539,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3002 57),Z6658,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4278,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1500,(R Z5023 u79 79),Z1500,Z1500⟩,⟨Z2320,Z5830,Z2320,Z2320⟩,⟨Z3355,Z6839,Z3355,Z3355⟩⟩,⟨⟨Z913,Z4614,Z913,Z913⟩,⟨(R u32 Z1614 32),Z5164,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2611 u122 122),Z6106,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3591,Z7043,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7076,(R u65 Z26 65)⟩,⟨Z969,Z4648,Z969,Z969⟩,⟨(R u106 Z1755 106),Z5211,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2693 120),Z6182,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z249,Z3876,Z7302,Z249⟩,⟨Z1151,(R Z4782 u78 78),Z1151,Z1151⟩,⟨Z1954,Z5420,Z1954,Z1954⟩,⟨(R u117 Z2844 117),Z6422,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4101 u79 79),Z7526,(R Z464 u42 42)⟩,⟨(R u92 Z1372 92),(R Z4919 u79 79),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u106 Z2180 106),Z5660,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 Z3069 64),Z6743,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z668,Z4374,Z668,Z668⟩,⟨Z1520,Z5058,Z1520,Z1520⟩,⟨(R u106 Z2380 106),Z5966,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3721,Z7139,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4704,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,Z5256,Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6258,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z310,(R (R Z3974 u78 78) u79 79),Z7373,Z310⟩,⟨Z1179,(R Z4815 u78 78),Z1179,Z1179⟩,⟨Z1977,Z5456,Z1977,Z1977⟩,⟨(R (R u120 Z2911 120) u128 128),Z6544,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z543,Z4142,Z7656,Z543⟩,⟨(R u92 Z1430 92),(R Z4949 u79 79),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2224,Z5705,Z2224,Z2224⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨Z717,Z4505,Z717,Z717⟩,⟨(R u32 Z1559 32),Z5093,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6014,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3491,Z6925,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,Z7189,(R u68 Z159 68)⟩,⟨Z1076,(R (R Z4736 u78 78) u79 79),Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5298,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6312,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4008 u78 78),Z7426,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R Z4850 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z6604,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,Z7799,(R u68 Z587 68)⟩,⟨Z1475,(R Z4993 u79 79),Z1475,Z1475⟩,⟨(R u112 Z2274 112),Z5793,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6797,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4546,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1592,Z5133,Z1592,Z1592⟩,⟨Z2579,Z6066,Z2579,Z2579⟩,⟨Z3539,Z6972,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z175,Z3809,Z7251,Z175⟩,⟨Z1116,(R Z4759 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1913 117),Z5370,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),Z6362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4050 u79 79),Z7459,(R u1 Z392 1)⟩,⟨(R u92 Z1317 92),(R Z4882 u78 78),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u57 Z2095 57),Z5557,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z6714,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4294,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1504 32),(R Z5028 u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2325 111),Z5837,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨Z917,Z4620,Z917,Z917⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5170,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2635,Z6122,Z2635,Z2635⟩,⟨Z3596,Z7048,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31748 ok31748)
