import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s36884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 6936696429023057936404) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 7969930291925018607676) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 9298113876334496874550) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 846759199962005526) (lf 14967070935) (lf 14967070935))) (node (node (lf 1138699) (lf 3359055) (lf 6936768487716607623190) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1026915279751987244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9371972912422530613306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 855787289937690684) (lf 1958125) (lf 1958125))) (node (node (lf 3422740499) (lf 3424633) (lf 7305766421785276301338) (lf 3422740499)) (node (lf 33538930286613) (lf 1144016568389681198) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 1135026961187029070) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007735) (lf 6493992581253686394892) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 1144013270325116980) (lf 792724800056721446) (lf 12550627475)) (node (lf 833265998702641304) (lf 918833288083767348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881991) (lf 1080989262948466788) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 7010483402019495477262) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3309863) (lf 7969822183543728963604) (lf 1597575)) (node (lf 30239724216359) (lf 1144052852273938437) (lf 936857580318883910) (lf 30239724216359)) (node (lf 516145) (lf 1035927977907241014) (lf 516145) (lf 516145)) (node (lf 811075) (lf 1022408385615937568) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3473751) (lf 7969840199041750106134) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9298122878036193493036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 7896161338824648720460) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 104460249169982) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981059645083369476) (lf 3473791) (lf 738678305993293856) (lf 10182981059645083369476)) (node (lf 134702322458773) (lf 1035945568885194798) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 9298122900026426048596) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7969840193544191967244) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 1144016568994218042) (lf 7674674293757002055728) (lf 12684894349)) (node (lf 105016045559963) (lf 9371900851529957670964) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7010555459613533536270) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3473717) (lf 936830092528189460) (lf 122887)) (node (lf 2751782949) (lf 810742496161595436) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 954865381221711930) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3277149) (lf 936831192039817238) (lf 5301985295)) (node (lf 3288719405) (lf 1080958476622889004) (lf 3288719405) (lf 3288719405)) (node (lf 14698504387) (lf 8855419052257054507084) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 5534662810227242549260) (lf 16980484301) (lf 16980484301))) (node (node (lf 819738705199775878) (lf 1080958477495304236) (lf 828750298540867616) (lf 819738705199775878)) (node (lf 105015777091763) (lf 131949449314350) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 9372081013107238862932) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564533) (lf 7010429358823966933006) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375612431) (lf 8926462030) (lf 8191291214212866113584) (lf 6375612431)) (node (lf 68723570860077) (lf 1035926878395613236) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189211) (lf 1022405085873045518) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040497) (lf 7231979438893234110478) (lf 1040497) (lf 1040497)))) (node (node (node (lf 79791760605869320014184452) (lf 3178821) (lf 7231844335302459260950) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 8412553061706957799468) (lf 1400875) (lf 1400875)) (node (lf 125907840311491) (lf 8412679170193105797178) (lf 125907840311491) (lf 125907840311491)) (node (lf 131956832239816) (lf 1022424879364341808) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 5436219409) (lf 3391851) (lf 6936768489915630878746) (lf 5436219409)) (node (lf 3959857203) (lf 100060793061422) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323533) (lf 963886874261880910) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 7231799293808627335180) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 138547391594542) (lf 999887084515459104) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 9372081014206750490710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 675618015605342222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 8191246182614638837816) (lf 1318945)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1022407285298987028) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 5903633724897170210836) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3408159) (lf 7969714097152671875092) (lf 548875)) (node (lf 99517413499043) (lf 131950456012912) (lf 8191327249606954909756) (lf 99517413499043)) (node (lf 140200551866551) (lf 963870383869182006) (lf 140200551866551) (lf 140200551866551)) (node (lf 139652943790294) (lf 1022425977131155478) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 5033271307) (lf 3490127) (lf 792716003963699222) (lf 5033271307)) (node (lf 103915460059301) (lf 1144008871808450604) (lf 103915460059301) (lf 103915460059301)) (node (lf 1035937878814244998) (lf 9371981919621785370682) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 891816086956720188) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3219847) (lf 7674728324857902694426) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 112158239719470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226540187664) (lf 1144039658134208590) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 6936768482219049484300) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 963870384875814966) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 101717040758936) (lf 981883680853704756) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311441649815) (lf 1144039658134372452) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 7969714093854136991758) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3440941) (lf 7674692292762348781588) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 837764092583591980) (lf 999917870841036888) (lf 88859811084653856798556166)) (node (lf 499769) (lf 9372026953419035902006) (lf 499769) (lf 499769)) (node (lf 1859779) (lf 1022420480244023328) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270128132100) (lf 3211609) (lf 7305766419586253045782) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 981879284820557868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 8855392030659290234956) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1022435875822960708) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147957909) (lf 94567060062252) (lf 8191102054232423186464) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 1026940568519524398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 9298140914424935563348) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 8191210129628363997196) (lf 1859763) (lf 1859763))) (node (node (lf 103364831690900) (lf 1035940073541779532) (lf 7231970450385677025328) (lf 103364831690900)) (node (lf 105015911211163) (lf 9298122882434240004148) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 1022418279878557708) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310257855) (lf 6936804512115580141582) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3473719) (lf 6936669408524805292054) (lf 1171591)) (node (lf 3825541157) (lf 8855247897879028072492) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 1035930175722340410) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 1022413883576811558) (lf 16040911047) (lf 16040911047))) (node (node (lf 9664848006) (lf 3375461) (lf 999881586957320214) (lf 9664848006)) (node (lf 62125695672361) (lf 1144008871808794668) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132727140421) (lf 8855464088253328293964) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 7010402336126691033100) (lf 7584211047) (lf 7584211047))) (node (node (lf 963870385950048390) (lf 1144008872278605868) (lf 8191201133424225517600) (lf 963870385950048390)) (node (lf 135802505339063) (lf 139646433427502) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 9298140915524447191126) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8191020979543525720078) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375563287) (lf 139647037456462) (lf 8191201146618365050936) (lf 6375563287)) (node (lf 68723570810925) (lf 9298239976024551850036) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584816600607743361050) (lf 846754801915494414) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 991345) (lf 855762000700489742) (lf 991345) (lf 991345)))) (node (node (node (lf 1646727) (lf 3293509) (lf 720658409925640214) (lf 1646727)) (node (lf 11611234467) (lf 9297996777246626889772) (lf 11611234467) (lf 11611234467)) (node (lf 125908377247941) (lf 9298122885732774887482) (lf 125908377247941) (lf 125908377247941)) (node (lf 131956832010408) (lf 846777891659677752) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14026940559) (lf 3539307) (lf 7969786158045244817434) (lf 14026940559)) (node (lf 12282405043) (lf 100063611633710) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027697804) (lf 1144030862041055310) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510795824) (lf 8191029985643268849676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 7231916400593078714404) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 7896044232040197341236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070629994644) (lf 9371972930014716657754) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783975) (lf 6789095451536813932558) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319057) (lf 1135026961187028999) (lf 8191327247407931654200) (lf 1319057)) (node (lf 8523341883) (lf 918834387595395126) (lf 8523341883) (lf 8523341883)) (node (lf 1567320846287667276) (lf 855765299705135124) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3195149) (lf 7231799298206673846292) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1135039056553410672) (lf 882809986743828542) (lf 125905692598437)) (node (lf 17047216314) (lf 8486484158687564480566) (lf 17047216314) (lf 17047216314)) (node (lf 14564335777) (lf 846761398985261082) (lf 14564335777) (lf 14564335777))) (node (node (lf 11476770955) (lf 3244369) (lf 7305739397988488773654) (lf 11476770955)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 1135009369001230394) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3441021) (lf 936833391063072794) (lf 14161207443)) (node (lf 103915996995733) (lf 131948912164910) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 131949449314382) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 6936804511016068513804) (lf 2023669) (lf 2023669))) (node (node (lf 10805797013) (lf 100064484589622) (lf 8191201136722760400934) (lf 10805797013)) (node (lf 33539064422427) (lf 1144013269854961716) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068487) (lf 1135033558257041510) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389501021) (lf 6936714440123032567822) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 106501) (lf 3408175) (lf 7231979442191768993812) (lf 106501)) (node (lf 100616656707747) (lf 981879282806931500) (lf 100616656707747) (lf 100616656707747)) (node (lf 3825606689) (lf 918836583800078394) (lf 3825606689) (lf 3825606689)) (node (lf 13134604257418382426148) (lf 1022431475360464928) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13758472331) (lf 3359067) (lf 8191210135125922136086) (lf 13758472331)) (node (lf 34637904994319) (lf 8855464070661142249516) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777865) (lf 8043744298613848326220) (lf 1777865) (lf 1777865)) (node (lf 7315497005) (lf 124807858061382) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 918828891043889196) (lf 7305703374689027883040) (lf 1237015)) (node (lf 34638441930791) (lf 1135026961187029038) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 9298185950421209350228) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 7969930265536739541004) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813719) (lf 1135019265209892940) (lf 846773493143404592) (lf 2214813719)) (node (lf 9224218816401005428890) (lf 981883682867068980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384981) (lf 1022425976460066828) (lf 14564384981) (lf 14564384981)) (node (lf 1148555360443547838) (lf 7969822180245194080270) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 204807) (lf 3391803) (lf 7674539171474529533974) (lf 204807)) (node (lf 12416524455) (lf 8412535047308448284716) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 7896161328929044070458) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 1022424878693253158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731791) (lf 3506533) (lf 7010483408616565243930) (lf 2214731791)) (node (lf 97318323159184) (lf 98961281417262) (lf 97318323159184) (lf 97318323159184)) (node (lf 51132458639373) (lf 8855473095452583051340) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 112159246352430) (lf 7969849211738563002400) (lf 3825410071)) (node (lf 105015642841255) (lf 819754093462863924) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 9298185951520720978006) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 6493929531958414721038) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4228046863) (lf 1135023663390621780) (lf 855785090444673080) (lf 4228046863)) (node (lf 12685107373) (lf 9372080995515052818484) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1022424877082640398) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 8191237152325639897102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3227975) (lf 738672808435154966) (lf 1646725)) (node (lf 12550758539) (lf 7896125292435443646508) (lf 12550758539) (lf 12550758539)) (node (lf 8412670172895966150788) (lf 8855419042361449857082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893003) (lf 1022421581366280248) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3359091) (lf 7969822186842263846938) (lf 11879587985)) (node (lf 12550856883) (lf 954865381221548078) (lf 12550856883) (lf 12550856883)) (node (lf 44535523106831) (lf 1080981565829988430) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177937) (lf 7674539165976971395084) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563942553) (lf 981883683739484212) (lf 7674674287159932289060) (lf 14563942553)) (node (lf 66524279136309) (lf 8855274923874838855732) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 9298239996915272777818) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 7305604285601620901902) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013838499) (lf 1135032459349426276) (lf 855787289467928636) (lf 12013838499)) (node (lf 8523341871) (lf 981884780365332534) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 1022431474555158548) (lf 6376087639) (lf 6376087639)) (node (lf 3162383) (lf 5903651739295679725588) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 6936804515414115024916) (lf 1597573)) (node (lf 8412526037914533249156) (lf 138546787581959) (lf 8191246189211708604484) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 8855464076158700388406) (lf 4228325425) (lf 4228325425)) (node (lf 14899871904) (lf 1022431474957811738) (lf 14899871904) (lf 14899871904))) (node (node (lf 13624270987) (lf 3490133) (lf 8191183113528157863958) (lf 13624270987)) (node (lf 103915460010125) (lf 8043744281021662281772) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 963882476215320652) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 999902478013808700) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 3359103) (lf 6493992592248802672672) (lf 1220629)) (node (lf 101716973625493) (lf 116556286296110) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080978823225868432) (lf 1144052852273938510) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 828739303424589836) (lf 2007219) (lf 2007219))) (node (node (lf 12684845205) (lf 1144014369970962486) (lf 855775194840023078) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 8486457135990288580660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571222) (lf 1144046255204139120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 747675609643401230) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1155205) (lf 3522863) (lf 855765299235373076) (lf 1155205)) (node (lf 8486322021408760414342) (lf 1135001672419229740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806195463340117327904) (lf 8486421110491804434490) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 16443547845) (lf 1022418281489170468) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 882787996511272982) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 8855473077860397006892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107553867) (lf 963882478497087564) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 1022439175163199568) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615582834835) (lf 981879285692973100) (lf 6936804522011184791584) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 1144039658134208558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 9298239993616737894484) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 5682263785514463297550) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214780943) (lf 1144026464598868044) (lf 8191210149419573297200) (lf 2214780943)) (node (lf 4094124077) (lf 1026919679140855860) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1022398488803180558) (lf 14564368585) (lf 14564368585)) (node (lf 8523849841) (lf 7305757407988951777294) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 598033) (lf 3522875) (lf 6493974572352735019030) (lf 598033)) (node (lf 1384613) (lf 837764093925867564) (lf 1384613) (lf 1384613)) (node (lf 97926681115941660810297348) (lf 954865383637680186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175128777) (lf 846773493613166640) (lf 16175128777) (lf 16175128777))) (node (node (lf 3288473613) (lf 3457383) (lf 7969714100451206758426) (lf 3288473613)) (node (lf 131953274978448) (lf 98964099989550) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 6493929530858903093260) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 125353251864622) (lf 7969876233336327274528) (lf 5972893717)) (node (lf 135802505322663) (lf 8486322028001467220020) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 1080981566367072342) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7231799294908138962958) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551960982613844508694) (lf 117656804851798) (lf 882806688208945208) (lf 10551960982613844508694)) (node (lf 139100905971885) (lf 8412553067204515938358) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956382669815962) (lf 1022439170734014478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 972855591012335630) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384601) (lf 3375437) (lf 7010510428015306260502) (lf 1384601)) (node (lf 26941055082509) (lf 918828890037256236) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 8486529196882861523002) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 101161714286648) (lf 811083) (lf 811083))) (node (node (lf 1204243) (lf 3539315) (lf 7305757414586021543962) (lf 1204243)) (node (lf 12550824083) (lf 1035930175722176558) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465358) (lf 1026940568519524430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919390896) (lf 7010483400919983849484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6107127827) (lf 98965107179572) (lf 7969876235535350530084) (lf 6107127827)) (node (lf 66524279119913) (lf 918833285265195060) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151126) (lf 9372081016405773746266) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 8191048001141289992206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528357437477) (lf 126452897874022) (lf 882808887232200764) (lf 55528357437477)) (node (lf 69823216705591) (lf 1135007169977630774) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 1022401787874983958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 693635712649740308) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 7010483405318030360596) (lf 155655)) (node (lf 95119098552483) (lf 131949449314309) (lf 936852082760745020) (lf 95119098552483)) (node (lf 69823216672815) (lf 8043744286519220420662) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587355) (lf 1022420479572934678) (lf 17114587355) (lf 17114587355))) (node (node (lf 1006739467) (lf 3408207) (lf 7010555464011580047382) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1080958476085739564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768226848774) (lf 8855473085556978401338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 1022421581634715708) (lf 1941731) (lf 1941731))) (node (node (lf 3422773267) (lf 3449251) (lf 7969849208440028119066) (lf 3422773267)) (node (lf 31339638464533) (lf 954875276826345518) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 1144034160575987790) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 1144013269854748679) (lf 8191147093527231856678) (lf 14698111123)) (node (lf 101717040857256) (lf 9298077846437966217268) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804653084887) (lf 9298240002412830916708) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 7231844330904412749838) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3326247) (lf 828743701471100948) (lf 1204363)) (node (lf 30239724199971) (lf 1144052852743716988) (lf 972886377337913414) (lf 30239724199971)) (node (lf 516129) (lf 9298194941127789690934) (lf 516129) (lf 516129)) (node (lf 811043) (lf 1022413883174158368) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 846759199492243478) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 9371909854331165917228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270279) (lf 8043735291414593568844) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 1022425980218163268) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981059645284720644) (lf 3506559) (lf 8191093047033168429088) (lf 10182981059645284720644)) (node (lf 6936804533563976614036) (lf 1080981565829988398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 8412697198885266473044) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 846753701934104588) (lf 2056403) (lf 2056403))) (node (node (lf 12684796045) (lf 112159246368844) (lf 828759094633889840) (lf 12684796045)) (node (lf 103916399648923) (lf 8043744285419708792884) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603593) (lf 1022401787203895308) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523604031) (lf 7231916388498450808846) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 188423) (lf 3522869) (lf 5903651740395191353366) (lf 188423)) (node (lf 3288670247) (lf 7822230229749414133804) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 963872580610670650) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1022431475628900388) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723237347941498886) (lf 3342685) (lf 8191291199919214952470) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 9298239971626505338924) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698504331) (lf 981896877006602316) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 5903597691702104670220) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 94566926450732) (lf 8191183119025716002848) (lf 963853893275631750)) (node (lf 101717107957911) (lf 1135039055815114798) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672078421) (lf 8412697199984778100822) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852433461) (lf 7231790287708884205582) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858209) (lf 9060679758) (lf 7010609525898806263864) (lf 6375858209)) (node (lf 4094074925) (lf 9298194940028278063156) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961290) (lf 1022407284896333838) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389599345) (lf 7305766415188206534670) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1187975) (lf 3195205) (lf 7305631311597431685142) (lf 1187975)) (node (lf 3154485291) (lf 8486340038001930223660) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182403) (lf 8486466146488078221370) (lf 125908377182403) (lf 125908377182403)) (node (lf 131956832239784) (lf 1022431476434206768) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 9731956877) (lf 3441003) (lf 7010555466210603302938) (lf 9731956877)) (node (lf 3959873587) (lf 963870381587218478) (lf 3959873587) (lf 3959873587)) (node (lf 1062963875027697860) (lf 1080980466318344270) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 7305586270103599759372) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 138547525812270) (lf 6789194542823244169252) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 7527109350565335220276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 8855464095949909688410) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798679) (lf 8191029986742780477454) (lf 7986798679) (lf 7986798679))) (node (node (lf 270361) (lf 119855693889626) (lf 936849883737489464) (lf 270361)) (node (lf 4228341815) (lf 7822338321638029361206) (lf 4228341815) (lf 4228341815)) (node (lf 1567303803656110156) (lf 1022418280415428628) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 720657310414012436) (lf 286739)) (node (lf 125905692565667) (lf 1135039055815114757) (lf 999902477678247996) (lf 125905692565667)) (node (lf 12819316918) (lf 9298122883533751631926) (lf 12819316918) (lf 12819316918)) (node (lf 14967054545) (lf 1022431474689376278) (lf 14967054545) (lf 14967054545))) (node (node (lf 1812062219) (lf 3539279) (lf 8191147084731138834454) (lf 1812062219)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 1080966173204283450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 1022425979681292348) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3375485) (lf 7969876230037792391194) (lf 14161191059)) (node (lf 103916265447603) (lf 1135019264605519918) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226405969936) (lf 1080990361923141710) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 7231916387398939181068) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 981884783385329718) (lf 828753597075750950) (lf 120409073868947)) (node (lf 101716906541208) (lf 1080962874132250676) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 9372081021903331885156) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 720654011879129102) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7969840197942238478356) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 918828887084220460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094042145) (lf 1135007169977974838) (lf 4094042145) (lf 4094042145)) (node (lf 1859747) (lf 1022421579755667488) (lf 1859747) (lf 1859747))) (node (node (lf 9887797121270329483268) (lf 3277145) (lf 7674701301061115166742) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 9298140892434703007788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646789) (lf 954875279242330188) (lf 1646789) (lf 1646789)) (node (lf 7315693613) (lf 124807723843652) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295441557) (lf 810742499852582956) (lf 6789194540624220913696) (lf 14295441557)) (node (lf 9002857884217955877012) (lf 1035947767908483118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9371927890719907987540) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7674728317161321299980) (lf 1728691) (lf 1728691))) (node (node (lf 103364831690892) (lf 112159112495180) (lf 7305757426680649449520) (lf 103364831690892)) (node (lf 9224227824150620029098) (lf 9371909858729212428340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048106303450790821912) (lf 846753702403866636) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140203773386943) (lf 7010591488410552565774) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3506487) (lf 7010456384819777716246) (lf 1237127)) (node (lf 3825606697) (lf 810742498980167724) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 1080966172667134010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 1022418281623388198) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597698182) (lf 3391845) (lf 6493974574551758274586) (lf 9597698182)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 44535388872717) (lf 1026932873280389196) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7674485122781442850828) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 1144008872412823596) (lf 7231979448788838760480) (lf 1253401)) (node (lf 101717107859607) (lf 1144052852273938478) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 9371927891819419615318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 5682272792713718054926) (lf 16443547861) (lf 16443547861))) (node (node (lf 4228079631) (lf 1026937272199315540) (lf 7231979461982978293816) (lf 4228079631)) (node (lf 103916399665325) (lf 9372026952319524274228) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1022420479036063758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 8191210130727875624974) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187973) (lf 3342661) (lf 8191075027137100775446) (lf 1187973)) (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 7822338331541218279556) (lf 9371909862027747311674) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131956697792680) (lf 1022420481854636088) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10805715085) (lf 3285391) (lf 792718202986954778) (lf 10805715085)) (node (lf 12550840499) (lf 1135007169977434158) (lf 12550840499) (lf 12550840499)) (node (lf 1062962225558880396) (lf 981902372551442510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194321) (lf 6493947545257412608012) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393365) (lf 98965106835508) (lf 792723700545093668) (lf 12416393365)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 6936669404126758780942) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 1135026961925505114) (lf 999900278654992440) (lf 2617548835)) (node (lf 4228309039) (lf 9298077847537477845046) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1022421578950361108) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7969669061156398088212) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 6789194534027151147028) (lf 1138821)) (node (lf 125906229502117) (lf 1144046255808168048) (lf 891817185998585918) (lf 125906229502117)) (node (lf 17047216310) (lf 8855419040162426601526) (lf 17047216310) (lf 17047216310)) (node (lf 14899937488) (lf 1022420479841370138) (lf 14899937488) (lf 14899937488))) (node (node (lf 13624254603) (lf 3260753) (lf 7674674279463350894614) (lf 13624254603)) (node (lf 130304007577765) (lf 954857687056285740) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 1144016568390189114) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3473789) (lf 972862188082102298) (lf 12013756563)) (node (lf 99517816152213) (lf 8053702702) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579089) (lf 1135039055815114830) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056437) (lf 7231952416195958210572) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 100064618807350) (lf 7305766428382346068006) (lf 10805797005)) (node (lf 34638576115755) (lf 7896161325630509187124) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976533143) (lf 1144040757646000230) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389369917) (lf 8191093037137563779086) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 172037) (lf 3440943) (lf 7305766418486741418004) (lf 172037)) (node (lf 127005875298467) (lf 1026915279751725100) (lf 127005875298467) (lf 127005875298467)) (node (lf 466993) (lf 7822338323837052616762) (lf 466993) (lf 466993)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11611021453) (lf 3391835) (lf 7305793441184017317910) (lf 11611021453)) (node (lf 34637770711055) (lf 1026915281094344748) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 8412679180088710447180) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1022439174492110918) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838675991) (lf 94567060324396) (lf 7674638256163890004000) (lf 5838675991)) (node (lf 34638441930775) (lf 1080989262411497518) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 9371972926716181774420) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 8191291194421656813580) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813711) (lf 1135019264605519879) (lf 8191201142220318539824) (lf 2214813711)) (node (lf 9224227823600260169882) (lf 9298140896832749518900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 1022431474018287628) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148555359906676926) (lf 828740402936217614) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 204805) (lf 3440955) (lf 693636812161368086) (lf 204805)) (node (lf 1384615) (lf 819749698234925100) (lf 1384615) (lf 1384615)) (node (lf 55531042086981) (lf 8043735281518988918842) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1022431475763118118) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3539301) (lf 7231844337501482516506) (lf 3288473615)) (node (lf 131953275011240) (lf 954862082686615598) (lf 131953275011240) (lf 131953275011240)) (node (lf 59929625468941) (lf 9298194953222417596492) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927759) (lf 7674512144379207122956) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 9060335662) (lf 855771896305139744) (lf 5972893719)) (node (lf 105015642841239) (lf 7822239241346715402292) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 9371972927815693402198) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 6789077437138304417806) (lf 2023543) (lf 2023543))) (node (node (lf 6375530511) (lf 1144030862645379156) (lf 8191210153817619808312) (lf 6375530511)) (node (lf 139100906021037) (lf 837769591484006454) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967331868826) (lf 1022425976594284558) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3482023) (lf 891790797719519246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 3260743) (lf 8191093041535610290198) (lf 1253521)) (node (lf 837764100167843978) (lf 8043699245025388494892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172896167501956) (lf 981886981401952314) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 892971) (lf 1022424879901212728) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3391859) (lf 828747000005984282) (lf 14027071633)) (node (lf 12282388643) (lf 963872580610506798) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784527) (lf 117655797940302) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177905) (lf 693631314603229196) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 7674692301558441803812) (lf 14564139161)) (node (lf 8120639543) (lf 837768494790950964) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 9372026973210245202010) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 7674539167076483022862) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013854883) (lf 1135032459483644004) (lf 8191210156016643063868) (lf 12013854883)) (node (lf 1040447) (lf 1026920777310126134) (lf 1040447) (lf 1040447)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 6493947549655459119124) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 7010591491709087449108) (lf 1138823)) (node (lf 8412526040113556504708) (lf 138547525812344) (lf 7969930296323065118788) (lf 8412526040113556504708)) (node (lf 4228325409) (lf 1026920778652483638) (lf 4228325409) (lf 4228325409)) (node (lf 14497218720) (lf 1022435873004388378) (lf 14497218720) (lf 14497218720))) (node (node (lf 11476885643) (lf 3359063) (lf 7010609507207108591638) (lf 11476885643)) (node (lf 130304812884133) (lf 8412679162496524402732) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286981) (lf 1080976068271784012) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1022439173821022268) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 6789140497428692369440) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 1135023662652096558) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8191183108030599725068) (lf 2023651) (lf 2023651))) (node (node (lf 12684845197) (lf 102263507845178) (lf 6936804530807277813808) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 8855392017465150701620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 9372081028500401651824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105000128700) (lf 8191102044336818536462) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1220741) (lf 3375413) (lf 7674728321559367811092) (lf 1220741)) (node (lf 1035927981128999046) (lf 1144008871808188460) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1597507) (lf 918836586618650682) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 846766896543399972) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3539291) (lf 8191237156723686408214) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1035922480349102124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980291) (lf 9298122895628379537484) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 124809066020952) (lf 16980484325) (lf 16980484325))) (node (node (lf 118207768879251) (lf 981879285827190828) (lf 7010591498306157215776) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 1080990361923141678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076883) (lf 9372026969911710318676) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566549) (lf 5903624714399380570126) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228128791) (lf 117656804573262) (lf 7674728336952530599984) (lf 4228128791)) (node (lf 8389107771) (lf 9298185932829023305780) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 675618016075104270) (lf 14564368537) (lf 14564368537)) (node (lf 1040509) (lf 7674692289463813898254) (lf 1040509) (lf 1040509)))) (node (node (node (lf 335897) (lf 3350935) (lf 6789122477532624715798) (lf 335897)) (node (lf 12416589993) (lf 7822257251347178405932) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115943860034904068) (lf 9298113878533520130106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175128745) (lf 1022420481317765168) (lf 16175128745) (lf 16175128745))) (node (node (lf 5435957261) (lf 3506535) (lf 720660608948895770) (lf 5435957261)) (node (lf 1080961228892078224) (lf 1135006070465789998) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 112713566560397) (lf 1135019264605880396) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 6789077436038792790028) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 126452897726510) (lf 882793494069411872) (lf 3825475609)) (node (lf 135802505322647) (lf 8855256909476329340980) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771093) (lf 9298239994716249522262) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 7305586271203111387150) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613844508686) (lf 1135024762163740677) (lf 7674737348549831868472) (lf 10551960982613844508686)) (node (lf 16980091061) (lf 8855274924974350483510) (lf 16980091061) (lf 16980091061)) (node (lf 51133398294605) (lf 1022399588717477908) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 8191327224318187470862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646745) (lf 3440973) (lf 7674593214670058078230) (lf 1646745)) (node (lf 33538393350157) (lf 9298077842039919706156) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834057990211) (lf 8855464078357723643962) (lf 47834057990211) (lf 47834057990211)) (node (lf 811051) (lf 124806918537272) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 3252619) (lf 7674692296060883664922) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1080966172666970158) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 1035947767908483150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958563) (lf 7231844329804901122060) (lf 958563) (lf 958563))) (node (node (lf 3959644171) (lf 1135006071070359604) (lf 882795693092667428) (lf 3959644171)) (node (lf 8120639529) (lf 7822338320538517733428) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038389123694614) (lf 8855473108646722584676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 6493974567954688507918) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 1135033558861054054) (lf 8191237177614407335996) (lf 55528894341157)) (node (lf 4228341807) (lf 8412670160794827784246) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 1022405086409916438) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 6051252713483388846100) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 7231844334202947633172) (lf 155659)) (node (lf 99517145063587) (lf 131950321795184) (lf 8191291220809935880252) (lf 99517145063587)) (node (lf 8523341879) (lf 8412679167994082541622) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 855766399216762902) (lf 17114587351) (lf 17114587351))) (node (node (lf 1812045835) (lf 3440975) (lf 7231916392896497319958) (lf 1812045835)) (node (lf 103915728511147) (lf 94566053691436) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821735768159698950) (lf 1035930176930496570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056429) (lf 882808887701962812) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 3473785) (lf 855768597770256410) (lf 10134659219)) (node (lf 33538661720085) (lf 963882476215304238) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396576851988690042896) (lf 125352379449422) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 7674584201973245181964) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 1144013270459334708) (lf 6936804525309719674918) (lf 12550627467)) (node (lf 101717040857240) (lf 9371864822732938641460) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610110881943) (lf 9372026978707803340900) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 7305631307199385174030) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3375405) (lf 7010609506107596963860) (lf 1335435)) (node (lf 56628540203047) (lf 1144052852877934716) (lf 999907975236386886) (lf 56628540203047)) (node (lf 4094107697) (lf 1080963974181027894) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 1022418281220735008) (lf 1876195) (lf 1876195))) (node (node (lf 9887797105876965343236) (lf 3539287) (lf 8191201127926667378710) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 8412697176895033917484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646791) (lf 8412670172889455689804) (lf 1646791) (lf 1646791)) (node (lf 7584194605) (lf 936856481277018180) (lf 7584194605) (lf 7584194605))) (node (node (lf 12147925139) (lf 3539327) (lf 6789149504627947126816) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 117655797940270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 8855419056655101018196) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8191201122429109239820) (lf 2056371) (lf 2056371))) (node (node (lf 846764701211852940) (lf 963882476215304197) (lf 8191183127821809025072) (lf 846764701211852940)) (node (lf 103916399583387) (lf 8855401024664405458996) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882133) (lf 1022405085738827788) (lf 66526426882133) (lf 66526426882133)) (node (lf 115457101795695841518534718) (lf 7674638246268285353998) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3408183) (lf 6493947550754970746902) (lf 319495)) (node (lf 3825541159) (lf 8043591158634331406380) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 981886979388588090) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 124805576359972) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79174434898054) (lf 3318163) (lf 972859989058846742) (lf 79174434898054)) (node (lf 3288719401) (lf 9372026947921477763116) (lf 3288719401) (lf 3288719401)) (node (lf 981896882577490058) (lf 9298140910026889052236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 6493893502061884063756) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 1135001673023848492) (lf 7010609512704666730528) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 1144046255204073518) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076821) (lf 8855419057754612645974) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 7969660050658608447502) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127759) (lf 138547391594574) (lf 7674692312553558081592) (lf 1812127759)) (node (lf 8389107765) (lf 9371981916323250487348) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 1022408384407977998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024121) (lf 7674701296663068655630) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1253511) (lf 3227973) (lf 7674566193072293806102) (lf 1253511)) (node (lf 3959791659) (lf 8855274919476792344620) (lf 3959791659) (lf 3959791659)) (node (lf 117111747322053) (lf 8855401027962940342330) (lf 117111747322053) (lf 117111747322053)) (node (lf 1080990369708572840) (lf 999895880944042032) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10805715087) (lf 3457387) (lf 7231916395095520575514) (lf 10805715087)) (node (lf 3691405347) (lf 981884780365135918) (lf 3691405347) (lf 3691405347)) (node (lf 936861435992506508) (lf 116556286296142) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194641) (lf 7674521151578461880332) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416393367) (lf 139647037456430) (lf 6936768495413189017636) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 837768491972378676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1026940569861783642) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 5903651735997144842254) (lf 7986798647) (lf 7986798647))) (node (node (lf 270353) (lf 119855828107354) (lf 8191291218610912624696) (lf 270353)) (node (lf 4228341807) (lf 7896125297933001785398) (lf 4228341807) (lf 4228341807)) (node (lf 1567320846287716436) (lf 846758100450377748) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326217) (lf 6936651393026784149524) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 8191075026037589147668) (lf 548883)) (node (lf 125906229436579) (lf 1135039056419192944) (lf 7305793463174249873470) (lf 125906229436579)) (node (lf 139650796044470) (lf 9371909859828724056118) (lf 139650796044470) (lf 139650796044470)) (node (lf 14967054497) (lf 1022405086678351898) (lf 14967054497) (lf 14967054497))) (node (node (lf 9597722763) (lf 3178833) (lf 6936804516513626652694) (lf 9597722763)) (node (lf 103915460059277) (lf 8043735273822407524396) (lf 103915460059277) (lf 103915460059277)) (node (lf 1035945575462789254) (lf 9298239979323086733370) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 936852083230507068) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3391869) (lf 882790195534528538) (lf 10403111059)) (node (lf 101716973740197) (lf 117653516173358) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 126451891093582) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 7674638245168773726220) (lf 679987) (lf 679987))) (node (node (lf 120409073868939) (lf 1026920779524898870) (lf 8191183122324250886182) (lf 120409073868939)) (node (lf 1531963) (lf 98964100202548) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 1080990362460094566) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566557) (lf 8191075022739054264334) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597603) (lf 3522861) (lf 846758099980615700) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 954857684640055340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 499761) (lf 1144014369366933558) (lf 499761) (lf 499761)) (node (lf 1876069) (lf 1022424878290599968) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3293529) (lf 7969849206241004863510) (lf 9731940491)) (node (lf 34637904994343) (lf 9371927868729675431980) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564335817) (lf 9298113888429124780108) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 1022439174357893188) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295670933) (lf 810742499986800684) (lf 6936768493214165762080) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 1080983764853276718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 8855464092651374805076) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 7969876222341210996748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364428988556) (lf 112159246712908) (lf 7674692308155511570480) (lf 103364428988556)) (node (lf 9224227824150620029082) (lf 8412697181293080428596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601495359512) (lf 882782499422896140) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1148555360443678942) (lf 7305739393590442262542) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3522871) (lf 7231817313704694988822) (lf 1368199)) (node (lf 11342766245) (lf 9297969755648862617644) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 102262635085882) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 846767996055027750) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3424613) (lf 6789122479731647971354) (lf 1187857)) (node (lf 132503030833321) (lf 819754091852234798) (lf 132503030833321) (lf 132503030833321)) (node (lf 59929625501773) (lf 9298185946023162839116) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 639588119074684940) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 98964972404782) (lf 7305766425083811184672) (lf 1677910037)) (node (lf 135802102669479) (lf 6863008549512073887796) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 8855464093750886432854) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 5903633721598635327502) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375563279) (lf 116557293224020) (lf 7305766438277950718008) (lf 6375563279)) (node (lf 12685107381) (lf 1135006070466347060) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 855762001170251790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7969876223440722624526) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253509) (lf 3162439) (lf 6789140491931134230550) (lf 1253509)) (node (lf 11611234443) (lf 918828887218683948) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 8412697184591615311930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 846777893270290488) (lf 893027) (lf 893027))) (node (node (lf 11879456909) (lf 3375473) (lf 6936804518712649908250) (lf 11879456909)) (node (lf 12148170915) (lf 1144014369366392878) (lf 12148170915) (lf 12148170915)) (node (lf 1062963875027648652) (lf 1026938369496236110) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194289) (lf 6789095450437302304780) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877013) (lf 954862085975212084) (lf 6936804524210208047140) (lf 14563877013)) (node (lf 3825655861) (lf 8412553066105004310580) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 9298194960918998990938) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783927) (lf 7010456380421731205134) (lf 17114783927) (lf 17114783927))) (node (node (lf 11208532131) (lf 1080989263820882020) (lf 7231979464182001549372) (lf 11208532131)) (node (lf 516151) (lf 9371864823832450269238) (lf 516151) (lf 516151)) (node (lf 52232909938767) (lf 1022424877485293588) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 675621314140225556) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 6936768486617095995412) (lf 1204357)) (node (lf 6641602578041397330052) (lf 138546787581957) (lf 936853182272372798) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 981884782378696758) (lf 139650796044470) (lf 139650796044470)) (node (lf 122060287901856) (lf 1022424877887946778) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 10403045515) (lf 3342673) (lf 7969822184643240591382) (lf 10403045515)) (node (lf 103915728511117) (lf 9298113870836938735660) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 9372080998813587701818) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 103360737542204) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 3506557) (lf 8191327230915257237530) (lf 14161240211)) (node (lf 103916265447589) (lf 138546787237934) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 138546787582030) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 7674674273965792755724) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 1135007170581987382) (lf 7674701309857208188966) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 8043735278220454035508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571270) (lf 9372081023002843512934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852565098911132447113276) (lf 6789149494732342476814) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 303109) (lf 3457327) (lf 7674701299961603538964) (lf 303109)) (node (lf 819747502366670982) (lf 1080958476085477420) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 466977) (lf 7896125300132025040954) (lf 466977) (lf 466977)) (node (lf 15906676933) (lf 124805307924512) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758505101) (lf 3440987) (lf 7674728322658879438870) (lf 13758505101)) (node (lf 91276186993368266130636814) (lf 9298185928430976794668) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 8486466156383682871372) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 1022435876628267088) (lf 16980517101) (lf 16980517101))) (node (node (lf 5838921751) (lf 954857687928700972) (lf 7969786161343779700768) (lf 5838921751)) (node (lf 31339772698647) (lf 125352379449390) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 9298194957620464107604) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 999876089399181324) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128795) (lf 1135019265344110668) (lf 7674701315354766327856) (lf 4228128795)) (node (lf 1548349) (lf 9371927873127721943092) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 124803965747212) (lf 14564384969) (lf 14564384969)) (node (lf 9408965512754617893054) (lf 8191183109130111352846) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204817) (lf 3473723) (lf 8191048005539336503318) (lf 204817)) (node (lf 11879653541) (lf 9297978762848117375020) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 8412670162993851039802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175128805) (lf 1022439172344627238) (lf 16175128805) (lf 16175128805))) (node (node (lf 5435957263) (lf 3408231) (lf 7305631313796454940698) (lf 5435957263)) (node (lf 1080961228892078224) (lf 981883680853491758) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100344827939109294114947140) (lf 1080976068808933452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 666609716838957068) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 117656804573230) (lf 8191210140623480274976) (lf 2214797333)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1035945570093285462) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 6936651389728249266190) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858199) (lf 1035945571099918422) (lf 7674728341350577111096) (lf 6375858199)) (node (lf 16980091067) (lf 7896044233139708969014) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331803290) (lf 1022431474152505358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 8191246159524894654478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 3293511) (lf 6789149499130388987926) (lf 1384593)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9298140900131284402234) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 882806690289319992) (lf 909387) (lf 909387))) (node (node (lf 14027202705) (lf 3424627) (lf 8191183115727181119514) (lf 14027202705)) (node (lf 12282388627) (lf 981886979388424238) (lf 12282388627) (lf 12282388627)) (node (lf 52232104501263) (lf 1135024762163740750) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057660081) (lf 6493974566855176880140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 1080962875541815348) (lf 855774095328395300) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 9297996781644673400884) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 1135026961187274842) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131065) (lf 7969687072256372719630) (lf 8121131065) (lf 8121131065))) (node (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 7674728343549600366652) (lf 8338730055520019054755)) (node (lf 34638576148527) (lf 1080963973643878454) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087631) (lf 124804502618132) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 7231817312605183361044) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 7231952420594004721684) (lf 1204359)) (node (lf 8412526040113757855876) (lf 139646903238776) (lf 8191291225207982391364) (lf 8412526040113757855876)) (node (lf 516153) (lf 9298185933928534933558) (lf 516153) (lf 516153)) (node (lf 827491) (lf 124804905271322) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3408215) (lf 7305757412386998288406) (lf 13624369291)) (node (lf 130303739076749) (lf 8855401020266358947884) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973352521) (lf 112158239735884) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1022424880303865918) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 6936714450018637217824) (lf 10182981044251920580612)) (node (lf 134702591025301) (lf 1144030862041055278) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 8855401042256591503444) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7231970430594467725324) (lf 2023635) (lf 2023635))) (node (node (lf 10805747853) (lf 1135009369605242938) (lf 7010591507102250238000) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 954862085102796852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061472918) (lf 1144052852273938552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105000063164) (lf 6789194530728616263694) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1351813) (lf 3391797) (lf 882786896999645204) (lf 1351813)) (node (lf 1035927981061849222) (lf 6862999537914772619308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4765294659) (lf 9298077849736501100602) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 1022420480512458788) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 3195229) (lf 891795195766030358) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 9298194935630231552044) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698520779) (lf 9371909871923351961676) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 122052435230812) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 1026915281966759980) (lf 7231952427191074488352) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 126451891093550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995625029) (lf 1135023662652391508) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 6789068429939049660430) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375612439) (lf 119855827861582) (lf 882802290162434096) (lf 6375612439)) (node (lf 33539064504365) (lf 9371972909123995729972) (lf 33539064504365) (lf 33539064504365)) (node (lf 977398781112287384) (lf 1022399588314824718) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8523817073) (lf 846754801445732366) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 598041) (lf 3473729) (lf 6936696430122569564182) (lf 598041)) (node (lf 1450153) (lf 7896044227642150830124) (lf 1450153) (lf 1450153)) (node (lf 125907571876035) (lf 9371900854828492554298) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175112393) (lf 1130506872374657072) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288604689) (lf 3539303) (lf 8191075029336124031002) (lf 3288604689)) (node (lf 1466419) (lf 1144013269854748718) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1144026463994839116) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 6936651388628737638412) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 8926461998) (lf 936836689597956128) (lf 5972959257)) (node (lf 135801968320663) (lf 819754096281436212) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 1135024762164019286) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 7674521152677973508110) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613844475918) (lf 1135024762768031830) (lf 7969885253729721565240) (lf 10551960982613844475918)) (node (lf 16980091053) (lf 837769594302578742) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605909) (lf 1022401787740766228) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 999877188910809102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646761) (lf 3457357) (lf 747680007689912342) (lf 1646761)) (node (lf 33538124849165) (lf 9371864818334892130348) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687948871) (lf 1026922977675739194) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 999900278990553144) (lf 614443) (lf 614443))) (node (node (lf 1812111379) (lf 3375481) (lf 846761398515499034) (lf 1812111379)) (node (lf 1482805) (lf 102262634922030) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 1080983764853276750) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 6107127819) (lf 1135006071204577332) (lf 936838888621211684) (lf 6107127819)) (node (lf 101717107974313) (lf 7896125296833490157620) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110882003) (lf 1035953266674679908) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 6789122473134578204686) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 1135033558995271782) (lf 7969885255928744820796) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 8855392018564662329398) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 1022407285433204758) (lf 8523604055) (lf 8523604055)) (node (lf 3293461) (lf 6493974571253223391252) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286731) (lf 3326231) (lf 7674566191972782178324) (lf 286731)) (node (lf 125905424130211) (lf 131949449314311) (lf 972880879779774524) (lf 125905424130211)) (node (lf 8523341871) (lf 8855401025763917086774) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 1022424877619511318) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2885787659) (lf 3457359) (lf 7674638250666331865110) (lf 2885787659)) (node (lf 97318390292621) (lf 1135001672419491884) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 9298194943326812946490) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 1022424880169648188) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 3187075) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1080976068271767598) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901283135817486237712) (lf 1135032458745249870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 738667310877016076) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 918834388602028086) (lf 7010591501604692099110) (lf 14698111115)) (node (lf 833265998702641304) (lf 954862082686828596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415303) (lf 1135032458745413732) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 7674566188674247294990) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3391789) (lf 7231970434992514236436) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 810742494416715820) (lf 999913472794525776) (lf 88858040197222780681601030)) (node (lf 4094107681) (lf 9298239977124063477814) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 846764697520144416) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 7231979443291280621590) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 8855419034664868462636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 8486457149184428113996) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1022431477776384068) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295408787) (lf 94566925844524) (lf 7010510433512864399392) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 1135024762163740718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 981901275053113428) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 855760901188861964) (lf 1859795) (lf 1859795))) (node (node (lf 87971266199692) (lf 981896878013235276) (lf 7010609521500759752752) (lf 87971266199692)) (node (lf 105015911276699) (lf 963869284357554228) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 1022413881831981068) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310388927) (lf 792711605917188110) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 581639) (lf 3424567) (lf 6789095455934860443670) (lf 581639)) (node (lf 3288670245) (lf 8412526040109193527340) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 1026922976333381690) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1022439172210409508) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 79174434898054) (lf 3514795) (lf 8191327228716233981974) (lf 79174434898054)) (node (lf 7583703087) (lf 1135001672419835948) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6789041407241773760524) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198214) (lf 1135001673158066220) (lf 846764697050382368) (lf 963870386017198214)) (node (lf 105015777091735) (lf 138546787581998) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 981902374564741206) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549845) (lf 666610816350584846) (lf 16980549845) (lf 16980549845))) (node (node (lf 4228079639) (lf 138547525812302) (lf 846777891189915704) (lf 4228079639)) (node (lf 8389107757) (lf 1080962874669400116) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 1022418280012775438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024113) (lf 7969849201842958352398) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1384583) (lf 3260741) (lf 7969714098252183502870) (lf 1384583)) (node (lf 3959808043) (lf 837764096744439852) (lf 3959808043) (lf 3959808043)) (node (lf 125908377215173) (lf 963872582892437562) (lf 125908377215173) (lf 125908377215173)) (node (lf 126459139653800) (lf 1022439173015715888) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 11879456911) (lf 3506539) (lf 7674638252865355120666) (lf 11879456911)) (node (lf 3959840803) (lf 1035927976698888238) (lf 3959840803) (lf 3959840803)) (node (lf 8707800064226900869260) (lf 1135023662652096590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 675616916093714444) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877015) (lf 819754097153851444) (lf 7010555471708161441828) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 7822257255745224917044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 9298185953719744233562) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 6493947546356924235790) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319065) (lf 1135026961791287386) (lf 972878680756518968) (lf 1319065)) (node (lf 516155) (lf 8855355989767643299894) (lf 516155) (lf 516155)) (node (lf 1567320846287716428) (lf 1022420479438716948) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3178765) (lf 7010438369321756573716) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3522847) (lf 6493992585651732906004) (lf 548899)) (node (lf 99517413531813) (lf 1135039055815114759) (lf 7969876249829001691198) (lf 99517413531813)) (node (lf 139650796044470) (lf 8412697182392592056374) (lf 139650796044470) (lf 139650796044470)) (node (lf 14966988961) (lf 1022407285701640218) (lf 14966988961) (lf 14966988961))) (node (node (lf 10403029131) (lf 3211601) (lf 7010591492808599076886) (lf 10403029131)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 9372026955618059157562) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 1022431477239513148) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3416479) (lf 8191237158922709663770) (lf 12013723795)) (node (lf 101716973740181) (lf 119852807864366) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 1135033558256894030) (lf 16174948557) (lf 16174948557)) (node (lf 111830139851395718072385586) (lf 792710506405560332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983751221386) (lf 1035927978913873974) (lf 7010609516003201613862) (lf 981886983751221386)) (node (lf 33539064487963) (lf 1135006070466002996) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566525) (lf 6789140487533087719438) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 8191201126827155750932) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 963864884029014060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 499745) (lf 9372080996614564446262) (lf 499745) (lf 499745)) (node (lf 13134604257418382426180) (lf 1022425977802244128) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11610988683) (lf 3342681) (lf 855766398747000854) (lf 11610988683)) (node (lf 26941189316623) (lf 8486529189186280128556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712329) (lf 9371900864724097204300) (lf 1712329) (lf 1712329)) (node (lf 8389500973) (lf 1022431477910601798) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230218758660702340) (lf 918828890909671468) (lf 7010555469509138186272) (lf 7822230218758660702340)) (node (lf 1499191) (lf 119854821228590) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1026937271326900308) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 8191237151226128269324) (lf 2007157) (lf 2007157))) (node (node (lf 103364831641740) (lf 1135019264605519877) (lf 7969840213335401267248) (lf 103364831641740)) (node (lf 9224227824150619963546) (lf 8855419039062914973748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601361141784) (lf 1022424876948422668) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1148555360443678910) (lf 7674674275065304383502) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1630343) (lf 3359035) (lf 7305604289999667413014) (lf 1630343)) (node (lf 11879653543) (lf 9371756731943835041836) (lf 11879653543) (lf 11879653543)) (node (lf 55531042021443) (lf 1135009369000886330) (lf 55531042021443) (lf 55531042021443)) (node (lf 15503777959) (lf 1022421580158320678) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973581) (lf 3457381) (lf 6936696432321592819738) (lf 1140973581)) (node (lf 132503030833297) (lf 837768490630152238) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132727140365) (lf 9371972922318135263308) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 6789068428839538032652) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 102263507337262) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 135802102669463) (lf 7527091336166825705524) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 1026938370838528086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 6051207674188580175886) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375858203) (lf 1135023663256404052) (lf 7674701319752812838968) (lf 6375858203)) (node (lf 139100906021045) (lf 1144013269855305780) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245001371) (lf 1022421578547707918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 882783598464761870) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384581) (lf 3211591) (lf 6936714444521079078934) (lf 1384581)) (node (lf 12550758563) (lf 7822338316140471222316) (lf 12550758563) (lf 12550758563)) (node (lf 8412670170696942895236) (lf 8486484160886587736122) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007725) (lf 855785090914435128) (lf 1007725) (lf 1007725))) (node (node (lf 14026940557) (lf 3482023) (lf 7674674281662374150170) (lf 14026940557)) (node (lf 12148170899) (lf 102259816349742) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784583) (lf 1035945568885194830) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 7231817308207136849932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 954862086109429812) (lf 7231952429390097743908) (lf 12416458905)) (node (lf 31339772813353) (lf 8486340042399976734772) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 1080983765390327898) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 7231817309306648477710) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 125353252028516) (lf 7969849227131725791292) (lf 11476967587)) (node (lf 516143) (lf 963870381587415094) (lf 516143) (lf 516143)) (node (lf 69825364451415) (lf 1022425976996937748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 8191029990041315360788) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7010555462912068419604) (lf 1335429)) (node (lf 8412490009117514285188) (lf 138547391594616) (lf 972881979291402302) (lf 8412490009117514285188)) (node (lf 516157) (lf 9298140897932261146678) (lf 516157) (lf 516157)) (node (lf 14899937440) (lf 1022425977399590938) (lf 14899937440) (lf 14899937440))) (node (node (lf 11476787339) (lf 3424597) (lf 828744800982728726) (lf 11476787339)) (node (lf 130304812916909) (lf 9371900847131911159852) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286983) (lf 954875276826361932) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 124807186972732) (lf 2056363) (lf 2056363))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 999883785980575770) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1080980466318344238) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948497) (lf 139646433427534) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 7969822179145682452492) (lf 2007251) (lf 2007251))) (node (node (lf 10403094669) (lf 1135007170716205110) (lf 7969849215037097885734) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 8412670159695316156468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 1135039055815180400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105000128748) (lf 7010510423617259749390) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 565253) (lf 3506479) (lf 7969849205141493235732) (lf 565253)) (node (lf 1035920284480454790) (lf 94566053429292) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 401441) (lf 8043699252721969889338) (lf 401441) (lf 401441)) (node (lf 15906676901) (lf 1022439171941974048) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758734477) (lf 3473755) (lf 7969876227838769135638) (lf 13758734477)) (node (lf 91277957943850287122169894) (lf 9371972904725949218860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107537483) (lf 8855401037858544992332) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 124808529150032) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 963864887317676076) (lf 792721501521838112) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1135032458745249838) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1080980466855444564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 5534689832924518449166) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612443) (lf 1144026464464650316) (lf 855780692398161968) (lf 6375612443)) (node (lf 4094124085) (lf 8855464075059188760628) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1022439170599796748) (lf 14564384921) (lf 14564384921)) (node (lf 8523849849) (lf 7010609502809062080526) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 335889) (lf 3506491) (lf 6125039690877872898070) (lf 335889)) (node (lf 12416524453) (lf 7527109346167288709164) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 8486457139288823463994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023721) (lf 1022418282294476848) (lf 15504023721) (lf 15504023721))) (node (node (lf 2214731789) (lf 3424615) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 131953275011216) (lf 1080962874132037678) (lf 131953275011216) (lf 131953275011216)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 6051207673089068548108) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 119855827861550) (lf 7674728328156437577760) (lf 3825410069)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 9298194958719975735382) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 7010438366023221690382) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858191) (lf 117655797940229) (lf 7969876246530466807864) (lf 6375858191)) (node (lf 12685058221) (lf 8043618185729653817398) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 124804099964942) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 936826793993306126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3342663) (lf 6936723451720333836310) (lf 1646737)) (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834058006599) (lf 9371927876426256826426) (lf 47834058006599) (lf 47834058006599)) (node (lf 909355) (lf 1022431476971077688) (lf 909355) (lf 909355))) (node (node (lf 7674638256168252850316) (lf 3473779) (lf 7010609509406131847194) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1026922976333217838) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465414) (lf 1144031961552699470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16174948529) (lf 6789122472035066576908) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 98964972961844) (lf 7674728330355460833316) (lf 1269787)) (node (lf 8120639541) (lf 9371783757939645825076) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 1144034160576233562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 693632414114856974) (lf 8120901689) (lf 8120901689))) (node (node (lf 1351717) (lf 126452763656294) (lf 7969876248729490063420) (lf 1351717)) (node (lf 4228341815) (lf 100063611830326) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 1022439171136667668) (lf 8523604059) (lf 8523604059)) (node (lf 3195157) (lf 7969687075554907602964) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 7674674278363839266836) (lf 1335431)) (node (lf 1368103) (lf 139647037456504) (lf 999906875724759108) (lf 1368103)) (node (lf 4228259873) (lf 9371972910223507357750) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 1022407286104293408) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7674692293861860409366) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 963864886311043116) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512069) (lf 1135019264605536332) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 1022435875420307518) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 7674584212968361459744) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 1026938369496236078) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 963886876543598676) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7674692288364302270476) (lf 2023603) (lf 2023603))) (node (node (lf 12684894357) (lf 1135009369739460666) (lf 7231952435987167510576) (lf 12684894357)) (node (lf 105016045559987) (lf 9298113875234985246772) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798001593970114710) (lf 138001326563388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 6936768483318561112078) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1613957) (lf 3424565) (lf 7969930269934786052116) (lf 1613957)) (node (lf 1384489) (lf 7527082324569524437036) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 9371864826031473524794) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5301739535) (lf 3244381) (lf 8191246163922941165590) (lf 5301739535)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 8486484170782192386124) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 124809468690524) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 1035922481355735084) (lf 7674674284960909033504) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 1135033558256893998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995624981) (lf 1144030862041350228) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852564565) (lf 6936642382528994508814) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228128783) (lf 126452897726542) (lf 936845485690978352) (lf 4228128783)) (node (lf 68723570860085) (lf 8855473082258443518004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 1022401787338113038) (lf 1794139) (lf 1794139)) (node (lf 1040505) (lf 8191201123528620867598) (lf 1040505) (lf 1040505)))) (node (node (node (lf 598057) (lf 3547567) (lf 7010483406417541988374) (lf 598057)) (node (lf 1515689) (lf 8043618180232095678508) (lf 1515689) (lf 1515689)) (node (lf 117111747289283) (lf 8043744288718243676218) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175112361) (lf 1022421580829409328) (lf 16175112361) (lf 16175112361))) (node (node (lf 5436088337) (lf 3359083) (lf 6789194537325686030362) (lf 5436088337)) (node (lf 3691421747) (lf 837769590141796398) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 7010438364923710062604) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 9060679726) (lf 972865486616985632) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 9297978767246163886132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 1144031961552978006) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800663) (lf 7969669057857863204878) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613441822734) (lf 1135024762902249558) (lf 891813887463702584) (lf 10551960982613441822734)) (node (lf 1135011022429913260) (lf 9297996782744185028662) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718605901) (lf 1022405086275698708) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379454317793767374980) (lf 3490125) (lf 8191102048734865047574) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 963864884029276204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 9298185936127558189114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 1022439173552586808) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3408249) (lf 8191201130125690634266) (lf 1812127763)) (node (lf 33538930286629) (lf 1135009369000722478) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 119854821228622) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 720652912367501324) (lf 958515) (lf 958515))) (node (node (lf 6107389979) (lf 1144013269854748677) (lf 6936768496512700645414) (lf 6107389979)) (node (lf 101717107974297) (lf 8043699249423435006004) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748119) (lf 9371981942711529554020) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 6936696425724523053070) (lf 1007707) (lf 1007707))) (node (node (lf 88255274378863047984037892) (lf 1144040758115811430) (lf 8191246184813662093372) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 954863184614424630) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 828744801452490774) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 6789122476433113088020) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p36884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e45e792b9258f1a7434386850d6e1acc5c08bb90e721e542f085df173a2ec429386030ba120e641c89191236242c13283c10f021a7434386850f722f1c35b86b317022ee430e87390f2a177c2f08bb1173a149c2eb8b8d02ee1b5c25a83990cfe4b1c42a491984ca0f043c0882f109e24649a38bcf07fe0e5438392bd0f4a1b5c5c6534784ca1a1434092c316ba1db43d783e115b22e3436d80c1268b0b0415c52e5a4ba242a961c78107c64b0a935c78107ce05fc96783970cfa49aa967c3e7247121f635d8bb90d86292c35a8bc70d822e045c684b90efe4c1c3c483d5262e4b945ce887d259e4b8a9a0d2e90d35220648d8880a5a3187c968533b81ce031a97cc6910e4e175a969c135067d238623e864288bf117c01747d387aa1e243ce459d8b3a2b623e8c25b0715167697c93410b3a4d040bb86d90efa4c1c3c492d30f762f343e987d1116623842e2933b246a147c5ce47d38f762f34969934102ee101c36c877d260e1e2448e87a50e0a171445b87d311ca4cec3ce52d3a68a4d1c5e685df17021adc9695347a68a1e243608b810bb64c5c5ce53458f121eec3ce8bcca6870bc420953418f121eec5e6879d0f361a2438c83b0a67f12e45c6533d895601fa99dc69d0d821b0c35d8b8114962ee425b82630c3a19fa99cc4bd0a4e175a979c789245e0ec491882f705f24bca997c7e100c148be3c4869904de09c4917532184b219a2962c5210af146362d89320a1174c1c3c49339258a2f3c98087ad174e2b644bc87690eda2f045ae8383026a0894845918d20fe10d40a381632251422e938823d00520524845843321314b1699792c4a6734cbc5e69339178e1b7c9945339a65e4aea99bc64f0ccd1f663ec8824a66b1c7c1d5532f87aa4cba999c8e50cfd4cc636f87aca65f1e243ce879b0d021ad43888bc70f5a1f045e7532d8f361c5c2e8532b88fa3f52994c7bb179d4bc63c4872b05ee0be497885d8a64b1e2499285d2a64f1e240c485d50ba61a64992c72b076524363e8890ca64711a42715303a606227a990c5250b314c7e38c872b0ac54c6e362931aa63b09ac1e8931b816e0a9a98cc91b11614c5e3a3879aa62b0f543c492528f3f1e243cf53138dbe1eca988c0c11fb94c3e0868148a61b1d1c2b1530b8a5214ac01742d784ba0b42169c2d700ea0b4a984c1350802089483c5307a60e2e9c2fd8b8ca60f17ac3c492cb176214b4983868d0ba14c1e95e8bcf0ed617ac3c487aca60b0f1c525459d83122ec22cbc59d0e3a165a981c903123d191e30f8646a6031dac3d652ff8c4e18ac11b48df8fb2237c33f52fd8cfe0adc470890f10614bee33f890b1236237a97cc7bb07aa2f3245cc24f05a11f563ea88b8a5ef02dc15452f5921e22ca979c4c325e3130401752ef897e12ec017525ba4b622ca976c09d0892045401752eba5b2247a974c6290c5600ba973c8ef10f94b963c49253170212d428086a50f361c643a383b1173a06242298bb10bb61352971c51f0bb6170a970c6250d7e49fa41cc3fd15b11f5e3eb8838a5bf109419c52dd8c8a4b6e41992d99206235a96bc267056d4b5613182c3056d4b4e3dc8bc6870b0e1433f52d188fa191a967c8ef116d4b3646c88ef11414b2e2fa8b8ca59319fc45b92c791de2392962c7bb17994b0e1718394a583099c171839ca57f059c0a052bd8bfe2e3295dc7c717994ae63e38bc6a56f1ee45e752b58e8e1e5a959c8b1123621e2958c0cb0192025407280e7225e420c0d890e2a55f1f045e352ad9162246c485483591de20d2955c77d04ce0ff415e87a5255320d44778920a54f032c064802300e6050a952c105025d08d602682348fc323ac3f052a3887e1222950c03f0126136c05c432d807a09340f6821886470c8c38c832ca53f01341278234a53b14b42e9410982160424396529b85d60eaa94cc1410ee6050a94bc4a10a314a5638f872b0b294a4e30786f88afb15f42c1872ca52300ec0b5807ea51f1d34193528d83da085a945c32706461d3412c8666a5130c9c3a7863908dd4a0e0279282a50f01341348236a50b1894314846ca50711142435281a456123424f84a109c549fe3c4826b0d35000600480010a8e115293ec04d04a201fa93dc4bd0d3516362c8858d0e5949e602784a500fd49de31387850ed21cb293ac191032a0caa939c19d03420caa409c909102549c6026824f047521b6483886ca4df143403f46ff8ef61bf42e3839711621bfc3ec890b0f291bf63bd884f10ae1f643ea890b117217142e386fd0ce21e52936c3fb0182076a935c70d0b9149a63c186bb0e8a1e62933c77d0ec210143d25265895e01fa931d2610f2a242c3ec884f11e20e5433d870ea4c319b4339870f072a497e47a890310a5497648d884ea4b71f4448e522da45a1762922c61d0e821aac922525985d60caa3cfc3ad075e1c64344879ea4af1dcc39652558f0e12f42eb52538d821e72928c17f0739493e09a81d8a49b1894234863ea4972474428c90f10a149261708394a48f1874922c1fb0c65490e2558668a48309ac1d7523f82fe099c2e2870d073948f633f891d070b243c4704383870a01e41c1523b8efe147c2ee85c2a4731dfc0bf8398a46f246c48c52358e8e1e7a919c7d5124548c62eb872b076148be2eb922d8a6614d4017522b888a123a331c76d0f691986330807d0cc5) (ReplayFast.packedGroup 6 0x1dfc2e545c38efe170a2e2c77f0b8917263bf85c88c63187431846338c3a18ca9d3c04f274d4e9602493a4a57f012c95f53758f0a4dd299dc04926754c76362931ca6f31adc9bc52418f124902989c78526254cc63c29330a6031e14980529980964a629e2c24d04694c5e3c19316a54b00ec95252a3809e4a8a987c04b261d494e3c19252a53b1e1c94e529b8f124a6a946c24d251908de02682368473013411c423d809a08f2245c04f0915123e027848e8913013c2444487809e121a246c04f091948ae027922a8f631e143d847af8f0a1eba3d9c7850f651eb63c287ac8f6b1e143da46638f0a198a11dc04d0475085e01e82168bab1e1c2ea45d38f0e174a1d9c789076517663c385d88ba31e1c2e845d78f0e175a365c7870d951e6e3c1879a83eb18ac0fa444b8c52112a065c0490195194e31386528287012c0a14145809605120a4c04b0291051e02581468193012406440c78092031a05cc039017104be01d812e8283012c0a04215807a085210ec03d0439086601e8218843700f410d446d807e11b2235c03f08d511c601f847088df00fc2374473807e11ca1d5c78907550eb63c483ac875f1e241d743b18f120ec231fc6250c7d1e763c1879c8f331e0c3cc47978f061e5a9d4c04927514e8e3bd93a2a73b1dec9ce53398f0e4ce200fc03d003d4be63c392f8a5ff013497f5285807e4a129e1c17f0dfa48e29e0c0750cd14efe3e28c248f971f2c00853bda6f60af2062c0c5012e026434d53bba7760b1c1658a38a7772d0c1608ac2a7732d1c1638d96a76f122c31484470e594ed6349827104de1cb49d9c52f0a6200ba04fc693013d4d8e0ac9362813f1a4404f92e8a76345fc8cd833521014ebe9d79139086644b29d7c435086e466a9d6c02b004613129d5c449098a008c29b5233835e06a404780b891131df436b84f90f4a48cc44453a981d24e929d3c44509114e9604c80c6a7471dfc3c08c74a74317fc2fe8cf4a73f1aac0fd827ea73b1dfc3be8d78a1a710d489b503584d60f440c982a6803f019c00f8218a0673d0481a84f120654186025804d06d13e0e7c19061038a434a9cdd0db20d207147c5484f8c3e1b543b282250c891f663ec884e908f04d4481884706752106420882b91de20aa9ccc4b9247549261339248a72f416c7be81c521990a16142869aa72b10249ba488791de221a9c0c1fb27014e4e1708306a7231e0413383f507294e3e1b69186a71b24649bf5377807200f49bb538b807600f49c4c2eb079a0caa9c3c307119f233c4778840a41b483c9068573214d4e1613283b925854e0e1eb82d0a7031d0430e86ab0582098c1e1863104fe20a6466890310514dce1609372a6ff0b7c1b68338a6fb1a3c37c537b906a21529bcc03f00724de292fd25f0e1d4b7636a8765044a4b7415d482f923620ba9b0d36100c14de628784eca6ef09ac1e882a8a6eb1b7c3d7537384c60ada46bc8d7120622129b8c8ef119d4dbe30486188fbf23ec3ef8060a68f14249a38060a69701849a581fca6db23344818910a6d7059403f4801920e20029b4c267259123ce48788f30e1d4d8e01b854726c604749b3c8a90fef24243fb5365949e0efc5355363893616ba9b0c7e90fb94d7e1f483e516954d7617082e316bd4d6e4818846a6b31d0447ac90311ea1c3a41ec90f10791fc648387f0a59b1d8c2bb92cd0c854d5e2ed8cdea6ab223c3f4c9090fd14d4e2088360a5a74d4c2f792d2a6a735242fc8d00a6a305c4078807ea69f03cc03f534d81660a9a9a5c8130fb91f8603087e111554d1e3ef88fb11214cd6167807ea60f145c03f530582e601fa969c5f319e94b1e13283c1073148d63c19234a56f0e6491e85ca8ad30da41b0810d02ca050a2b0c5610e2e15a295ac447087e157a920c3d124814abe17c82f725dd48f642c885f1175422e3c287690dc21eba43ec76725a520e63c392b48b3b1e0c95a433f8d120cfc5b988391762167443e8bcc8b3b1f1c5e386b9260a1672458d3350f5d227e481889e8b3b20e45d8833f16e616745e7908b0c0a2e9c2908b8d09721dfc98386b7258e2e044859347123622c42e14839867e2dcc2ce8bcf0c06422a365c5270ba11b264638888867f0cfc5e686c31496099435d8bb90c3a1b045c086b5178e1e0434e86850d021b2c41c8bcf0f5a1d4c3b4876d17822d74364923d176212dc33f88e31206235c322822515b148f641c8bcf0d0a1a0436587ad0e3a1a1c2e848e581ea01fa41cc33f179a1ad495746cb867e2f343618a4b04ca1aec5dc861d0d822e0435a8bc70f021a742f58839176223945e786cb0c022e9c5c683ff0ebe12d491e87a491cb4adc41cc33f179a1b0c52582650d762ee430e86c117021ad45e387810d3a1a1425b88e50bb62e7498b83b5107219fc47492cf2693217c42c48e5867e2f343608b81096e17ac3618a4b04ca1aec5dc861d0d6a2f1c3c0869d107219fc47288ef116e05fc2e348398d9a2e3219fc7811072292c35c86c5178e2e0419f85eb0f722f3c9a3860317622e340bf84b70d9a14042e388b711de221c27c80c115b14d1e2ef92b78c062ec219fc83914961ae45e392b71072292c35f8bb90c3a1ae45e386850d021ecc3d6930107c21d4c3b4876d174e2f045ae86c905c62b6409a8225067e191448cc84911b323bc46c48398f020f0448c891b1216)) (q (ReplayFast.packedGroup 6 0x522636b9266a90f1ab43ca5485826a520e2d28578a9031d9c3ad8d58a8ff1ab4956547d88fa15eaa3dc161028151e63578a76a8ef0894427891992320ce2a3ac3c90f2951ce30f876511e951c617583aca4c71b6c931546f897212dc64d546d81821b6c15c546b843e194a962c135258951a634c82a69a3b148428f8d1ca8cf04d43b392c4a8cb12e406086db09f1518e1718396a8c31bf41cb545f82ce051aa2ec40107ee2beaa2dc8430e1d4d06128823a831b1c4438c87af0d1e0eaa0c5c18d03160ea49a054598e9e04b42b154578ac61584a2ac74b08d9514e33e85caa8a316c4a27c5250ac551363a78326a89705bc1c454498ae64892a23c2eb064d504e1e8941285370a6c34d544582c60502a0cc51d2831510e10994418d7e18faa1fc26505c20e6aa1ec6c328770f743cc5439877209941cc543784d60eaaa1ac2eb0e591e7e1ea879ea867025c065543184d64a6aa17c26f285b09c4985533384120a8a955c4bd0ba12f6e9998bdb283a4aaaa15c6cb0d0e20e2a14c44308d550763b486e10f59505e36280b709d14fde3a188f4a6074c0c2bc53f188a61aa439f851d27c14fbe9b8862ea7bb06241d84c13897a1af423493f70c16138a603c5270abd2f6e5ed92aa97fb06249794bf583e208525edc60317b52f9e21f848688bf04b4176845f0acd2f6e5fa85eb182650746038be7184a4fbc61287590e5e14843bf87490e8e4f743a28b5b17fa22d460c85a5282e187447a82e117b52f9e6128be727df1f146134be7984a4ccca0e8609180e304c2f593f118324fbc25893d717ce509c5fe879b095e12ac30d819f0ac1509e39985210b4a4b8a9f7cc2518321ccc30e8c070eb214845fa877f0bd6509ca128487088e49dc16e88f5116a4fbc95a8bfca84f301c61287590bd616843cb86bb18321874399942508ea121c2bb8447113a49dc16e88f2a84b1b843b4865304a619aaa11c1e90c3550860bf8396a7bb4fbc9ee541f8a4a157aa0ec6052555506e1298234a81717d4a0554198b4a15daa0bd25324d22f9c60c92e388a64b8a7eac0c11fa9505608681650281199612f8664a82709ac1d8541184be19a2a07c3cd0761503612d8380a8171b4c30f876308fa2384a04c4b90a42235446d92f50d92228c2e584fd038a15eaa03c7110e3a158aa02c577113e22d2a01d2ad0b8d21661ff88592791500604a80caa5831aa496052e38bb64b8c46553ff923a4ff697a88caa7f71a342e852ada55a1e529fcc6af0f294fde29384690abd4fd609b88010f9d4fce23485250b621d2c2af53f18d761e5a991c6bd26454fbe25c851f1196172c5f3817f17b6494a9f6c09526754fae04a80c6a7d317449f3c6870f2d4f9630b80f30a312f6e1ea8bdaa7c70b841ce53e18c5e152c44c88d0a7bf1aec2ce53dd8e8e2ff29edc0e901914f4625c93d124754f6644388b6a7af1b043cb53d58a42177c25b85c2a7a71a343d653d1916e221c27c53bf84aa08729cac25d0cc94cce9df9251184d498635d9260a65b147c97bc4b90b854b8e2a5889711694b760158140a5ab04340a052cd8b2e16542988140a58f180429685d0a5574aac61452c188a618ba95bc6a70f294aae3df8c24a54f099c1ce528984ba19a2940c0e70191498e13188cca4c31d143cb5251a4a21aec33052518f2e1d1433048cb896e232a924c781256d48fe01f9288a4630fec91f522d8ef6498a062c0490189418630f92cc8ad341842b4491b8f0e48b2337c66f24c1243e30f92dc91c31d8c47049098f0e4cb2458c7851161241e36c92aa9207013c94049018f1248c247dc78124a123e63c2939491ef1e0492448f18f024b1a477c6cf25a923ae02592a691d31b1497b48e387ea4b02465c77f25c5000624d800087331e041cc462f8c3a18ba08dc0330235190e30f864283ff00d40ff4201806a08020fec03503f9115e01b845688ab00dc22a4459806e1162053c031014d02a601880a8814700c405140a580620292055c031015504de0218136823f00cc08f40c38082030a114c045045108ae022822a844f0114113422f808a08ba091c0330245116e01b845a845b011411641218066048208ec03302391206023848088ff011c23f4485808e1212241c0470905209e4878826918f243c465489b9236238a449c91b11350046475801090cf23ac433481591d620523f6c8eb0fd921ce475889290e323ac439486591f6219240fc8fb103d1fe647d87f890bf23ec438484d90be2132421c85f108520b642f882c901f217c40748a3918e228a44cc8c7113121fe463887e901b231c40648cd91de4cca462c903120120fe481883e912f240c44b48c39206233242dc85b118521ae42d886a915f216c457489590b6225243bc85b10ed20864628820902f231440b47cd92121f3245ec9091179218e48488628f97241c3e5481b920e206a387c8f90e1d239e47b870e91c723c4387467f91d219fa3f2c8e70cfd1f8e471867e80c31f9403047dd8fc601823edc7dd00c11f3e3ed806080231f3c00847cd8f9a00429e7c4530d521cfc26b80a105524f360fb863290b3216442f93cb924a1e92322c61f0c894f262fb83ff02fe0e5c386877d073219f438386770f4a4f1e48e88b3921e22cc2e543958f020e521cec78107390e5e3c0839687371e041cd47958ef61e523d2c77d0f49171e3bf85c68b97) (q (ReplayFast.packedGroup 6 0x1fdcaa456358fee048ab19c08d018d584e2519612ac631bdc332562f81fa4d8ab16c8cd10aa0e6ab15c07500e60e2ab14c07b00fa0e2a6f5cdeb0a8e3a72b13c4950fb55896312862704be199c03d838aac1f1894315960eac47497441d562190ce2012b0fc173071558762588666ac3719f42e455f38c4a18acaf9561984b20a929f0c6a908a64f82b0bc2cf0df14a16312862908de57d494256158c4a189c33293952c15584e31386290b02122a9c6c76507d6213c112938cac23129c236453d91ea14f4317560f84ae0862b06ce251c3e0c0c6ef560b9cae38942198e229caf10d421b8e56ac13093c11b560784be0e02b02c7150f2d580e45d9349072d58060c38183005d4cde25293368fc31f842d445ab892e10f42a384810b5621c445555ff82ce16240a255fd82ce162425185bca66f094c99b55fb887e11ba328c651047157e63fb811aa54b058495255f783da0852afac74727ad57ce12c8218abe30bdc13783aaabdf506c32955ed84b218faaf5c6bd08c218faaf4c6c50551579e07680f509cd1bd607293ea8ddf1bd4377869aabcb12f42ea45d98e56176248dc69904de09c448d55e38a42172a331c4090cc556ee22995baabc3095c10e55df8c4e1dbca5f55dd8d6a576e1e794b6a97f1494a5f547fa7aa177ca3f55d983f6516aa35d46b0679238630f88e0abaf058c0a155d58e56173491783b2aba71dac3d8514f805208d2899d133229e106489f52f182ca051a2ecc5d909864bc2ae8c52d0b294bce2e692f2ab9f1afc15354c18f125302a98c26904da54c2926c74b24995736300929cab43568431855cb84aa0b42ae4c6012555571e177810906555716165827ea7270ddc9c955c385e20eaaae0c6df260156fe46f8824aa3f2334473545baa3e0b7ca2d55bda6e222daaddc62f09aa21fe43f88d0ab73180c3d655b784b20872adac4ab08e5226e16f889aab6712ac23655b1910e13daad7c17f29b5418623e9060ab5b1e143b695ab85d21cb2ad4c2650729569e3b8872ca85b1cacac6942d0761569618f8560ab4718f42b255a1918e23faacfc2ef024a0c9aacec2ab054e0824136802eab37149ca2c5599825a15829e6c44d2799565e31484910c4a3acc23784931d5956561598226ab270444087872c90bf035405287eb10be13c423f559181ca031aac7c1670b12050a276c54701f6047a272c4ed0d0e1392ac6c2f704de0ec2ab4c493087a0474ab48454ab1700c406d87ce89bb18d426e846cab13192424455878c96161c245558581ae00c402180fb2a7f54fc3ed55838d121a64274558182de039499e400180020292375c6f10dd61a6aabfc319025d556625586b72ab155f63598666aaf71d3431f557990ee201aabbc547087a1152abac6e10f6920461f883e507d62f82114c2291021536603c94d8aae755a408e557184ba0b62ab7c4a5091955b625e86caaad71a0434684e8aad321ac3ff556780fa0b62ab2c76d0f61138636194b686cf1364270869a86bf0d9c38f835eaac7097ca5e556182b203ec2b98136aabf15442ab872caabb008403f555b91b2239aaacc63508d9555e17a82ef070d08a640d8228aa33038ca8c55558c7a11baaa9c1130e59554607480c6aa9f03ec08e41f183e20862190c25900520424190954d8c760862aa5c63d0cd5552608d800501451ff63fe81fcaa8f192c3335545869e0d0c3965543a9ba0472aa0c0fd0239164e2c98486aa7f1fdc08e553d8912195428c553b800a0292a9cc2012a6f08ac40d88108ffb205c3fe5535866a07ac1155533a9ba0292003c30302361fec3f68815014a001c100553185de00baa97c6390aae11baa96c08d01c6031aa95c7290e360d92a94c26b28260f4417582f7054e0aa4a93c255043154963a7812d2a470c9c195952184ae085aa8fc2df06da0c1a99ec03f267900369978061100a21dc09b800d08fd54765ba83b91499546e1e183b714d1546604680b8aa0f1cfc3a0873317395416a829506aa2f148428e8d28aa2b497c47b55138eb61d64605431782d60c5c1c55511848608b2a87c16b065554362a2811caa170d1c0a35509aa0a2b1ca83c3bb14cd54161e383b91921540e38f872b0b31540613382b8a9ff07ac0fe54fd8522085aa7dc0e705a153e61e383bb078a28f2a7bc78905e2495aa7ac26b075d53ce0b18146a9e3039406454ef880e53b636c87a4a9d707147c054e98d120ec2a73c80f1115535e1f694d6a90f1ceca4354e58a3a52129fcc73b27f1538e178840929865312a70c3ad075e1c7c34787aea9bf1aa4a5354dd8fda1feaa6dc2e1076e0e5aa6cc07305b1135e25b84d6a9af04d43b394cea9ab10aca3654d3a6aa029aa68c10d0285533e1b694cd85be0ceaa65c3ef04c651b2a64c26b07a20eaaa63c267259d53163b684090f5d530e34783b2a9830bc439654bf8e9e1cb2a5ec4b10cd552ee0fd87410c6152e638387a4a96f1d243cc54b58eae23d2a59c3fb04ce23eaa58c6730f2952be3a6872ca95b035c05554ab82fe0e6aa54c1fb060d51e63569478a94f114c31954a584260caaa51c413293d52861e6929aa93f0f34a38549d825a5132a4dc25505b1526625c86db09f9525e37086528e1f21343875495818212d415e94938fae19faa48d3b50761523e3b7872ca91b19e42e154758e7a1abca3a490f8182243aa45c4b91895) (ReplayFast.packedGroup 6 0x19461a6823f0052396c72e816b02120e1cb42865122fd5b1e2508486ad7f0d34283823f0e2e1c64b5f838700e605ac0b781172d8644b2b62d6ab1f3d5b0eb5596c1a7d63e7ab5fc7170e22396c72e967f0e9a4594120933722fd5af61a6823f229f05cc1c44871a25a06f48d9434d8056453c8b2824122fe0d343278807894a12221a6d1ab229e4594120917f069a0bd419785072102017c02d823f01f2008c00e8015005200ac72d8e5d100e12c4b5d856b276604dc39688052a5e21c4b5f4807a3560cbc283908100be016c07c91af0ae604dc40388af2d7a14e42d456bd81f2141c840832f00b615cc09b880510e2453c8b2824122fe0d148d3834d05ea017c11f80292d7a5afe8d4843d0902190411b56bd8a0e42040158e5b1cba12ac23786392d795ace255846ea29f0cbc283908100b603e4015914f0ee20d243b991a72d7646bc24791ab0ae604dc40187f710c65acc17e8319202a13b408f91a90a725552b59c5072102017c11f8029043218b431e91a9087a11642a396b320295aee21d96b8ad67041cb5d514fad66453ab5ec72d022a5aee0e390e0ad7305ccb5b56b39cb639741909015065e00ac17e967f06fe14c4295955523525acc8d796b7896216f2b59c5072102016c01584ed0fea2004ab091ab2d5f1294243514f9cb6397417a8507210208fc01482190c761cb408a90e1229e05bc0d8912ca29f08fc1c54507847e396c72e914f0a0e466c1a5834f2d65141e8a785071cb63974122824922fe45941ae96aea29f08fcb5b919b02ca453c1c056b7847e00a412296b5846a45fab57d65d2b2557e6afc886e8a0f08fc082914f064600a408783270e9a085c13a802b0e9e55548d4919b048a45fc80a810d21c204e41ab91a70a0e06d48964507848a45fc99b91ab047e03e428384b1235e0dec9b14507803a005403f866b29a6039407986e31e123e7c8d684f10a0d453eb57823f1cb639748a7834b0ee25ace8bf96ad048245928a7c1652d5e044472d8e5d229e45fc12096b322c9453e11f914ead6759fc3b78146ad5f0bf4082901500be016c11f80f91cb63974b5795930e9a199c25284af096212ac8d591ad235e46a42a3811f0ff6219cabb96b1899246c2b57c105021e08fc388832702ca0d3c1c456ad822200a4ac9967f2a995aae0dc81b32102043487054af85d252bab54c43f093e11aab53c0e51f3e06440e290e0ad4b036c26580a4ad47021405256a1892a11fab4fc25f00fd5a7629385d6ad37133c8d856918eda1ebab44c4c92ad15a1eac9814286b70d4c1ad872cac4f128c243443bad2246cc21d85b10b76589c840966f028604140d45627ad2246cc8d8860b235a589c8d48499006e10ec89680df2d1216e42dd8539008606e47cf80492a5a3c240d79687007604b43ed823f2d3601fab13c43b225a5a448d9860b235a037cb4485b90b6216ec29c803f0ab240540d781a9006659bc840804301f604740dc87f71f3e01240718be700fe46ac11f9626ad3758ac9d756918b6210ecb48912cad3315d423f5697820a050a1a0c34906821cb2b4ac25924f15a460db81bd2d215a1e3f488632d0d5a2621d912d0b6216ec72d8e5d02aa056c0a79015233642042a9855b020a5a22b48d0812cca43829d2c5270ba510ee308860d236646c498b85b90b6216ec29c81e908764e94b48825f23660e2cb4183890e9e0ba40a1832b210200f403f804903a63e7ab48d015235a466c0ab96912d025a0c0a1908101f604743fd87ed2d2a3c240c981c921c15a5626780db014a020cb49c0c71f3d5a468cd901502ae0964129916506460c0c09187f510025a442e090e12cca42049d880fb0be204da9d2c1e90c1a46cc2d885270ba2174c9d296651f3e074c8405691ad222eca21dc5b90b6214e40c8855921c210ec8d456918f8a2ec2b47c25f07155a2e3e28d6e887746c430891ad09321324b4588bf10ca115421d843d2d1b121c8d5568b8c1a178c2e091b2ad1355140a2568789a2115400480a4ad0b0914120919b06324592b41c015003a01fab40c013003601fab3fc31b061a1cb2b3ec49509de1412aa4c7e92a9159ee26880a4acf323cc46a8646acef12b4b3ac581090d59ce12f8666861f04bc187831d0e5959c60aa954081230244049869aacdf1614b32566d8c7a11b2aaac4ab2aa959ae3c985e8abef0934afb566980ea01f405c802708d554fe019953eaccf00cc0ac849d2a7d029e04184cb014d585e35c9616accb059ca6854d3807203ac03f450789320354265808329a6141ab31c86310dd13861db83e511ed0f661ec84e0acc3110c2385357a6ae35e226cc0ef09b2024c05c565f81fa0c0c08d554b8956552ab2ec63b0659596e0b38585028559660f580450fb61f74409882103fa0b041135657805a00a4237807b025d595607e81590a8a594e08e9367a6ce16a22c7c58f0222050ab28c10d257d593e12081eb0401593635b84eaac97025c0634be7893e2f9a932c0f524c9592601b849b265d50ee36187152875591e04a92e8ac831a4cb20564580960134a954de19bc238e473583051bc5590e0688dd4ac830aa471e82a6ac7f0c14a7f563d8ff60472b1dc03d00720aa2b1cc085014538f6312862b2a4d378671e8de705fe378271ec301060638f2a87c3832a1e0e22b1bc037006a38fa9a5c1eb269558d6b1a87daaa93)))) (q (q (ReplayFast.packedGroup 6 0x46ca241d01502aa10ec05e90811cb6397405f810f202a00cc08580292bfa16f48d5856b0b16161402395932d5a46cc3e7954d251613bc436864109050e1e0668155021603e40748f9f0082523ca9f40bf817a42040158e5b1cba124428391ab063a46a424d91af0b12121a05ece5b1cba02fc8d5831d235202f424d91af005612648d6967723661294b5a822d82e203ccb4140bd9cba396c05f91ab063a46a42529015029a010c019810b003a00a401580bd2b0e513403980cd0fbe1fac1c3822d225a534c07980e51e1246b47cf80a704ea085410b82ef251d0e1e011801d002a00a472d8e5d0c9a5aec19793b32cfe0e1aa26c01524f20d9e0b8912d045b129401581bd2cea46ca05ece5d1cb602fc8d5831d235240540988015235e151c05e822d06ce513493c81e702e951362a3814d0086042c07c80cd2a7d0d9e0148215029a010c08580f906ce54fa276c07329a603cc78484cb23590d9e25280150056396c72e80cd24f205bc89680d701be3c248d6828b2b120d9ca9e422d817a18ec31690151cba396c05f91ab063a46a42a3814d008600cc0858023002a0bf4177821309da0c9c3fd8867265e116c06684c724f202e40b78f0901ae44b205ece5d1cb602fc8d5831d2352129480a814d008604c4019810b0052086417e82ef09da1fd43fd881b265e0334a26928b064e1904327871722fe4ec408b822d017a5b02a26c029043212940158e5b1cba199c325967f0a62121a18ec4a50046007400a80290056555431e930b04320bbc3a795470e5902fe80a8023003a0054014802b0a0e0c748d780bf2352555431e930b26cf08643a7856286f3036c8d640bf8ae6053402180330216008c014843d0a8e0dbc27682fd043218b422c886110c621b405f87da86df15cc021810b00461fd43fd886d265e02fe23f80cd017e5a4a18ec507063a0cbc80a81310052396c72e84b106b246a4a26956104320dbc1bc9366a89b0cbc098801d002a00a4066944d00fd5586316843d065e053402181310066042c01487cf00c221b443584590a725584abc823907124ec2abcc4b10c8212042b585bcaac30cbc098944d82e64d9e11a93b08a0f125c24991af06b246a218ed015029a010c019810b063a46bc2588359235210f49b3857523665134030886b0a0e18b422c948f8a9246c2283c0290a0e0862a26c01d002a033403f8171225a037cad153678962010c08580f9003a005409b8805265e033403f8171225a035c068923f9e12469eb198f9e8c9b12c4021810b01f205ccb4196bb019a15ac9fa450785de405418e91af06b246a421e84b1029a03e40148e5b1cba085c1b783792516190433586b90dba141c2ba91b30b57182c37c4507826e55e4240437985de12c4011801d002a00a4b5c831b0cce4ecca47436f85de12c472e874f064e5aecaef866686b312c4014802b1cb63974aaa863d04320bbcaaf923f2da20c863b88666863b053407c80290056558440187f7063a46a4aaa863d0a72086417e811e863b558440187f7029a16ac276862d05fa0862085c029047e017c2839081063a466c12491650216129425884ab235646bc8d48321202a4d9c17e836f043218b42d543218a0e420418e919b04924594122917f047e00a472d8e5d020e0c84870864d04720d640e391a682170c748cd824922ca09148bf823f1cb639741bc810b06421c443284379863a466c122917f047e00a41bc82368b57151c21e95612c4211621bcc02b063a466c1249165289a55548d49015048a45fc283908100b6190432791ab2b4e46bc9b3857306f216aaad3c31d233609248b2944d048a45fc014823f2b4e1934aa685072102396c72e96c90b7a05c489696cd0a0e420408996caad930c748cd824922ca00a411f82190c6e553410a824522fe141c8408023003a005472d8e5d27660d3439682a7022643840d8912d2bf305c4a6955a780560c748cd824922ca5134aaa91a9202a09148bf85072102017c02d80f905fa0bbc94586410c9e46ac21e9367235e569c2b595f90901569e2de8171225a46c42a481bd2ad246cc26495a38c1646b2a26c31d2b460bbca2655a3803a0054014802326160c748cd824922ca08fc10c954d0c7a10ec2b24651805208d411b82f52b4d0d3601492870c9a08d417a872c863b007400a802900460c74985834d047e00ac72d8e5d024e405432891ab094a5af48bf824122ca5b243a7967f0c96561cad18666ad935b3c10c954d2b45194632882fd2d91194608c831d0a720d34283908100be016c11f80f9023e1ffc457865123525b448d785730b515b46255802b1cba05ccb5d952f2d9e555c19595df2d0b18f4333465181f2016c18e8539023e1fec433834d0a0e420402f823f1cba10f49b38459235e18b40b996bb09625b3c33395572bbd0c761a68507210208fc015865123565b2417e82ef063a4054b42832b2aaa46a49b3914f235d5ad60de912cad0b5b241a6823f00520c6c8b282412d690c76b6482ef069a08fc0148e5b1cba042c18e96850e5a45fc3268238a6cf15cc02f805b09da151c9b356cf82e60e1ab64c34d07055afe240966308b15af632782388ca30d3411f96bd235e5afc328901507060e2417e82ef065601ecb6456cd8e5a0454b65c1b121c15b26283908100be016c01595552352151c27687ff115e16a4015856b090d) (q (ReplayFast.packedGroup 6 0x21b43fb87cf01a2035489691ad023a0c7430891ae88b7011c1bc800d2102041480a8033021a4384003810b08b611fc21e91a904b2097c8b2919b0606120c99787fb2cbd120e1bc800d2102041480a800700ea042c07c802301aa033c8d68f0909be02e408d82750ff9116e0069081021a4384045804706f2041480a8033000e01f408580f9005621bc43687f70f9a1f3c21e80d5019e46a48d68f0909be11ac29c811c86f300348408105202a0434870800700f201d403e802302b246bc21d85852366031c0e68f9e801b00342b5800700fa01e41bc8455887646ba1c3c1152aa50de6006856b000e01f401585732d190dae267813b810604ea006c00d2336097c00343678cc20d3635e924c801b0d9c00691af02a603e418e811d0fea20041b5800d235e054c098800701f204dc12993b08277033c052400d869a44b430891ad0276001c0a69015020e0034870413b82760d9e1b3901485170a2c34d4367820e0d9c870413b800e01d409d80db01aa48fa1b7c4ef2d4104ee02180070276094c1b7413b900620143fb813a86df04c400380f9026e097c9d8413b8066042c09d932f2352001c03e80f9005612548d5825904be12248b2919b0cae0c0cb598539023d0d9e003800d80ea00321a6c00700ea06c4b6190e0845b07ac113413b806e126499740bd894601fa003c007017a44b40829081020e5b2a071c491092a46ac72d8e5d093212748d4813b235d02f60038169017a038cb41413baa5e561c39640e3820a5a9c84040bd800e04148408077020e4384006c023038a5a4a004c10d0349001e80a801d000e00240aa8159225a0aac8d74009800e007400a8009235e12c4155912d001a01fc07196c4801b00741558173275d0026003800d202a042c07c8015063a04743fa87fb1036219c11680bd098e00248d4849b2c9255dc22d8455235618b400784a524f24cdc333917f0c8208ac1b3816302de4ec205ed015001a001c18e822d01f2042c05e91ad2cce037c89691b10276129425591ab2d1246a209dc1e72d0502f605e8007202a003418e822d004602e407c811d0ff6205408584af2d0604ec8d4834d2c910d9e89680d1234d0d360f3912d03520344b60413b8046007400a8029005611ac236930b0c5a1d2c31a813a845b042c07c80cd01de599c8d6413ba2ca042c72d8e5d04ea0a8c0ff834d03d645fa004c0f9063a04743ff88af001a042c00e84df235a599c24e80cd01be16a499e912d0ad6058c840857317ce46aa003d015001a3c240038009045a46bc0ac837901f2042c015836702760dbca9f84972d190de608580f9092212bc1bc953e827715ac784800701f24054004822d235e056408e87f510021c6438b871106ce5a0c09d9081022e04dc2cd832f00524facb5e8f9f27625aac0b7912c86cf03e40ac811d0ff60034085802b019a599cb2491ad235218e4335851308d908b6006810b01f2007400a802b096254bc8d48387210205341b3807f08760334a9f8493093246ac8d68581045a21c21b3c14d021605c41b3912d2356124cac2443b887616f21c3c4b1001a042c07c801d002a059c03f80cd070e54fc24991ab08a310ecafe4387821a43840428015096200740b3807f00ba05540ab912d233608b427680e52d7646b47cf856b0b1246ac21e885e8013405472d8e5d001205340ac8157210246bc8cd83872b2500267848009019a0dbe0678f9f06b3008c06340099e12001c07c9015001a042c011801d002a00a4015953f0922002426383590b42126c8d4846b2616158a1acd0151e12001c004800d01f2042ca9f8491235e5a6c8d6822d035d0a8626384910c5a114423691a88013003407c810b2a7e124408e87fb0fda008c0158e5b1cba02940048085010643847cf810d022a044c840872d054246bcac391ab092a55448d642a181f2042ca9f8491023a00cc01582a12356192c2444007a02a001c8d7831d8a8a46c2006c04306b24202003c539202a00ac25891b10a9246a4a97846f08d618b426384b1017a459480a810b01f2396c72e831d21020534006817102e644b48cd80d7000d003680a8e5d1cb612c418e9081029a131c05e91650046007400a80292d0616f406693b30a2246b4006872d0226555c870919b010a54ccb2f400d8ad64054840814d008602f4019810b00521c7c2c3876f0b061dcc19591ab047246ccb678495276213bc006431d82ce564c2c585bc855712c4afc42a1892e0dba09cc2a10d120aaa05fc4f12d2502f680a80bd005614e4aaa948f235102f680a80bd2102120c1ac8139225a058c05f810b01f2007400a831d2a7e46a4066807f24f212bc8d591ad2d6255a2241ce5b1cba05640ab91af23365ab41c3c58b2d750d66014802b008e011428391ab22fe04fc252864f09150c7605e9081027244b40b180bf202a042c07c801d1cb6397418e933d23560334023953e827302f48408111005200ac09c91a92aaa18f41ac93668273405405e908102aa02fc08580f90046007400a8029070e120c8d684af00fe059c09c91af0a8e141ca9f80d12d25141e023804523565af48bf4483870e02fc05e9081202a037c28391af02ce12c4241450781be055408580f90046151ca9f80412d250e1e80a80bd210204348708155017e042c07c802b00ee01cc0668387235a120c8d785472a7e011c0db91ab0b26) (ReplayFast.packedGroup 6 0xb42a7fc209055145267bf905d03a64522007c10d001d110622084c4a2c35b3c2a2854923ad450e7c5906903a6458242fc85f037a06e47df5021a9fe450a80ed01d0a8240828a1d14320b6074c7be54ffa9fe42640e08f52adef02dc0d7500d9fc240340e98f3aa8630f2ca1856f58a3e17d4b79c4b90b955bc62fa88caad5b01d403983889237246c5e6836d1855246e1b996ac8b83437c8d285c12345176648d85d9076140de2a49036addf211419d56ed8c3e1d941129264adcf1cfc22996e72dd3147cb7456eb916e4dc497393ceadd312dc2e456e7ab7a18cab72c4410d355b8e340868d09c55b862208470adbf096c1c456dd895211ba23fc47f07615b6e0d780ed24655b66220846aad8b104c1d651e9a3d25b1456256cdad9a2f3c1b68c2cadaf05b409756d584a208dab69c167028547a616582c1168947768f490950aea4772b68c09d011e13a2b67d1e72046151c8ec56cd86ee0dcc5b056cb8a3e1722b54d6a9094a5b02992d3250d321752b64cd771a2e17b46af56c5858e28eab61c72b0746175a94ad295257e167ab60d5ed0cd15af61f683ef15d55aee27284e9007e4bbab5ac6d3281311f4a048646ad63009c29b56ad86ee2d7ab55c38906515a9e451857a842b18fcaf68214ad432364323569b8d721be2b4cc339056e5a5e41a8848a66709a499956938f8a1eec69f568d82ca050a04bd4010196025c1d856898db60b04131963ead0b0b8c0bf852128c7497ca31418b897a1adc0c546318d4e1ce43185679acda58042e985d50a6a59de261802eaceb08cc0fa566d8a6613042e85667807a01bc01d806d07120c8ab2fd50f0649594e017804f2a65593e01684472a65592e10481f4ac930baca0953cd8a1e02dcac184e5279a23a2937c51124dd590609281a8ac7f12e4a49946cac5b1ae413582a2ac475634a098216ac431e04b1655fd84be19aaafdc3b703f65624b119392abdf0edc34f95bf0fb25622af5c3c30582098c9cf55dfa98a1a3ca6955c986da0f8c8e155bf83f60994ae242a18db217fc06082a10f4956a629695c8ab4f0bc41d855278d8a57a4a9382a6a80712dc2ef940292131e743438908ab4756fc14053078a2a4c1aac4c2e1077a56a2ac3c74110aa4dc431854958db6525291fc2f1247d543630f9678a9231e24a48418b8f12062a870c6952a190c3e01f90e082d705ac18754098bea5022a42c76729094ed63c493b4a76f013c9db52b180924ac2918c78124614d3e1eb934e8ca34bfc32854e58ece5392a82c78b2a0921662fb8858a5c71cfc97155338dc254caac2c6b526cd195e0258656ab03055cb2f54af8c4a52ba053c0d5014d55fe120963eaaf3055408e557784be560293cc16724f146c612c91b0a25b096489644dd895e1372a5bc3db296d553612c954caaeb0584b4b554b84b2552aab4c25f2d9d5586255966caabb094cb5e55578d065902aa9c16b2afd238636988e0aa5f12aca9754fd84aa53f2a85c1652a1551e63509478a91317fca4448e38f02238a47cc76d11f1553e24f95faaa8f1da4aba54438e9a510aa9ec6c124694e9e25093a6a78b07b49e252a3893e4a8a946c03d251954ce3b495eeaa1b0e1c04e818ea9ff06e40de8fb4a9a71024ae1480585de2012a47d2ef255e06041d8546590ae1f542e453938e6e4e4aa26c1592ca550d62fa9464a6cf0f743ce534f8e9a084c47495eb04da09a401782ef024a0caa99bc7710ca54c1612d9304a51f12bc37b928b84ba19aa93cc58b02894996479884506711f3e24e80e10f9d493625685bca47f504c1684701876e1c028d9c4a1091946c62559684a35b15542ae872c8fbf010c0a987dea35307ac0ff51a781d24faa8bfc25b29b20e22896c63d0431438628785172aba11aa840c0fd02b25432784c15f0fbd3976a1286609a971a0434782a2887703bc21d4d0384ba499267bc09d01361a6a438c0e92c95217e85281c11ea92016176802e8ffb00b410b470185c21384b1183088caf058c9a7464d8ed64dd2325c7892869164ea09927f0b1f06140c092e889ab12d426a45878c52189c393871b0b2a160625084888a27144c67b85f51a95144e2fd85f11a05141e35a859c85731b3c15c44ed8e061c0433f44838e321e6223fc6890f31116e20380c11e8111460b18451028614d42e844558c52189423742a18542076a228c16306f3163ca6885d6863b14b430385d085432034491410b8e320d8a071c6b704ba1bdc99e84e2817f126421e84ef2d3101660a6954e801f05941a38140801b4cbc45585ac800f001c03e8079001e15ac22a800d2102041480a8059063a02fa02cc49700b246aa05fc00d21020de4082901501f204743ff88af000e16bc3bb825f2335003e05f91af001a42040829015063a02fc8d7800f235601641bc800d2102041480a80f92ca502fe00780bf23550166015800d2102044408780e3235a01641bc8105202a0434870800700ea042c07c802304a6096412f917f22ca466c18180bf235e0c7408f87fb0fda2054a7f964f04ea0a84b51849b1e1246a421dc4df017102fe00684512101003e0069081000e01e403e802b1cb639740078497092646bc8d4952f0876162cac9400f800e01d40119693000e01d4011800f017e13d48d691b30c1e5aac896400f801a42040238379020a4054019810b01f2116c007847f10de))) (q (ReplayFast.packedGroup 6 0x4d2449288570faa14842f787a50cea172ac30c5990ede4a8a9f7c5b10c2d08a60f582290401239e9f788e6b0bf1b5c2f987a4a7cf174c2ea871727cd617636b85f90f49616e07087dab0af1b64c2b5859b0b205cc30b58598c2e493430c58578dae2c52c2ac1072dad614e2878618b0a302c425f84e8ab9f09acae7584f8ede1662c26c1610289612e06085ff1f95586e0609498a99b0dc4a6653fdac3617c49fe889cb09309ac1685847909a0ceac22d25d11ed610e3888598b06360c43cb561b8eb616942f892c48b930b8c3bf817f303a1724b0d58418bd65392972c39525ca1e5229ec61d0a7960fec0e9750b07b17c4c10583b8e2e60e634385d6af2b05249879794b06f20fc18358238802187cc115835913a5212c19c8fd0ef160c638b85d0b05f1c449ba582d844a214c9ad8338a91b244448588f526325232c15d59302915a86b5088a0b05354b48d384e8b04f05dc92a582584ce601ac11c2252929586eb0d839c8477094c11d582187ee0b8c3c0851f02fe60742e5981f8cfa19e492f88fab03b0fdc171817f2e41606e414939eb033050c1af57eb87aa5faac0bd58903f6561ac0ac6b5296d604e3a4879ab0231ad43ce580fa4ba2322c06c74907b61e6ac05c17f0f0252ccb9088532e5a172ac04c8b7057e221c37c84ff2869601e36d84b511bd23c61e088f127f160160bf85dd2472215c9a487d5122e6012bb7c4b92edd60163ca86712d95600e34782a6b00311842255677acda59dc2e857ff8d720a9ab9dc61f2e7552ae92e94aaaffb06a40d7808f031d5fee0c49412ae730bccb9c57f983125922bfbc6990982130cb1d802eafeb1dac39646078816181abf9c6b50f2d23c697288f0a7a7174c2ea871d27a55fc619d884d11495fbe17194e50a3a5fb6bdd889caf032144bc08384afd71e6c38b87192fd55d7e41a975e863b0c7434697beafd706241d897e98d32175abf3c03d00760caabf2d25d2b115c8e897908303723e82b75d6eb2dd1532e16094caa5fb187c36a822525f94b9e97393710c3a1aa4b9193ceae631afcb9857e3a7de2152ba7c3e72e9d5d2699885eb11965d2445b57e184b6512abefc5f326595f7647f97bb8f022144bdd57db83125792b9bd5fb0d5607ec2109736afb3496c97b57d790a6536abeac7170b3d14be2cc85970a5e1222303c76b0c0e1ec2ab3c0772acd5f4e1e695deafa31874ba657cf87ca57eabe6c6c1296d5f2e1f09374af931c543cc57c78ef210a49674439836210e2be2c2652f5d5f0e0bf82672f655f060c4922eaf7f181c98057bd816a0b42bddd78111e556be1f395aeaf730f9c1ca57b7adfa51b2bdacfc9215e06e48a957b3adea17d4bd796ff2f6322ec215880f24d95ebe25c817f07ce17d492457ad87ae0bac135859311d20824a4757ab894e11cabd4c17f2dd150de178840907a650dabd3c3e32bf55e9613594d291371d6c44d57a385d204a41bf8326af4312a4239579f8d7618faa32c26507720f9ca3257298a3e5ca2bcec03f007a18fabcdc2d323355e663b58594818b039406252e38a3e4b8abcbc377169d5e5629a9254af271474a4157918a1e1adcbc7c4bd09d15e3625e9416af1704fc2988116a96b187ca5a5731842655ecb9894a4af131dcc9da52afa82e4abcbc3c41329915e160b287d0af0717842ee8cc68a1b1434275576d85c61cecbb657258a3a5c92bc0c67b0e160e52bb6c51d2ed95dfe0508280aefb17b49cc56cb8bba5b2aa07c2eb281d5dee38b85d6a28f454c1d09146aef3114c26a5777816e0b4abbac4b511995dce0e28fdcaee311f47e1576f8db62332bb6c76724595dae92e9319077617749355769809a013c32957678d320a92bb2c5dd2ec717d4996576195ae0b04524575f87de51b2baed3550a095d6e1e88bfcaeb307b411b5757879a2ff2baac1892b995d4e07e811a8cc70bc420494c30cc55d460bf96f4ad4f1d8c30f84b90bda11f4b5387e4ae4b187cb92574f82fe5ba491e94daae9b1e0417193850ece497aba5c73f2e934dc4960574787ca099c1cc57418d564dc441597410502113405084e4ae8b24146ca974391b223828afc54722bd5d06355862eae7f0f5c05b9583263521fe43f84d6a7270dfc094813d02e918ce35883b70e6a07ec2299393119e18cab9ec52d0e595cee36988de89af176c26b573985ea00bab9bc265076e09fc4209392ae6b19f41cc5733876e4e4ab98c44d0232153a78acf1509923c4ab97d519034d172642985c92e5b19e447a572b9cf2497ab94d7212dd15c9e1db95c8ae4b1d8c47a52db856e4b6c3225717816e4584b8b564b85da592ab91c26111995c863c088b5117623d49a4867b07395c7e254846aadd3176cb7456cf82fe49228b0c3d703ce04a4b7b501da2c24074b6757178d8a1a3cab595e92c76083c937564b84d2592ab72c6250d7e510cb729716ae3b54b40d5571bad62063ab8cc18f020e06baa32c51f02fe176c25b9465247152bea2194af2e2b110cb8a54838eb2520a286c50d08dd5c5ea219715895611aab89c02b031d5c461c3818eae1f0f9c1f78afea94b1d34a524f19a3c6132c78c527b8d6e49eab73c5db2dcd5c36b8287d0ae1703b41685709818217d47da5707a26e3e9c0dc9088ae0b01e403982d0ae0703b405c57018b4a3582b7fd46d2dea5bf697a8830adf71aacb4456f984b6) (q (ReplayFast.packedGroup 6 0x289451187350a721d6c1c6832f081e1c3c6b092c70d0e5b846a191ed07722b2a387c2e30f02147409a870e9a874b1cae6852d0d321304b7081832fee472c8f6825b085e512c8a54633a8c648ecc06863324c20e341978d53306a1ad4bf9879d0e220ed499893750bd60f84be88d429aa7180cc4a87110e3a4fa2319c7bf2fe21ad4a5b8373065e0e0c29e8735071a498491d879d29060ed46b4840f07ee39bc80d92c30a3a354c551863317554b0e1fb87bf0eb60b8c3c097bb11ea2114429833b258604d41328aa2a037474429c92c72b9a5b840cc91cb0a92406a6b4cbb51ad218cc55657f18f7e603473c926124761f24c5257298f9235ca473c73511cd518ea3197292fe2147c39a875b310e60842ed85c8b06f0cbc2059312b04314f439a875b307a32eabf8c7350eb65fcc388982126615cae45d934927095ca629e87350f7e1d6c17183f702fe5ca4b958cdeafdb19546ca947716955cae28f853d0e6a1d6c1718781065e6034930923b0706520c2ed972b11cf187422986a911cd5cae3df875b05c61e0455b83732e564e12a41c7bf170a333cbd38a7ca8c714f439a87bf0eb60b8c1c6832f07ee05fcc1e972926ce5fb43e48cb6a6cf1f2466c523b8d864d9a73cc7c9179519b628f85dd291a1e54336867111ea22d491d453d8f8a60dca318e790a7a0dc429c875b05c6621cc5585eb0c06520c6a4986b07ee5fc2a41c539310e62ac301873527ae520c388851d26ea0f846a157f18a3a5fc2c1bd4631cf20e341979837310662a2c1bd25324c20f7473c853d05fa0e341979883306b0fdc3e49836afbb21449c854838d6e498492993d7315a0ed438881a126ea628c1f097dca8c739e41c6832f2fda518cc1a9892a8c739e439a875b071a0cbc9eb87113042625273cc7c50a7a0dc43df82e31cf2518c6bc83f70eb656a46b0851d026a346419d85fb1096228ca4154638d82494c930879707ba1c5c3e48e790a7a0fdc29c87bf314a62b40cd92551ad257ec5564e799cf20cbc1c6840f0a7a0bf41c1851f06e21cd43ad82e30f02494c1da83f702fe39bca3158ad8a1e13a4c53c4e509765acac52c7bf1b0a5e9c56258a38a1e186c2d08778b13f1f246cd5873897a1b04c1857ef901e0762b77c50f0df1521645a88bb11ea4d2433d839a977f12a42de4ba38c065fba29ec7c50a7a521439a875b05c60e3419798832fda2efc5d98ba324a60dcc1f1851d026a0ed4bdd96ee977f0cbc1c6853d2fda1cd429c875b177e62acc10c5eb30412efe197838d0a7a5fb4a4287350eb6628cc1e98728a7b52145df87350f7e1d6c171878117a2494c93083dd177a293c355938510aa214c9b8853c81c71adc07186f8afdf4cc438e92aaafa30fdc39a875b2fdd52163e297cd0e6a14e43ad838d065e5f44bf6989f0a3a1694c1f98ab0bd65214c4bc89306e660cac1fc7c9307d620e25e8603312e1742c1fd8350a3a1cd46b883e3026a180ca0e98a4b06b1cd43ad983cafdb18143b59894afa35f3439a87bf071a0cbc20783e30f92366c2878e791af256a4bca978d313e2b2c28e81352e9b3814ba64e798f7e1cd43ad983f1a312efe3e29883177e14742b587350a721d6c1718781065e0e0cbe898ab0bd65fb447983731cf15fb628e9834afa35f44c418bbf0a3a1cd43ad82e3071a0cbcc51925327ae0ed438898950bd60fdcbf69484b1471f245e457d1b1062efc28e87350f7e5f443e28bd0afa3494c93083dd177a5f4452758838f8a628c5df97cd0a3a15ac29c875b05c6620cc5398ab0bd6180cc35837307c65fc6bf89482b157143cc29861303ce5adac53d8832f9a14741fb8135314e1b843b495b931531f246b858a78e6a1f24c52c75b05c61e046c783730c3e1c3e387833ab1472efc3e297cd0ad61efc1c6832f310635e4bca83f7026a103c857589d8bd65212c41c51d0e6a1d6c2e44bbfb13a2efcc3987c5175161ce3df8bab0e6a1d6c9eb87110f922e9436f93312b7217acc108ba2977f628cc419253076a0f743b582e3310e1814a0e87b107c22efc46a8851072a4e44c394bbf8f922b5c4278bbeb1470e34197838306e60f8c20791d0b1430964191589daf9a6274c49589faf9a624e3e287350f7e1d6c6b089df13ba1f246ad86df0a1e1adc37c825d3126143cc29861309624d42c4ed7cd310756a4c4e876b310e18143d883e10f8a1cd43ad87c9310562763e295a90e6a1efc3ad8d790a3e1722c4dc6032555624e3019892b1330ef456558978e3a625620587b0b1273524c1f8cf4b11701ecc45579d8d765e72c48c0c11f91623e3ec8394b11b1a1c3cc588b80e61462c44d15103723f1a2e4c3f70b914e461719390b10f1814ae04d438d6a52dc93087972b0a1c44998860517462a64afd8d42b10b099c1ca58839ae2147c2e4583f8a3e60fac1bcd63154e60dc5d758438c0214b4c218798b1030edc183587f887e11b2c38c85125ea61c2c3ec1351a415fde15182a7041200bcbfb808f0bad61ee2b185670b7211b2bbac6ad2ee955b630e86a930ed304e609956cb0f31a3427558778f021b6413388ccb06f1ccc171837103f656241de983710a561d63c082650d4a2332c39c265144d61c62e5867d11f561be2548566a7ff4ffc3d257d9b0be17ccbec586d826a2a82c35c1351a9161a62268566b0cf28e41eb8adab0cb14942d89458b0c7) (ReplayFast.packedGroup 6 0x5ec62f0972726da1e52b8bc7491b3a1f1c6cc4d7dae8622da4f9c9f30e9a5c5c3888d7d1aca1eec3e38d8918de36026bec74d2e2e27cc6be97458f7636226bec74d2e2e34144f9874f0e9a5c5c69785dd0e2212e43e38d810dbe4dd499883e10bd64e6445b87d5106a221c48a98871a9e2cd4b8b89f30e9a1cbc38886db018213f423a847d1afa194c10f82bb057a10b4a5857178f8a27ca642c6c519094fee25282590cd5360e379869a99135edcbb24c87916e221ca4c4c85ae2e5eb2641c2670776601263cc0b70d8a62b2637c6df2b71318e38b87110c064fecadc4c578df212bc3334c39a7b250d24f9c74d0e92361c3a78d310e2230e46c58d0713e6307459b97d318fe315c13383fb0bd618143018d511ace147425c817f2ea25bfcbd8924893e71d243a6874f1a62361c61c8d8b0e22341c4f989f10e5e14f43ad8c7f2eae359c2fa837318ae18146a885a529ca224e449983298af4cc43e48d8298731d343a487bf1b0d2be61338b4694c7321c9308c7915f2298c62b974519061ad43ce8c850f7e32248f686df310e31bc6319427187262b428781a10df2186c12e961cae8b1f246425711919656f6ba588b69893232cade94de95f32be464485ff18912be68f68af918dd5bbe287978cad3f128c2455621826a03047b055d986e60cea9a6c6b92699537667b9710a8e703c416d545ba9ba01629f4c095031d4d2e0958560a55f22ec09a97eea38f143c2724a6394c6321e64387c519092dbe257969e95f317d46244a638ada2dbc2ce86c314c6498463c938115f139e615f86f89ceb0b7c3a188f29cdb221c27e4d6984824d2a663c0cd05a126e6254803f0092039c98249b787a64fa2480c44d0ac123f60e4909691cf0f5498b489b81da0b6a41ed72708a621fa29fc135211d0c2641e853f0612088c1ea8b76907b14fc184822305be0ed439a837307aa0f745359261270e320229fc7c506120ed439a8539065e0e0c1b982230eb632545118a2517a20f4416f8acb0a7e627c41e8d792c42062466f95cd1a32358447385331136362c238861d08a607ec73a945a9137169439a889a91cf57346b083730eb6239c45283ed026a611a473d5cd1ac261042e9489b8caa5d143bc483d992a0f4456583b50a7e1dfc39a883d0c3a187c6c586551b2920f616f875b11e6516c46a81fb1b1619546ca884f169514fe28f851d1af25d546b04309907a1f145e882df144a288c1118c95313e0cbc1c1875b17fa35e49ce851f0612337c4738d8b1a32288c5128bfd1af2337c28f939d17a20b7c39a86551b2a51cc45a96f08613288c1118c95144a2ff46bc851f273a0b7c39a83730eb60cbc47e8acb078639a48e3889b0a7e20ec18485450ef123f628792ae907b20f43ce86b51cf120f641e82df04461d6c47e879d0d121ad448088ff8f92323a47ec8fd0f3a1ad4b9448fd898e1dfc3c5879d0d6a35a241ec73504461d6cbe0925324d230fc4db89b9199e2ff491d861d198e29f43bf851f0786576229fc8ff107a23f416f87351cda0c2429f96eeaf83088c5bb931517095bbe734889a879f0f3cc0956c3af822402b10cbfd097a0624b61922f2b93104c1d955a58b76186aa3bc177281d4d9e1e6812d0e9e511a947c5210bda4bda737c34d08d25692423c5ed28fd17960bb81a686731adcb7742238f7e0e3419787c504460ce41c1936717a20f7c1db840f2b910ce6111837307c61f143df82e30a7a1d6c19c856d159661949c28d61108e214a2b6c3db262d0ce6c068d4084470dcc1f187c50f7e0b8c29e8781071a1d6c19782750ada0e0c2068e6f251e518c5e88b4b076e1cdc47b870104ce474442a8853107e4d6c183833b0672016411182210ff61ffc40a885b03fe17942f486a92ede3462947c7bf0a7a4d9c6a0456d86e60f8c3e287bf05c614f43c0838d0eb60cbc1ec83d7313e35045118a252fda5fc409698650c3a1ccc6b0840d169651dc6ca865b0cb24a3c9c891c310a60e240b288c511ea426c2b68778a51f10b421796210712512c2dd912f251e186ab10c74f064e467489d872b26a2158aa98c3d7025a510cb1094a508c654c2bfbc0fb2a7d5fc6a3197ed1b155f8e25b88cc8453090411454a78e7e529a93dc78724f5304e3a58c12afa31d7cc2e54df8e7e537ab93c73f258159d61799674a9771aaca5d5577809255daa08c4b1282124061ea818907621c64c46890088bf1c6422f5659806a59629b3c53d0f7e5fc435a859d296e2e841f1923b24c24d9c54b56218d7e0f5c096944304260aa4a528463015e20129c3c6ab297607ec9c354838e125882a31c3dd27d31b0c91a5367abf634ca980cb27167e11f458a52c385c660b49c851ed8c0647b43cb98310e221a34adc51ed8c061a0434391cbab721c742e8501b8c0a4c026b4d729313e4d9c28f926911ce1f246c2470f8bc25db2319c267292914f63e294630c6614f46b498870e1e180c1c698368e1f35241b9986b07ee147439a875b05c61c3c19d861f109635b4451989d283935a6319946331520cbc1c6853d0c0e60fc6a9c7c91ab5350e30086188a7b1efc319989f0a7a0f8c1b9875b05c65fb229ec7bf0c66362c29e8d43076a4e445a54d438f7e18cc1c6832f1a86103c5e883832e4d14f63df853d19be1aa422987352fc5350e31987bf0a7a337c6c584530c3a518c6bc83e306e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d343a7872f0f765a4c5a48267101605dcba39349122e1e542f08cdd1a2e500435b98ad082203040cd8fb6901707644f9831b0d4e1dec30e872f0e2e495466e85e10f2a242cc038d1688f7099cbb741d9831a1b7c18d89f30e9e1cbc38898872b724cc42f5847b03b2285467f41d988f61cbc3a789f3031a0c6c38893310bd607649ba83e1310e1a9c3bd861d101622342ee8a18911b2234485931927324a3c68f49158bba177c655488d8d4e10bc3ca482fa61e542c0a3957500f2588c191480b8e5e1d3c4f9818d06361c4436f95b908f64dd41f098870e9a1c646a38aa9078e20bc63988f9079a025c5978c1501820b0409a8f9f1eaa5c140a3447b8e5e1d3c4f9818d06361c4436f95b9266217ac0ec98870e9a1c6423d89e307ae202c63988f9012e5924987888c88f7621c23d8cf318f23274217947e88f7621c353842f122231e423d4911a7321774956447b9a3e51fc65541d9831a1c4499885eb26ea0f8436f95b9310e0c6c4f9874d0e9e1c6438a847b11f20f3404b9667122207646a38cff165e305455480c1026a0f1c7aa94f31efd07661e689f306361a9c3bd818d0c3a1d3c3978719142a12e40ec81770762098448a8a1996325a2454949158ef64e642ee88b70faa5dbc48a8a37078e4fe250ac6a719ca33cc5898a850bba0b0413183c728fe1e5464e89130a1e5d02488c6b92c9249fc0bb930f096622340ec8ce519e62fdc95796ca83b3244445d880f03b607640608b25026a2ba2488d3990b96148468f488d879a351c69389e519fe2cbc60a8c85018204d466195b508a63d6223dc711031a4dd41f086df2b720c6c4f9874d0e9e1cbc23d8cff18e620bc55483d7101520be69386a70ef618741e0882f1986178425a87951226498c597482f8782099436f86a70d6e143c37c98ad057e02841408825105e51b4597480b9a4e1ae440588c31222223466180b73159223635385e107761e52405c6a7279a4b04661447b831a1c4499885eb26ea0f84c4389f306361a9c3bd861d0e9e1cbc23d8521101631646268afd2732177425c96890db622dc53393710d720f5c97393cd1875202e4058ce519062c4a405c17f0972172c45d880f24da2c642ee83bb0dfd11ee6798c67164a05fc23d926c8b4f5c842e5447b90124bd4405877b27325dbc1338c58863706343a4871106363674637847a8b4748f4ba8447b8e9235d423d8c9102fe2d1c133874f1a7a147c57c97b31a2911ee3a48d75031a0c6c6ce98870e922d1c57c818d0636367436f874f1a7a286450a8a1714361b8c4f9872f0e2235742f89375081230ac09a93311a2a030408185a10b4e168c23d81dd1016202444392f5286a5264b7884ff08ea11f466d8d910c361adcbd68653252607a445c447b8db603043bf8a19142a187417e81e103ca0f341728cdb0d52232c61c8c492d1222dc27f81f71ad220d49ee82ba85cb143c30d4103818204d43b385f10a3e1dfc30e92e328ce228444e88a5110e4bd4479880f286a5264b7a810305ca077406f849508f605f43e5888d0a1552e63b3983c95f306343a4831b1b3a1c44be5431b8e922d1c2038749063656f4563431b8e922d1c68a80c1031a27cc3a78d3d15f253546ba85f72e22336c35b94b919221b6438c871104d659241e581772dea5bfc45b88bb0faa0afc41a880f12460a8c15e81df29120c6c10f813106ca30aaadec7491a2a53546ba8b470efa27cc30e96faa9ab1d24a5c8c91142e286cbab54b98e922d1c57c8717297256f46ae875f0bfa53bc490891d106a2144b508d75304e0e6468a94d505415a863a48b472b7a35742fe875f29de247497a874f1a7a05fcb5055bd8e922d1c3a78d3d2b7a35d42fb817f2e2e53bc38394b310ae1f54b5057178e921d3c69e891d25ea5a86b7a8d14ab7b56a4a5cc74919b61d244f98af9168e1d3c69e8d150d521df430e9807294f2324b93454f8a3e114c2ed854ea7bb0afc1608ac726d31ae46a586f8872b1df436b84b5119a215449094b907292be63a48af9158e098c5a34af98e922be45a3487f88a621fca6f4af98e92099c648964902ee0f2c0c686b90e9e34f457c8d750a3e19f433b877d142e286c4f985f70b9622dc6428cdb0bb64b9a57cc74915f232441e6874915f2324438c826127b92be63a48af889ab5a842bd418d831a1eec0c687490f82365a0c6d4a7031a1f1c688418d93e6529c353877b2e2e18743a7872f09aa56f469b8c8b2fa635bc2ee9765097217d445b88bb0faa203c48a879516820ed40609263031a2b041f0964902ee10bc0ed44d593e6529c353877b09aa5c5c30e874f0e2e56f469b989b1ade2d04bb284b90db64da2adec7c7294f1d24be98d750e9227cc6cb869f142e286c26a861d0efe2d1c9dc86cf07de3454b44963f158e099c64883cb190913563a484d5168e1d2426a8d972e2e1d243a78d3d19b634542808c3918c635d261ccc392de148c6c0794a689ab5c5c3a784d5195648c46318d26a7ab03d428c52318e9e34dc2ef84b719ca1b342808b190bea27cc353877b0c3a1d3c3978719286a220c97a8851121a0e142e392310f2a09840bb8c59076a0ec243dc5f127a91356ade971709aa17846318cc289ab5f04ade89f30d4e5f4c67f8cc30a02114c26a887b11865c9abe9cc632e2d5f06ade971718c635baadec9f30f8e3354ade97651a21) (ReplayFast.packedGroup 6 0x48de28f93f6a3ef099ca36937b247113b6276985ea28b189c3128666a0c3244c9b894ba9f3f422c11b4f3f8d521ce468fc5df0f291f9630e86a9096a1f92663c653088a5aba10ac4630e96085434386b30cd212942254a0f87ea4e44112937b056d282e12c821693e7617c381976e93d30bdc13783b2800f001ca3d93b0935f3f940dc8f3e922f3edc8a281b92135241619282512a1d20be080832b064e095ca25474f9f5206e4846474d84c60b0497e467588c6159a2e3d319246e171c2e286750e0a1e923a4c6d325a115e6047802e88ef1e1cb9e444f87fe17fc3d2437b8fc60c6e96c88e085cf040401e803b0651076e080806f007a00ec03696aa831b083494693fb0ca5040648287490202498c68092630202063448b87490e221f246378d128203498c0804133a05615248fb41039f120744833410182020634417831b0b4a147448b87490265040608089170e921c440818c6f11f231d20bdd08b26ea363a080c18d105e0c6c2d2851d0e9e245c4f9874d0e921cbc38882fd02664dd41f08100826704cc2fd8aee826762a4301941d1415040630e8c6f26621b7c59885eb02020ce466286a92b7a529a080c5a50a3a2cc436d80c113d21e043ac861d057e540441988371186225c44f88c511ea20342bb857902020b9c12e847702661de4b93843506f633140ed817b089e31e46634905a4c6245c0818711105e0c6c28e818d0b4a27cc3a687490e9e283c36f93310bd65c444828aef1a3e1d244d78cd29a3f0ce435b825d1a3d24164f9818d105e245c38887490636040c9318a0f266217acb88937507c223e428e87590b4a1d343a7872f193e2c5462786b70a1e05fc133890526e24184924867109663e7a830c3b918f22a1a482c855120a5f1a507ca0f0f92344a507c5f10a3a16945778a0f14152bbe3699060941f12e4370908b298a0f843e48c8d168605fc133926d085e4922505c7c91b1d040e0c687c50205224e41888270501040e0c6882f063616944f987490e5e1f24a6a838d2d7a224c5ed8a0b1a26283c5a1810315dd224e3a489170e225af441789f30c3a1b7c63793310bd653943bf971111262fe45758995132e2fac35b97ad2df62952449c18d06e6245c38893310bd6063418d8759105e1694397889328cd53963a4882f063606343ac85a50e5e305cc4b94e4a9ab06343e489170e2220bc3a4954f08164dd2988c5f526210c6e0c6874929aa498c6a9874929aa498cb11891713e61874388937507c231bc67a8d490efe0c6cb7d8aa0863720bc3a494d524c61c4448b89f3266217ac6378d492e220c6c65d5623922e06343a496230f8a1f24c438b42ac471f145934af58a7a2bd2a8bd5171815553e613853d1919545e29e8c689ad301146b454d58e9a245c302941d310e1982a0cc781283152561f79688905f498c41754778a4205fc2e54af995f2172aa0cc5f5273b05fc25c847b10aa22dc643d39d296520be3a78749163620bc62d83fb04ce245c3888c8718de621c9988d291a4217ac0bf951719ce5ebc25c926d0b9610acbdb539d8e1a172a936c17f097249b440492f510a2172c38692a6905f498c1e68917031a1d343a4874f0e321c4458d8c870dbe621c3d788f9180220bc673809706e661f40608f551ea610b42178f512fc23d32643c18d0e921d3c3e48d3895f322ec40781de922f1d3c48b874915f2320eb498d4095f306343e28af898930304bb185f5190d2be648b87491a321d2448b8b4b13e62be46bc85f52e22337c25c939d29aa366c3a6874f28ee506445b94950c3a320a57cc749122e53546cd818d0e9a1d3c38b87150e22312435b93cd2b524aacaa798ad0bd62d2c36d8af90dba194c93d833904a60a1cb854c498e92245c4f9861d19be1aa4b9388c9189232545a595bd8f026092a6ac9170e920634371989ea93f07bc1395477922e1d2468c89170e9227cc3a6874f28ee1aaca4acc79159551de35b850f0d1e1d2448b86f9057e4e7434c826113e61874a3b88b72ea25bd464a8177293e2d2c1f086db2c7d51de28786b713e61cbc9b88f9f9f3e18baa0ccd792ea25bd4a3b8c9495f334646ca8af91ac14fe625e84e2a7bb1d64a0c53cd897a1adc28784e2a733325429e8c2ea5cf17d46bc52c181ce22e24d9c3fb292926be4d78917031a1d243e28cde935f498c4d787490e9e1c446568c3d0dc24abc65d95b9211614746628b0b07c25f0c64f49af8e2e285448b874924c6337c370874f195a26bc4d9818d13e61cbc3888cc521162c2c1f08409255e2fac65d85a5193e1f2408152af8c0a1eb2931c7c50319113e2278033006e1532227d32f0fb61fec3e6844f023615327cfc44d09c5347ec568c792f79320e355926298931c5c50a4af98b4a14748304aef991a283450897571ae1286636b86d915dd28560c497e9281d245e3df818c911b1ef469c480b81da0b5a1fcc5f512210c6e3a6874f18f1076657483f915f9063618d87bb1016076450e8a1f19260634bab8d76831b202c0ec8c93143e28743a78d3f13e60c6c353818d0e5e17744468795076a0f1c56486b904d65924642817719ba12dcb75488d83b20c6c3a78d3f12164c64bb28d16901707644f9831b0d4e1d3c39783bb1016223469f8d770bba1e54bb5890a911b1eec18d480b83b2202c1f283e91691202e18d83bb071a07644f986a7031a)) (q (ReplayFast.packedGroup 6 0x49c0d1809ea26f1894315828f2243095410b502d8a425a9a6ccc1fb1589365e13282e10862106cc47939e860f0b843a0826503f64e7c42083069b1b1a4439386250d0618a438a84a7095213a42b184709b0349bca0b4d6f800a55e26acc6250c4e198269bcac503ca2d12688c10d2c8d33567388e5f086238aa645c7730812551a503c625140d309637c8bc7895e45125a0c5250b624c32560c7c71a752876504989f1b3928263e3848293e727cc511488d911a34f2503c5250e9653da502c0f12df1280e890913704f23bfa4f9c7c5143926de3df87bb142d2166b9c92568b3f1c4438b859e90975fcc28c47d9a44e3f7427892248e0b1b843b497688cef00f4b4a411f823e002c100466384c64d122cfc04b009e167a2d7c71f2529120e3e2818c880b0ffca77924b254d0a8620382a087a70cd411543cf820a51ea05ec04f01790e7636d82e307c61d9c112874911aa237442887d7109a4e4496f92d6867721f4b4b82bc858b0594a684221a3f240b42a3920683cb13843ec95ea83c75cd437f418d831a0b1464581e51b2e60345e388b71056088491d926916822b04af58d80831b0b1464581e51b2e078c69b922b1ade06342fb88cb262a3352162c1e51b2e60345e3818d07e648ac6b781e31a6e147c2fb817f29b6215442b93490faa172c33e86710675078e0c6922b1ade078c5e382c5191605fc1ff98651ab21d7cc3193c928720eec56094631b2d078e0f1818d058a322c1ff839d1b2e518c56082652b1221549a4833b0d3a16721cec2e1031a0ffc9158d6f0bee0efca3093c910aa215c9a487910faa0cec33b867d10b21c142e5433b924a2d040c683ff245635bc3bf89f31a210b16110931703ca365a110c2210319078e9158d6f031a05fc64581e304430f54b3141e3a45635bc0bf8c8b02ee078c61282f1031a0ec434492352cc5078e9158d6f031a17dc3d0832f080a1d8468894890972247c48e935b25ea078c64582c50442356429081350b9605dca5194cf178d0b160f18c8b031a3444a44891d25ea1b5c3b08405065e48ac6b785f70f425d94b7a93ff1b2e05dc66a86c107aa120cb62422183c6322c0c68d11291224849b88d370a4a16c40f28d970e8e157c4db844d158208845e383d5246a49a434e8d810e82491a110c1e51b2e078c1e78c8a83cb1eec0c641e3831a3444a44891d10a24bd436b8761080a48ac6b7817f05c65d4442c839d11f634dc6ac826515826194a318bc7077e365a0c6cb410cc635646cc92311916078c6128135290248ac6b785f1031a088450281e4844336649188c8b0cc6078c612818d1a6e48ac6b7821f044a36343b486e10ca6344423a86db07a631242ee8d9683cb0fbc0f18c2503ca0ad415f82c11582088445a88bb26b6203c15dc33d08620772110cd37245635bc465931d19a90796419883726b6203419e843503b9078e2049622831b14e41f7922b1ade35642f88521140e280ca408135031a2f1c16f836d067621244258835101a228c962857b092e28140ee81e303ca16bc455932f04420b1415ac2bb0cee0ad2502c0c11a2106361978a09140a0404175918d1b1a1da437092770a5614a4a17940f079a04b40c2832b2ca608240c6518da90235649158d6f044a1b54a048d108cc734449319231191636645a083ef0c0a1dac9158d6f0efe030436d86631a6e4abc3d8941d0d0210246c68c250c3e1d94112918d178e576c6cb873b2eca22dc41a82bd057619cc21683f8a31b0b7c3a1836d24c9198e5a080c1245635bc2fa84b907de18143b585250b624634bcc813108ea2be4a4c81771116198c4078c2530ca07745e3838303c20db4b8493db0c29498e9158d6f1a2217d428d8d990c0a48ac6b7851f1a6e16c4bcc84750ed64634098870d0e0a48c46458b4107de0304a4c888511064d6c97a938f0812309419d986506da2f1a918cd99245635bc1f38b411a2217d493681e10856147c2908d371ab218149f7442b87ce17d493684b904ce05fcbd785cb08565d7c45b4a0f8daa283a1e9cb4124c2360498a8cd524620f4c56052318d5248ac6b784b70c3a1dfc131867f105a57acc068bc687a71b0c1e9879ca45750ac6cb922b1b3248c468886011ab2282450296c319160ffcc068bc724c648ec56056638f76365a918d2311b2e50ae91587bb1b3148c69158d99285649849f398731a6e36040bb8cd50d5248ec0c4980d1582322c5e381fb07fe48c4a6d522bacc6344434686032b720c74a0e871d0eda35646c6922b0ba6309423e930f0bf65a2609a90beacc7180cb3692c70baa3564a0e8d111b1a123c23e8b411a2250047eac5fb1fa9588e3d0876d271e22dc44396231ab234443d887af21162d042f586030d8e36346b7847d018212e427e56238eda551e30287b0a9cb180cb3c54d5a0b210cc82d54a7acc612029ecc4b9251e4f6427e439d8bde1484c319871073a247433b87a4a71f36649c78c8b294e1ec4301817f1add529ea538d98a71f36649c78177294f529c3d8538f93d22d04a6a95470f6a198c6c6868f184a08f411283b307d60bac5e38383271d53565a08d110c0a0fbc060924115820b4c1608fa111d64ac2a53c5eb0c0a180c6ac8d6f1a221484b7952e585c21cf497253f78ebe17f43d247498ec61d229d8c75d0f494bf637092d184664cda961c7652585498eac4924b2fa1) (q (ReplayFast.packedGroup 6 0x183475440138066015c96283471d3a0594025832f008a207412f88031c7e07acaca82271ba20ab40638e6100260234b408daf09224d4c3ed480384be1894315803d00fe2f1c2488ea70fb6036c0708daf29fa398202bc0570482090c71f8e61226e4e3c72d4479865e3944022881d100600cc38d87290e42189c38a8e07029a03ec09b856b09ce39841218e5f1d5a393c03b80cd25824edc3ed8dd11d460abc23c95109c9f495c7278dd1037238b2960c71b0e521c84313871500ee033407493b725821f6a92bce4f1c5a06c49f58e149cbf15ac31386290ae215d4754969f1d45393e306860f1d523a9c24e985a89cf393c08c86910e4e189434186290e2a06e40e981c51c5a3ab470a81950326495c306860f1d0e139c755987b1d5215142c987931959396e08c8e87111e10bc716816f0fa203c40b78ea70e52189431387150656198472d86770dc63a8c28484f11c9f4a046e8400d801a0cbc19a83311c9e381c74e8015003a058c2058147082636dc1e8988705a5003672f825d001a01ec8a2400d9d3e396c9b28e3f03d658dc07882450c4a189c03884af094a12c47538ea31d52198437194611b5e003406a96331ba1003602287dd001a4d1c410942aa8c30114ac59353103600349a3942b88fa08aa9b2d13708523a1a9a9c0db019e3a9c6e880491a054b0675384951d4539c69348ea29cd71ca438a9137064e38f272fce9f09621ddc7544e5b89223a7a727c32f066a51147034e4b9ba258cc6d74e4983423a1a723c6910d0638e627195188f470f843d147b59d5a1e8e3da87a3056d373e3a0873d156935fe01d8e4699ab06e46df49ff93fe15960d881b31b790ade15b856526ca0fbc15b4bc59cd610cc72d42b7856e15945e29257185d2f162b282b70f8a30b2500c6910d06138a11cc6270c56093c11c49ff9bf607146e0458f807618ac3148095020e00ba15bc2b724ae4b02206c6270c5608f21e4c3c9192a62645e842b78c4e1594315823d056e103472793531ce20dcca1542b78d261ca466a858f076244dc15b82250c4e18946bf87290d260ec49a983cd28262f1455f836d03f638e215bc7290d26163c1d88cd5057e189c3158565047a4d4c725836d079a504c5278bc504c61b5415b883325b2213a2c7c6270c56159411e858f0826393a2c7c5650c4e280411289ff0b1d33569a985651c9251842098cd51cbe1bd41578dcea8c3159434987292b913926313862b0aca08f472486270c56159411e93530866392a9ccd3991a8150ae6c98c2d044a2d22576caed07ee2c02a04c07b00fa0e229f7c6270c521222500c999140208944b25235a46a33626f5c73f1bd52b065608d409b3336146cc8bca9b6f1a4c3948db6a72310dc716538f8c4a189c2579630a6cb0fb457653538c4e189412f85650cce01ec1c44bed97da32bc66e853d187d4cd6a5d980f2b114c362588e9ea5f31a2c34186f92c164a5612f8bc69d3f09748a24c578c4a18ac89045939b5e133c7534565a4ae15921e4d36507920f045bb45658aca164c6ac86250c4e18ac12f96250cce2f1c2588c5729fa1ca438a92730c35320e1db8c94900f0f141dd8b768acb164c313880725f20df499a8319190646c434887270c4a1a0c31387150cce2f1c25884e70aca4c34b4983bb1d3d320e99a86272362201c64a862b0c4a164c97c837d266a085c6ac831516960f943418693054e0dfc5129295063212c42088c82a68b1f1466e5335a66a4be42c9837d178e4be42c9837d1ab21a2c31286830c4e1be433380772df14cd697c86930d060f5c1544e9f8e761f146c48cdd1bd71a9cbd84c838e4e1c542b28e9f1bd6320a986cc950f8a324a97cd6250b254b7eba18854900f164c40392c580ee18943139672900f164c6ac880704ea5be462bc68b0c4a1a0c313825f18ad4b065a587c51691498e51287c5143d399e6d28e2304f2387a403c593100e0f34b1248078b261ca434983b10d06399c40382a89ccf252c4a4858e900f1894313803d0b1e01a4b3945938b26582c2c98807184a38942148e28984b10bc9624807900e0f446ac9263100f3094b22871b0e521c5440383df05ce0ca40cc81250346027c96093529173093c97f480780d639542c99645100e097416894fb01da027c08281a680d701bc03582d0900f591438d87290742163c1b0806b1171164e313862b100e582440380f12c8a1c6c34586910d261ca4341836104ba399c20882d12c76164a73fcacb07723252733c0f1032a48fc20848079ab21a2c34887270d06201c37c86110c1e17442c385131d36399c2128e7e9b6f163c1d84807984a59146ac832f0d161c9c34187150df212bc96f91450c22183c0d0819f00de08fc91585630b0e201c6db52df8d16189434186270df212bc1298666a5af1a2c34186f8984b00f4b22871b0d161a4439486250d0618ac6128255042e4bfc1b0859308214b1621a8e6a984b3564345868304b23092957c4df08d94a56312862b007a095499a8216a4d3189c3148589091549962ac9224a4c71c6c39482cd25fe4d4a72ac6270c565824a954e47833a064404f4df78d065f226dbc5132b2e37dc73f8e471cce39546db815706060364b2c522b8c5618a491552578d065812923c6830e2a06843cc52358f8e337a918c25325fd201e3138629100d48aeb0092f8a44b12a422a518d8332) (ReplayFast.packedGroup 6 0x12a4912846d0a7213a42f18179084a06844ff8e2b1c6e377c2c2811d2a161032212ce290c1a3a6a206c1571c490a663dd92d284a31a2c31286830c4e198474f86f8844f189431484a7255d07f675c84f11d6507ae0b194d0826f012c0868578802713cc27a8eae8017002c6f681eb1c2a004c0c88e2c802704dc75680130382374209bc1eb1c2a004c6e881370c1a59bc71681b91c0d07ae0098dd1026e07ac30681b31c5907ae0098dd1039a3ab2009c0131c0e01240058ded0b1e07f2009c1eb1d4e01240058ded026e3aac01d810500264ba47568081011a36bc2c980db014a1fbc44a967d1d46128c93441eb8092002c6f6858f1c2a04dc308860b03d638b20fece1503fa06c4716413783fa38b409b8e15044e094209bc1fd1c5a002c6f68199026d094630d81fd9d56002c6f686910e4e1a4c3948683033a06440cf85d709d638547438df7076207f42c98793047333140bf8c3c83fb1c6c34587a30c1e3a743d68410826f10bc743405794c6319c23e8c4c80270414b2d400d8092163a005c00b002639cc08c824b049239847358e3e8017003475380131ce6055c0058e0701f6015c6d781fd02361fec09b881501c209447308e511caa08e20fec0131ce6189431582fd06060c0471f8e870532086a02bc00b1c0e03ec0068ea7002639cc0ab811901b604dc08d830300ae38fa09bc0fb00863a9c0098e7302ae00cc31386290fea1fec400932f09221254751848b0ad604dc1978335081a3942005c00d1d4e004c73981570066012c21284e70ff61ed40058dd100821f6c3f488031c7e0c0cac0811b1c2a03e40fe85798c5618a401c85789007003475387b5006610940098e7302ae002c6e880410fb61fa427387fb009618ac314803d2be60bf408d80f901fa00bc70a808f03fb36bc723813a8017139c3fd804b002639cc0ab800b1c7e00f46888e1501fa046c17e95f28017139c3fd88031cc2003475387b5084a012c0098e7302ae00cc181958102363854001800b1a221f6c01c88131b5e09e40fe4803802639cc08c8e6b1c7e56049f68e148f6b033406a80db1c95139e0068ea7102a139c07082511cc222e472844e7801a3a9c21280131ce6055c019932f008a3944273807d25fd139e019800d1d4e10940098e7302ae4cbc02393ef1d451096248849d092a39c475440579cd610cc730400d802604643948715001a0ca473587b51cc1003602b8e15001a38b4113c1b327b63742006c0131ce6055c313862b044e0034b048e50844f139c71f80571c2a03f40098e7302ae089c08d87fb0fda39842128daf08f309e423c44259cc2004c73981a108491ed62198e7289cf015c70a80fd002639cc0ab822702361fec3f681190c4a18ac735821b1cc209d423c8daf053210962128e8688f3021406c80a2844f004c73983032be638fa02bc0131ce6015c71682270602065474342278026046434887270e521a0c31586290e2a089c6d784e71c7e0ca423c8e872aae09f4496892b2c023aac2b384eb148a290c2ed8a3e89cf015c71682270026046434986250d0618ac73584e70436065415344e780261ca408c8715064e11e602b84e6844f015c0c98e2c80af004c21a8e728027004c7168479086e3982009c4791cc2089c02b80130fd203cc0ca81931d0e36bc13d80d90146020404180c71ba11e8e38d868b0c1e1e8c75644e7832a38b223cd38f00ad089e02b80130fd238541138daf08f24e3c730447981b211e4b1c42279c2a089c2738e610f6a392407e80130fee046c17e83052c1e38fa3dac16f00ae03bc01c8013102605640a68ea91c0e12b493e86571ca2095c71f81a11d0e09dcabf44e780ae00e407e80130fee096c273811b02b205347548e07095a195a273c62b0c4a53f471f83051c91089e7168e152a5a06cc6e841eb836e3ab202bc1eb1cc24e440f58e610026204c02b8e5104a21fa42738daf0342089a273c0a108f2391c05544798c4a18ac13a82792a4238fa0f5c0131026015c72882510fd207ac6e887b51b5e020c2738e2d014609d462b84791c7d139e0f58dd1037e3a7427381b31c0e003c70a47b584b603b43da829505a11ed6315862529fa38fc02b8e510026204c3fb8e87060a55fc13a87b5011e385407e811b02aa281471647b58d221a0c271970283d7004c40980571ca209443fb80490f6a38fc0f58e2d02aa200c01c808d25d203e471c8e87060a046a71cc6910d060a5471c480380ae3944009881304a21ed40f58e2d0fd236bc4018275295a391e2c98eaa9007039cb7c47b58092096c00987e90c4a18ac01e960f042e53f417e82751b5e5524b1c814d1c2a344470341eb8026204c02b8e511c7e07ac6d7847988f23a1c13e957e88f336bc009881300ae394412887e9032a385475585932d4507ae0d08e4703d63a1a128cea70c4a18ac07080d501b6037c7308dd11b5e38b40d094fd1c8e3a1c71f81eb84ea55fa009c01300af094497f4013a58a39440098e07029a015c022803303d639847278ead039206f470a8e2d032a089e2168e8683d7004c2738e068027004c0f58e608027004c06680d901a6392a009ce510486089c74e80131ca2011401986250c4e11e43ed84912ce511e634981591d525944205940f0705089e0f584211cc107ae12d81650712004e728871b0d1611e41a38e9d0f6a004c0aa81591c5a)))) (q (q (ReplayFast.packedGroup 6 0x272209dc13b09e25d72113c0e90a31086e24f987e82f30fcc1f38b00826f4a942a9855b0e59045e35495ba81871eec3df8bcc813f2dfc2ee8b7a801b12bc0bc400b801a027c0f0960b252a002a009c7e90fee35bc052400b8016004c00684a903c2585496b809f8016004c93284e709521a44341809f02f213a204fc137033603b4005822700264994254800d007e1c9c39480c3013e012404692e9056e045a061c1370336002c0099265001a030c6ee952d036636e2061c0ed2c6604dc0cd80ed0c561894a7e800b044e004c254800d007e086c9828299018606cc6fc800b002603b401f84a9056f059c12e807e818700340aa800b0026489429c84a91b8e36fc6ea8dc31b7a09249348dd3008e12540614299801a04c414c421b801a012c10d82998aca335210dc00d1b7a06cc6fc413781da18ac31294fd0016089c00984a924ca00fc3948715065604dc10d89b9260a012c026804f05320adc7048dbd1bfa380c278830512d50ade006800b0026499427384c7244a14e402c87fb0ffe06e440a885b1bae370c6e28dcb2afe0f1c2f44299801a37540dc8e0a845b1254997421b984a003209bc00b0026499407684a9001a00fc6f3813700964c1410d4137801a002c00992651bce376c09b821b884e378a09bc00d0016004c93289b9037236e2061c0fd2a7d02ee12f933c8027002c25580bb044e004c8a240bb801612ac34186250c5211b434884e90c4e02ec28786648177002c25586830c4a18a4236869109d205e472b800c815715cc3f0401380fa019c009409f81be590a009c03f0e4e189434186290e2a1154236856330a2049c974400d8026002c04f8dc10176089c6d280310c4a18a4253846d098e115429c8e3501d2012439386270e2a05e471180d9018602ac7198563001a3834b1c87eb0fde216cb358e29254638bc02381371c3e091c2bc8e2503fb097c9484137863e57ca055c227094e05e40618da51c460364312862908da131c22a853924ca4a546ef8e2502ae02ac3f587f902460bf4af9960c8187189431582751416399a05dc4ab04a1027e005809f0c2212a4942926509ce4894348868309d218342d886cb2a5a1c6c34587ad056e0a646ec409f8016189431484ab08da163c25586910e4e189434186290e2a11542368563033a13a2009c00b0c4a18a4061809f2d66002c05d81370f321c9c38a85630c4e4a8c009860d03f904de2c9800a813f189c9518e2f09e213d47188e370c4a18a4253846d098e089c6d2813b0fd61fe422a85390e4e1c5404f8ddf0ac6069c02c966f1bf5027e1138da5019e00c42538455007e49947198497013e37ec3ef823f2289027e09681270256207c05d86250c56012c8c6809f2aae4b5410d832f1c3e05e49188e231c42091c157822c8187002c31380c3026e4a8c71741378016189431483c1094e089c22a846d098e04dc6d8853901761c9c38a848b1c12012c20685e6891704ec3f587f9038a016470b81911bdd0f0600586272546002c05d86910c4a18a4255846d0d261ca431587150f32505c2458def1416064c0d092471c8249cc74583b1078104de31392a28187002c09b80c30a091e660ce848a8bcf18442b14121829a5fda061c4ab0186033c0698799044e05e46d340c38c4a18a4255846d098e030c3f5813b0f69030e3fc86290c4a5acc29c80bb0d261a0c31587a301860014041808b0f32089c6d18191032a368415392950242282c6f040c38bce189431484ab08da131c06187f30fd202943dac58f0f33189431484ab08da36cc34886930e5218943158715282e064c92381a1033a282c3cc47a38c4a18a4255846d0d221a4c394862b0e2a05e424594170326491c0d0819d29fa1e661d8832b1d1e37c41e08e428bcf189431484ab08da48c42c98e53055e398c12e86910d0613a4075941705a105e6312862702f1164e3128629095611b42c7c50f1ab115e624b8f088a0b189431386291c62129c113846d1b4a131c04180cf014a1f9c3f880c3246238841578e2302f31bdc9ca4137826e38d409b800b017613fc24586910d261ca4312862b0e2a064c92381a1033a0ec474b8df509ce505ca9186250c56086c1e08e44826f1a4405d84ff092a002c34987290c4a18ac0bc81370916064c92381a1033a0ec47098ddd09ce505c25584552a4a086c70783c1860a2d945c783c11481139e39386250c521c54238846d0952158a245c6910c4a1a0c31484e908e211b40348d8d081b049c6bf41379c1a04dc06a8da50106133cbae80a4826f13fc06a8041007e189434186290e2a065c09b819b1bbe37ec3cc814d01f610344e3861b0952489423685390b7602d4a9f823f00fd10360cd87931c5105e605d81790e4e18a431284c708e21c5423684a90ac601a401f840d231a049c6bf8e28881b1c9c34881770bae1a4c39486830e2a0ed41d88799081a313c0bf8d00881b177c622812d077e2e220bcc69102ee13fc24a80d50d261ca434187150a0a223c45e81cb02f20ed41d88799081a0eec6189417078e2962206c5e702fe313a0bcc0d5011614140e6888f0fd202940e288bd11221fe40bb80bb09fe1a4c3948179081a0ec474d8e031d063a4c20890810c0a55d46f3440d8d221c9c31286830c521c542068da509d211c4212c19f0ac510360d08e332102068c6ef41798d221894341862924ca) (q (ReplayFast.packedGroup 6 0x1c5cc154349802a0f2c6db943105d61e24080812d12d24d9c4b585630e5a095c1a4914e91cb1b8411b44df802a12b4472421180fa137cb34821108e519b63bd866c94b31b4c816422d808e08b2521c77f246d004e06b801294470ee46cb488d8f76223250bc5ed27b1283e1df92e4941b0fec8fb45af8e5616ba4ffc3fb24d900d601a8d6893f71aa4bbc43f98e760fe24fbc75b2bb111ee3bf847a92231cec488499b8d56266a24fc265093d0c1e1de830693e71a34663444f8dae113a2a7c73f0a9d20f6354883c90ff1aa443f49f18be2519a1fac3f5258527be35496e693db040493a411b829a046a4f3c76b2a8d278e17a978a93bb0404bd149cf8202511a325c1010c95272e08095ac864b0404192432b82020caa193c101064d1d46080875093930404aa647138e261c5438b87110ab605aa4e2c7812d0927063bf963e93730fecc0549b78d6e62b24d8c77f291926ae39d9804933b1dfca4a499b876e56fa4cac10124e52646170988093031decbba497b880e612a4bbc6a52b8925d634890e0861f145418749738202571a4b8c015096209749a8411b81f6046a327c96d0c9e4eda4b6c1012cb908b606f822c92d30054b2483cb020204b40c2925904124c2a4b0c5210af6526444388a092bb0da41b081112d1925668898fd9038a43124a7c1b31ec1253638887170b35252677f915d0996456a35dc6bb296d251677084cf2169250e0df81bb1ec5250625584690ccd0ca60808328927b1614a2f48d785d2235a27dc0c10d9e13f427d867d0dce51b249cc01516dd235e3b994be900310f424984588fbf095c396967f2a9a18ec33596730dba4b42321c077278113de32188d709ed15e6ac184e50c7a0a92286d2131f9213c490a42b185620abc8cc42ad9f4e3e641568fc8897f34cc0f28b1c87831d041de8265093e4e1c20c9334863f09941dc97b885cf0404177832a83b74c6492e926a80e300546c0406f802a340a035d60906c900fe00a804b26d500f639d85dd255a5b2a01dc027097e1434c284039802a04b408083272b3e1cac22f40198d021a3c1544015802a01bc4ae4015807a00643e2801500d600e43ef803f28861b7c00c877b13de1874353803b0eda1eb42f5860313c64e744e0403b80761f7a035c06b128601be3e2801880d700643e387c500d60632036c40b211501ae01e83ef00321f1416083c7007200ec3b68c6f138247dc4f1403b8076102c01c801526ea1c7c0ed403d80321f1401d899a807300e41e089f280770054080938a80330054080803b007a4e241e0899d00320c7c00a40198f020f0450b80190f92283200cc3c100d626c400c89450d6200e4511876d12c2265463789e7292a271200cc01505d20b9c1e0803914461db400c803f00de01c4a21806d141a1b7cc439375068a199c2439336863f285c08081db0af21cac40089ce80d70f0401c8a2300da283436f8339002a0c7c1eb806a80db0f040364015802a1f7e1e087df090628323efc3c10f8e01b22b2c1bf03a24162036c7c9142d005e1819118802b0f0400a897b0f8a25da00ac3c1007227cc037806d071615943e2895d078a01c400a89ef0cce24e449e87df1216497427088f9133500564ae806d002a005c01e803f00de1acc32a863f046e27dc3888719271a25044c849398f8a25741e2806f00e218b449c866712861ae449e890b24ba13849bb899a927b50749bc860313563cfc4f1456580de01b41c583c1002a005c01e803f12c224f44f886b30caa18fc11b89fb0e221c649c6856512830d94c438142927b0f0450b837700de01b41c58961127a2674270885305c21e044a0988713b92506462873706ee0f0401d803f0eb2200c3bc851d0b4215844e7493d8782258449c89450d724dda49cc03d04ea0b040fd806b22c524d61338a0e925f1d04a544927844a1d2245cc50118710f061e0806d007a01bcc06923b071601ac45c895912ba253449383770d560f0c0fd916d22c60f542109817129d22e691d806b00de01b4c06838b078200ec49789ef12e624f41bb82c11172404c8d187c90a9227b428389ca925f603449789770e6624d43e48974926b603401c898123da25c4bf9850726f21c444b6974912d124be3a0923b2702250c49787c9128124be91d8039129247b449c97f30a0e4de438889352e9224ba01cc7bf136e0f044dc980d247601ac4ae897713de250c16081fb007126e63df87c1031a4de44d545058d5614124cac61d0c3e27c432a89fa807300f401f916900723c04268916a931b133c8dd496b820249624b3c54922d524b62ee873b0d5a4ab4465492b8a3e5f62478d47526da4912090c0430241237e36b951e917b1f040c648b9807200f401f916f1e2609e48cf485b88a607ec8bd481f80864fd2401c61d26b1200601d803f0acd1fce35694028fe307340e2906a8fdf3e340e48f4c863f0c7cb3347e1a2360c1489c47df8fbe25dc1b689908fbf0dcc1bb89668f6b1c4438e85668f474344a75905e8f33580c2e24665a2b6457c80545e98c1613922f3c3772039164e79884d1243515e64ca853d133915964c683c11329141630e88df104a4e7a273c73f27c1127ea5d83bd3035122e3b9810105d211da22ac5e111e1109e2299244881b5dacc02890b29610f063a2979c863f040417497e6856f0134025872b0e3a0da214cc9c30f7e) (ReplayFast.packedGroup 6 0x5c47eac1e9125201fa78fc12d1e1a1cac19486e31c6a3c24258866b041a18dc334949d07ae1c9c391856d125234447ea81a71e3e02427eaccf71e3f1b8478f4f7f812233dc0d346858d0a1a542744f79858e28da7a0d08b0f5e198434096c09e7f040471a92770cd13c36786856d07ae1b8c79cc7c727753c7e3718ea69e1b04b43718f0d06453c4e21693ae9e1f3f8c7ff81b91e793c3609681011e17552c2b34f098dc604b4a2c85610e56552c1944e9d82aa3a72782cf391fe206e47ef4f0180ee018c05695fd041a344277fc0ad10093b8e09694590ac21cacaa5832a9dc319a4382807e9d833dcc759c1b920a13ab62b9944c9d4701347514eab80823d6a06cc0d301b23b0a754c0230171111e5f38487088e159a055c04301553a9e8f487bb27753a8e402802f03da0caa74fc1c103723fba74ec159029a419a74dc14f02ba3faa74bc1b9037e3f9a494c2cb058e24a221dd68108753a3e395949c9d1706ec7a04e8782020c4c3964e8385225c0a6ebc2f11bad378e3af8de29ceb0be42d74e73896e5b3a738cf7f219e071482e4e6da09643440dc8f6c9cd739ac0e581b5038e3d32735c7a3036606c47ab47f18fde1fc40d881b71ec51fbe73587f10fdd39ae7b2904303a64372733cee309e23b02731d45b014539860cf879a867708942fd847d0675397e2909405251d396e0bf931924ba514c91c4e578202189c3b895aa9cab05bc079893890fb189435f869a90931a64347860323950cee06086db10fa0cec424867d1cd9394e38c872b0abd047e0ab8303023d392e31e87fd2ac11fc60d987f09c933d9c86581b92089373e014802304e520a60fd939f1052537a55bd17523a20c0c81c4a9b804a2a6a55ac131273606c40dc8f769567455c2688efc907320e4343969c9563039c03f4aaf8c7a56da552c04b009a0d7a54dc02305f52986026825300fd09de13b8a609503148428f8a8a8e7f1cfc3a18bbc919f24bc467924494c345cc13c8f1e942f11f450b44bf97422a5c25f8c5c94a3087ca4b4a33a0aa06e47bc433d8982130c017421785da085a15dc2bb156e1efc55942bb94660cf47258a5105762aba528ca6114a20cf43b28225154a2a6c54096b51c952a96302833c91f7089436a840104ce0b8c9de88fa951f032c064802500ea08d2530cab3151e298447c8dce951f2acc519833d0f921f145588ab50a0e47b43028a8f154a392454d4e518a4210aa725c60315490cf6559833d14c23944528853d151e1f243e28e4a9ca32acc3b693311b9d0cf619e8a5111bb1024ab2433d950228cc1f58ab306e6507455782250eae243c55895c115361d2409a833d11b9373e3e48ab08577373c55a86e10576406c54d4dcfa83a422c54085eb0c0a0f8425c8a9b0a42373c52881350ece28cc0608af912c205dc0bf847514c254cc1ea958c9b9f50743028a9b0a422a048458409146610ac5304a47b0e2211215dca811466030436d8521097217d452388b7116a22ec41a888726b6203c27e847508fa2abc3b486e10ca6087c6e78a51080204d43b382bb0569373e370842b298a2982523c521150212e42fa85cb02ee05fc53094e30a422a0425c85f50b9605fc5308177146603043c5856b14a204d43b3896108ea11f45579533004a00a413780cb0292503c6dd8a471b9e3902727c26707fa0e62725cab10a0e2ad2724ca810a3a10aa723c51f08553916396855f089a002a721d5b1116d39061f682df0efe148409a88f3108a533a1e0c2e1078138fe76c81b91d8938e60608d169c6f1e6c3ce871929d138d612c825f065138ce17088029c6361bc2b14e2faa0e2ee43a18d2e9c5b12ac221846e9c57096c12b813888db11ac236874b0ac538a637380e10a153896132987510aa0e622e2c5f70b89388e1748324943b287445ec7bf117938861fe94ec9c3f09541924e179cea247270ac70d072d1b4636893b09c1f1674706c6810f59382e12697589c131e0c36e86b50d35288e04880b884270f2cb24826b05d6529435f8213032e0aa24c8c7332b421de241dc74103f6288c1838991083e5f9441d4e078efe5f8a701c0ef0a3137f625385189bf7622c30a4df984ae0e026fbc4c32d3937be28b94229bdb11f47ea4de78f8e0632487c3ed058e243a6f1c5fd026a4c0c2fe92669b6f0f141dd8b62823755fc18288150ff6046a00ac0151b6d378600a922a9bbf0054a7240bd802a02f242cc01510b1377600a9756990b00546424ddb802a54c22ecc0150bb1376600a96769baf0054bc44dd5802a5d6a6e9c0152f59374600a96da9b9700549374dc7802a59e20c5c01503152ff600a8bfc9b8b00549834657802a195a6e1c015291d370600a934e900b00544024dbf802a4c126dec0152c0136e600a95d49b630054ace4daf802a50ba6d2c0152859368e00a92f29b430054a484d97802a4eca22fc01508bd363600a93b49b0300549194d7f802a4bb26b7c015245d35a600a92ee9a2300549854d03802a49f2017c015005d01fe00a807e8157054c055498d9a0626348df84cb23792636268898c9a073c3c78684c91e153356a058a72998f132c7734c57960a0b04538427b93d6277c4e3940b13f909de13d82771e09100e36f841283b3076420183fd17b9311604e84c498631c9cc34800a984b1ce495b4b6f8f0a5fd219ec84d067925a6393871d0e46))) (q (ReplayFast.packedGroup 6 0x1b8c803965b20ae00ac3a596271cb93e0e29b802701953d66373898c9e3f3e0c78f81b303623d62820ceeb034d401e0d3952d1c93401c7244ec1858e0ae2724c94f1c923b02803c6e71b7939267248ab49f0f45f480390409c9306cc0d886e71eb936f67248ab5956a06cc0d88f50956b3dec0e29058929f41947c381c521ad0ac68298ab5129e4e6a156c2b1055a36f48db4423884610d48ce504598624112834d06903a23e2a76ec4cf1db9251e04780b8883f44cc20f8946a1670d3499195f713e542ae5f3846928494226329953303e649da10bc327042e0c8a6dec2b3230118ee4028326860b0414c264301a0220c141809162851318ec144820b1b7a25d2023c043008d421e25496d8a0df01f4837508180d201942de507b80ee01cc2de5071896219a4837c0790b79414e55a905291cb59b47f3429783da2392142c2970509415e0b39056a0cf0974558505d868a5ab2158c2b105593e968e08fa503a6421a82bc7850286517c3b69592a0a358ac4e596aca09b1a1ca3450298d02600a765cd11205124a64948eca8537128c246428985120a6a822d55f09c940b61b68bf6883f10c420f91ce9ef30b2c7bc46758e9619d2814c74b0cea00ba80fd6832d02063a808d16523360c0c80a4e6fa1ce39bc7d2500185960b1c5134337a11a470c19b918485170a741454fff8d0e5d9a7fdc7410c5e61144644f9da34a437c0e68f9c824304847fd8fff05fe40025fad01117ea40a41819172a00f0c0c8f14295834e0a540d44e3d9c7a401a00bcffd002e44aa808cbf506020bfc8084e3da27e0c0c88f4bf5a2e2407c18291c4851f38f412a828f17ea1cb27b7c0251edd3aae2589320808f011c7555017892a12648594ecb9d963f840a88ffe8027004c771500ba25e41640e88f7a9fe3156c2a983409fdf13147f3c0272e253f7e1d3872c85f707cc1a882fa9e773f8480181d11e7530c638a8c309fb33f648e790ab066a46527eccfd921260cc483d4fd986660cdc8c44fd586660cdc8c54e6d86660cdc89247a39cda1e8a7bfd7031d0651027b7c029031d3d9629585272ff93d3e1658a4c9e7f01d4321866b0ed21b84329874b088d3c7e7b781b920993c360e08f4a9e1719a433082592f3d39ae27a91da8f471e8c7358f6503a2410a784c33120ad3c160d881bb037a441a494c15512513c060b9968e9dff02cc03f4efd84ba3b8276dccf7005d2a6e54d818e9daf061401747e1809a093c03f47db9dfa41b4182908c82431f8418083032239004e019812100260c0c84b8f531db60dac0209360802704840198ed71e9e41c4267804100261f6a77ec301060641ba77acfab03763d4a775c29505a5172629085c89db33b1476c81c51dd53a9e7538f049dc700ccb1a4ecb82ae05540a6905a9c7f38fc77a4ec389321162558c04915613a9e75381b303623cda753cfe1038a3cea736ce6b1cda06fc0dd8f4a9d2f1f243e38a1a9d1742240e290ea9cdf0714843463584aa096c19140cf8c6a3dec0678ef4967b2cf473780db01aa3b0a737cefd019e3e1a59ec0d701be034476549c5840a0ca24a3d1a1083646d2494c15b029e3f8a391ce971d163cda35dc25504b60ca2161c4a7058518d606b80d11d891376809901708363ff218ac0f12ae10c363b389c4856f079c0f4807e812b1b8c04a830d0ada097ca25816f0c6a04b40f48315079a2cf42b084ab01763b8420882b6862b0254186825f0dc615b459e8ee2861b025435d831507b61b8c09687230c6a149438e825f02020c34258956302e615441c4863f0d0224a48458447068a194a186c3cd025a1c8c294825f0ac2186c25584dd0cd639bc186472384be504492185608d7718d429585290e561c8c3718095020204b46188ee30656558ca088637041a1aec4a346358dc6025412f8101025a30c4a2c956302e61aec1c489cb12510256080812d18621b8c31a83db012a1c8c39585290a5638d4194954b0ac212c433586690c6e08344a38b3d89621b8c2dd81e91dc224a24a3c9290e0a1b847bf802e812b04b437181010ace552c19482e9128e619403382ed1c6218d41ed83b526ce02544948ea71bbe1f243e38b3d1aea32445068d14967b2c4c5928b2f28162cf24a3c12d0202159c3718e310cd2552c19482ed05d218d4c3289471d4f111ca9949478dc60f6c50e49298dc6287231ac12d08770404a4e83230e563c2a185c2cb058e28c2161c0ef08750256784825f0dc60c2c31a84b12ac605cc2a894431faa0c2c31a85510dc63c24ab1944302e612c4a08825f0ada0afc096810105860c541c489290c7e01fc34496751a2202b40d3809501ee182ca0e8ea685870c2c31a85510dc63c24ab1944302e612c4395825f0ada04b419581af1e023b8403f8eff128e0b0c4b14eff8f761f0c50f46359e12097c09686e30ac23b8c1eb863502de24a40f4933c8c6b04b42b086e31e1212acafe86351dc639bc1e6825f24860c2c186c12d0ac2149c29287270e3a1c8c08086170c3637f407781a70c121b84a6e430b9e12097c185816f1e1a0ba41c4430b9e12097c15f86e328b2558ca0881731e1a0c2c186834d025a04042b381af08c63bfa786c6e3025a51642588f3f0ada04042b3954b06560f5c7534eff8e3e3c340318efe9e1b12ac99e96812ed2352c05c4f099e1a1caca4e83d7025a38d478484b11e3e) (q (ReplayFast.packedGroup 6 0x4e63cd879d0e223832003c013283a1b8c1b38007002604e4371887d0c3104e6003819d0549001e009941d0dc60d9c3718013283a18e4152855b0ab205b4009941d0dc61844730819f032207a42dc93a51d56504453086bd02721a043d6876d0676001c4c682770f8e29d2003c13914da140c14383c704ee001a31cc4b10c8618e235ec4b12d821982113c4ad044d0a3e147922085ff313c1db8b8e854b0bfc35e82a50dc65dda17fc2a50d7a0bfc0b3804b02865994011970312e20a5235ec6e30d7a0a9437187b310fb12b470147b38026186417f945f0eda004cb6987ad054a507401186e301d6068405c8eab1a9510ee258928885ff10ec2568013054a0bfc43e941d0dc60d9c28c443b8026186417fc7b300260bfca0e86e328210bfe009941d0dc641c437182a505fe05c42dc900685ff0a9430881930342004ca0e86e32a5a41c4755843b262e0bfc7d2842d137118fe105863e85f73c4c17d487d81de1862152c2a50f671b8c35ec013283a0d9a31cc5190c31137625693d4854b1b8c15284ad002650743218518854b004c30c86e30026507483886390026507415286110dc64c5c04a81ad2cca1bd4755941102720bfc5fa8fa50f8e3d3a17fc4dd0dce0bfc3e48b8c854b0a9431cc5b9002650743719288854b004ca0e86e324a2004c618941d0dc63aac330874b20ae0654308801329e21b8c1528f39090e39bc76c84cf2081107e20f87b0854b0f4435f82a50d1e1eb43d985e98eda102a281cbe90f862faa26ec5012081107e3d9871f2985036668784b91ad9033e06c80ce874b1844ab543a3896e00f217dcfbb275d0a3e27a8fd684a74deca804017ac3201fa009c28f0026065c00b801302da0bec2de924d04a50bee2ac85e8802f0a3c0098197002605b4b5b828f2802180c37182fb0c4a584c00b42fb8026156c2ac86e30c160bec3b487a909624a24a08860d1e16107c19dcf5920810bee00985530ab61564371828f020e59bc3c2872d033218342dc812d1e821eac1d38fe706760becb138ff1266e4a2466a42d5899e132477d4287993e32ec662940b19a5004e009952d0dc60a3c30680132cde0e8c837907b2d72066c14380b705aa335217fc2ff20210a1e37183a320e21da4370908b20de52f4301907b051e004c0478785128e0e94143887d098a27cc7f7802d08124a7a1d2c3a32d720a3c009819b0c1a59bc66a43a38dc60a3c258860d002659bc1d183670ed2066c05b80b5012a182c2dd90b32ac63bf466a43a398621b8c14784b10026023c3c283a32e064a24143928b21161b843b4887d0e96173c4ba8f7f074e557a1d1c6e3051e12c43068013011e59bc1d180b90336190c8458f3f20ba33521d1c6e30962183414780132cde066c05985bb1dc2097c66a42d9900a0caa009c013051e1b8c1b3860d211606bc1d0860b06ce1da437086270f0a139416c8be7002d0b6627286bd0c725e3ca6e425389521392009c28f0dc6094c3018fe72c4e004c930801789623972009c60d051e094c3018fe72c4e1b8c305966f0f0a004c3d487ab07464204837907b2e3e12c412894bd2d720b6400b8101070e17344e583a50f921f1ca6a82899aba04d46154017835e3f9c1ef8289074a005c3e492ba874b1f243e38437131a336a1d1c7ab0f52180c30681af0f0a1b8c2dc809518620f7c1d18e5c80271b8c8459071051e5004129860d012a16e429c908b051e180c7f396270dc6182cb378b3d008e3c0433492891d5624a411f841f20821b9c28184dd0026402a1d1c74b0d7e5372129c60d0dc60a3c0c281af03020e841d183a521160a6c25886691cba41c4755806704a607d47654e498f523f7a66ad3af157a10b47d34abd886a10bc3a74a7595422af4543940b155529b653a8a6d19aa29c22e6c5cd2e3538f6b2785368677044c19d4a9b81b6038406a8ec48677025454d430188020cea147c6e3051e1834305830102da55d425883670b7a42ac272952d200e3922221c4430a6d2efe2ac8bbe913755d43d14367896241c4334825906cd005e00b86e71c790c067ae952d0c16183414786e3016e02d4180906f11363924b2d816709625a0a180c1a90dc657d404a83011dd639227aec60d034d3aa627286c124c213a425d846e8cdb1cec3364301aaea517ca718ea885ff0c0480982ff201d036606e80d89d533aa40d44eb38d8a0a9a754c1a7016e0f7a4a7c68130f10a3e14790590c1641ec30681a9035605b4aba8ea90b7a54b42548f1f0562414c4a74ea9b01a48ec754812e929f253c7ae81b31d653d767b981b11eb94166147860d035255d40d5952d0ab2182c98b82b11e3e414c4a7842f1371414e26490418f8e1f2466d500781da3bf27ddc42f1f4f10a48954e8b8f561a6a4dcd09f1f76071487d466b8a4226e2243ce8b1f4d0a3e371900702da121c14795670b790a3e24390070f0a1b8c2ac855b0aa616e4096928b25121da4147944105a5121e80395750c1a1b8c305866b24c212c4a5e8e5d00ea121c01380c71c9119ae803816d0dc612c42de855b0aa60254829866b00ea0322335c7850cd219ac84586e124ee4104a19839f250621f41ef50538c1a182c80395751c9141063c2908b0ed249dc329839f0ca20bea803c6e3200e183482050078c16401c306907b20de1b8c0d3952d09623b840b38e48a00f182c30685b91862) (ReplayFast.packedGroup 6 0x1ef47894fd59faa08d283bc68926f93f5632d823c8667166c10d855e86630cdc199833120ed136e26d84408c733f5431c9096a05b41545a54ecf806600c47674e9d8a4a166a53aca751d390a7e1bb8bdc851b0a3414f869a9ef33de40c64fe18e221c5c2cc4fd3a23e448c5ce4f8d959a0ddc574428f9f1a0a3a72ed1291cba40b25abcb5717613e3627784f31fa53a7674e8f8d02a63f828aac2c1154d3c26784905a8d8750ec3615149aa9e34e28a1c5b1263d40068009760a2470dcc5a9504da246107421991b88d8709ac3619029209a1a6a89bc5270ac544ce904857321492d565aa8373174d44a672e8b8c86bf1db41af836303e63e7a7f2c1591fc9448e8e984212349447e1b6837717fd44761b6837718110a0e0fd86ab050543863b286d521c12e6664983e516912a96033806507162a925accb9914c614f45ac4b57972a2dac29e8b56a23309943c0973aa1bf0a6c86f4ed586063b5288bc56f0aea4282889c7bf1955441e45e97291aed340e1b483632c52340a881c2c1153943ee1858b2ca1d746442179128a1cf187c36a8e06a1a7434c5ab8373176141ae3af906aa1c308941f582df06da5a6286fd2b5091d43763e3968aa1b71f0466b427f8582098c13f50d98a1e1adc27450d386ee434a835c76120d5435e63887c918e543563e48c929a37300c68d853d1a8d434e5d8836d1829433e3e08d76a19b1efc61d50bd84ca099c51a50b58f922b22786c75f07d23c34be850b38f922f3a786cf0d123942c62f98a32a1571f04646509d9aba545c6905081a9b201ba83ec2e90651416682c8cdea0e72d2c5a187bd168d3b0613383e51d8141c6650853d17c941ae3aa8c08a0d31f146bb506585665262831c7bf192141663df8cdaa0af1e0417087432a2941563df8b469c9f1efc68a43fd87fa393a829c7bb0f8a345a6a9cd531ab9413e4c08854a08f47fc8fe85712139410e3df8cb8a06f08cc4f950279a261ef468a50138a3a38ca808c4451889402e2b8856f217935f629085ed1afa4bda48cc767044a0fac48c87489fbf3f7c2e5500789724b249474ff1adaa0da27f7c4b50e993c3628e8f0c89ef11f427b4fe385c21cdc7efc78129093f7697588e087eb0fd421989349c8b1c6c7224fcb8f0e149c72b4fbb8a3a556a765cecb0df13c363a18f0c9f4f0db416f83eb2dd9343e1fe8d0f11ed393ebe8924b1c9d3e9621990d29ebb09bc17b81f49e7f3cfc7ae91549f273d7c86881d520853e3653a8e9d20112b7e1f783e707da2b7a6dccdb90bad173608a85cc9c8b1c5439487271c893dd60bc8f749f0b197c32e807e9ea33d447c291509f13129ca144f859ea243640e58f889eff06fc0e590da9e7f3d7479f4f759f96441c0e290b09ee7158425394569ee32f9c941964c9ed312ac5304f6182a605640af8fe29e6b0ba419341039e6a040a7aecf5d1e0a41540e1904a9ebf07240e7905e9ebb06d40d890b09eb706cc0d88f549eb3080c0fa4f519ea2440c0d98fc69ea306d40df8f749e933a7c7a44e6f9f9642c40dc91548443041c01741338266088235fce6f20d25ed231fc6bf0c7d04ce09985410a8a409a7a7d037241d3d06014812e9e7f43740e3906a919b3e4c83981b922450226c368a54810f022404388cc9e730404ad54f35837606fc7af4c0d981a14f46af4f3381de251a797c1970ac13c5625384a108953c4e9cc8d9c9e1b0b841db97ba9c671e047194f0b876e0ee45274efd825e360254aca950772316a77dd4d928193bae0778a229dc312e49e3985e9db73e340e8906a907f20fca6d4c29831a323c1118c28938b0bb44e24ecb8dba58726d9c00b09a213246d94ec58dbe5a6a755c1730fa13aa68649773222d3a6e7b78fe7021a3b6a73ad0471ed206e48664e6f9cde06ec0dc8fc89cdf42bc0df8f60907f214c41f97329cbb0dcc1bb8b509c97367464a8223185d388639b8735173d3836265813a9c130b34167807e9c0736f42198437272d374e343868d0df1103639d85dd07ce10326e1c3e5310923ee06088fa9a1f492c7104a338dae1ac41329589072a4d2438193ca8d7b0a54b9740d7a2861af486481b91fb9034606b80d11d9110f621e849309011fc63f88f8520c6071486a47f18fe23dc40dc904e8fe306cc0d88f5a8fdf1fc43f78a33037a3c322f7d28d07ae0cb2058c5ef09c900ee058803a92bb1cac4ae413b892a04ea642c3d71909217e42f914894b31dfc52c4287a6820a1a3f8c1770fe133561788e74986317d4b0d4bf581e2572a59ec7632d692ace120953493ff17d44ff46758a5219d253ac1551d3529b612c8e4a9383189c70449b9848246a214bc4bb30010936126829690974f5c42542158a5208524a4c6db1381117e395845e8af31afc2bc44f78da613da09dc0db02751d361f5874c90fb1b146e947b38d32370a2b2d7230aca3d440dd8f7a8d7b06f40e08f6082f30fbc0bc46438e225f5231cc333066241f22f7d26109523aa4bd04503809e00bc688843f0acd0cf619e92271e6a132c90f443bad9210ec2f985ef19e510ee67f85f91a8d0b5616a894886cf3c5426784d123a90cf619e8f2f09923cca19ec4cf09a2487216ac2d515650ceead38412854b0b1c1658a2e802f03dc00b4287a78a08f4176832484ef0cf4b4e40138d3e1a9415d40078dc6004ca0e843b000e1b8c009941d20e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57bc45e8ac8974b41cc3d7818d07ce2e9445e8bca974b1efcafd8ac48f5f22f4647411f800e0634839861d023e2f6c3b687af0f5a0f842f58ba518e2299457d899d18952e963c090bd174a330467e830b165a2ebc55384b50db614125d2d46f217a05fc91c924910aa14844158a9d174a57ac59150739ac631ec15d8d4d02fe17c41f382650a42492425b8cc8823f001c30e873320e62e945d7811f16e141ce399861d000e43ecbd380070f4241cc2568a9ca1f731c42568c64a1b70d041c146918d222f6a844c8bd19b1420600390b4a0e72a9c0038aac968b41cc3dd8b450f862d22576c3f315d915c62b9857123c141462fa85f71a2d3cfe69d8c8f007a2f2a757c4b122d9223e1f18eae8d07020c21d43618e320d822c7cf3f0d06163a006c47d0019144e289888f0bee144a823cc171aea14f463a4f938202597a7afc3cf25e20c9a6d4c6b91b513d26b8291212dbe0c9279cc7c519552d3e1e28b4e9e0b1f14693466d85be0f143364eeb8c3a1d042564ed7878e2442539c6af0d5a29ca519c3bd14652bd65728af5165d3afe61e8c9f08562c2a75dc3cd139d1b9e1dd83c516e114be96684a10b024b7429742b9818220d444394350dce0ae275cc1811dad19f63ad94cc807b05fc39d82e1077e1e5401e890b0cfa52aa185c30b22aa43ea04cc0990d353ade6198c3b0b4a30d275ac7c919553ac63df8c729c0f099ca59870b1c0d3abe1dd976c9d372fdc686822516253a4e823911722653a2e292979897772eec5cf44f78ec613da6d3c5ff1939122629685150ee657442cc8489027a369a345c5fd0d153a1e3dd9068911f17fc447417586ca05d453046ff82fe1bfa73dd1150eee43d2000c0011d151bae00086ea8ddb00043764e77800244e2062c00101890a36000828c86b700041ad4e5f80023a1a724c0011dd539160008f389c83000474d4e2180025a1a142c001050938760009050851700041454a238002288a46bc00111ad1f7e00087de9c370004aa24b6f80022dba09bc001026d122e000848a90b3000442c4477800211da70cc00129b933de0008cf69c27000493d4df5800246b2325c0010c9502460008090870f00041c34df3800259fa1a0c001068105ae000816a8ddf00043774df1800252fa6f0c0012b2536e600094c092e700044b949cb8002272a6dac0012abd36ce00094f682130004084458d800216322bec0010af936a6000927e8d37000434d472d80021cb26d3c65b1b89356613393e29a37346c62f4ceb88fa30c2651c761291253bc5894c3783b631725e3c7310e7634fa4d8c9b10f292f166c8847d1ab92d563b486e1211128068a4818c91234b4c448430d8e1a0c324fbc1bf211d25867d58f97066a3d5a4aec0010f0a3922448cd610be235e2447c5fd19d5212e3df8d748e530fb44fb47278f9235d2390cea32c951c6e7a4900c8e2b0b4cb248efa8d270fb4927469186e606322c7cf3f0b1e3e4c782904a8d1717fc679468383863e4a327cd9d2e023502315d0db246910ee24c843a8c5344745aa46279b724c92312c6f72101163e0db8f5e884710dc21144db8e3a2572049c09309b513563988e20895b1d9c720445f8bda2582186c76309a90bbe252864e8157125c0554251895a212a10ac02d0429047e1fb830c802b0bbc22f400d8bda397a005c249023d00068a282510e423914000858f1bc2356400586250c4e1c5433097f30c520034315819f0322005434885411c363a4c11c83bb0bba30da315c0010e42391438a86270c4a1984bf98629001a37cc315400d801613446d9800d252a369c2198da88c57163c65587c5195918a63908e450002163c6ac8de10e2a189c31286612fe6002c34987290d0606740c981a11be6005434884c90c52003494a8bc7178a0c9c12c82a322e518a66ac8193033a189c312866100161a2c39486830c5618a48b88eb51be23864b2a80fd0ad64d8c2478eaf0ade3ae494994fd0eee2654b128e768d2330cc6568ca3077605fc709400184a2000221dc4cb01b65a949aa850a8003002c75d849b1ab21894313866108761b8c75b86911b6a132c06d850b1122223c43287e900011a4631386250cc2002c75d849b1ab21a2c39486830c5618a40ce81931bea38742a380fd289a4d8c2b5848f1d6215bc75f92931cf653f44ca96248b1f002c226858f1401161e3db8cac84a3356430884b104a1000600096a51bea02140c88e1c8877189c31286611ab21c6c34887270c1e395499885d11d7e161c21d8e7b9d761ddc73d4d599ab21894313930d25f219826acc61b1ab2003497c517588221afa18bc25f062d436e3dd90da9777114c5dd4df3801615042a48df2a2e753e4a8d951ca2e3002c24c849b1d6927463dd89d09a6b34a46738d35281634828b7c25906490a4614895caa28b01a40339144a2db1b7c8ab4d838caa455a376c6ed1b0545aea2e8bda9fe334442b14e8b8f120ea47454e759cea3fc47be81c520b53fc60d981b11ea50d8e7f88362a2cb60bcbf95163a2760cd48934e539ca60d928afc3e7107d44e637686f319ed1d3e3a79138a2bb5dec3cb4f6ba09206e47b5515b8e221c74c1c8796a2af55f437c51299f6e426c0e290f6a2471be488fc6dd0ccd38a63b983649853225471445ad831a1efc614447b8eee16b219bc47b10a90cc6198833721360cd48c747bd8f86) (ReplayFast.packedGroup 6 0x1b9c5e4433f84ce19ba061c0c3179a0cfc2ce8b9d0e722dcc3ce923b076a292c13283951762147cbd78b8c872b030c5e6833f0f2e0e546318bce872b4af43c78bb90f322e04354873916e60ffc30e80c3179a0cfc3ce923b076a292c132839517191e663cc873916e60ffc0618bcd24a64f5c91d83b50e2e292c9e49439304e2ec23ccc78f1772030c5e68799176248ec52586ab0e722dcc132833f0f3a0ed495e9349124a0ffc30e8b8d2fa20e545d395a917011e6642b87d50e722dcc0618bcd067e16745ce975117191e3e06192611799030e99480c31762180c18e966d283a2e9c2478b8d178217ec23e87c7031a31bc38e876d0ba62d74987968881871e3c5d3878b01861f1c5e7988703191e3e39c8b7302fe4b2c1dd8ad910ae1f544bc45c982fe148417183f70b921e3c3cc4ad98e722dccba38ad892f34cfcaf14739867e1f4c5e68e0f12f21dec39c8bb11baa180c0c48a4b0baa2374a0e86af09662d745e0874d15b11ce639c95df15b22d74730958d1ee62e9c3b38135171a030422f847508fa54cc5e04f73b10e379a730ce61310e4ae2730c177174e1ce4aef8b5d026a14842f88ad9080225e47308a4b08c22e0425b8af901822e32730c263058222cc5c64739876a0f443e3818d0dbe23e4c438ba70be22d7452586af0ef62b647308b81096e51fc3a68739178219545dc4e6195b22d745d3813514960ce45c692812e0a267406081471b75383e0618bce968316ec9a547af8b2e3f842929861283d1e7e0e781c9213511fe87681c921190ef63b58e0e86a74f7c1de811f0e8e0f543cf953d08fe1c7c1a943bd8e8e4f5c30283bd0f5e1d1c08f941f27be5fcc0c68605168214943c194591cc2088c30d8bdb1bfa1dcc07a962b0e5a0d4c21047af8e8e5fcc3d743bd8c0a17ac41c85250f920ef2712c265096e05fc1f383b91ce61c2471243bd823e1f0468b8c931aee337425a86cd28c651640bf86a315922f3c13282e1077a0f9ca418e729ec71d1cbf988bc86a7513c1998353079d30c68978fa10366438a199c5250665162e618858b28bd3d7e2bf96d29e37065421046798cf2578a1d1c6ad074538b60869444862718f41898e5f1bea38b277fc61b0c3215f4b5c4e5b820a051493c8e5a9dbb12740af87dc9daf0c64afb4eb982da55d41e78105254a4a642bf8e449cd7154c396431186221cb272dc57f02d523a62578a608e2714947b9436baa860daa2ccc3cf020a55d41a783430e2615fc39644f3827a1dcc2d9859889df13bc7da91e509e24782277c4f31f5a13bc7d744f389e639aa2b8c57123b904ee8f28f1b1f6a04ec8f0446188c209ac1e887b3263a23a410580b71cb63ae4b7b812f2cae139428794d89d730f4413588e908c2396c1058c7903d20f4413588e929364c7272dc3d104d623a498e8255016e396c0f382b71b9611942724e5b87a209ac474931d04aa02dcb7b812b1b9613942ac861a88c30f4405b826b08c2549a3d9c2f90302504a230c3d10f664b8413588e9263a095405b807103ce253c0d584611d7138565b08ba106122f3a695c6af1dad332682f8435211d32f64e189d92816279265dc5e1290d32e628b9616986f30dc6954c579af22f446a0974f1929314620784208ecb1d9462b4c4194c63144629940b18810a460768290996f098c52c4cb59ec63ba485f813b218532ce2a285a8996312c403f825f3141326684f8edd2145321e302861698af1b5411292da986b04d433e45c98ece1722335c5f10cd530c66f092be97cb05fc29088b3a8da12e44598830974b05fc2fa84b9190d2df68928f95037241d2497cde10291094e1f282531b8521061e195eb108224ba582d41326864902337c7630cdd2bb692e817f07ce385472d49fba56627ea538c3b70f0209941658504948f05fc5238728875f1f044d2433b86760eba4d2c9a50cfe1e8484449a5a19a60344d287bf170126961f986a50f7e1f044d2923b14e2214cac48a7894e31d7c9308cab2026332a4d2d4630a0e29dc930933519911a961ec9043197919fe1ea981087b3326424a8cbb23da32c425c83d9186a48ec538867f17ca1dfc5828c570d4a1b6c13195dd16fa43841e18505196a195465946a5996e1f2465c467f87b230d424a8cbb23da32c43bf943711f21024a628a71196e422c3638b051932532c3528cb504c612e43eb861f0cfd0f6624a8cbb23da32c44d28aed065e2c1464c83d905792bb624a8cbb15da60345be4aed99720f9c24a8cbb20e2518c9ef8a71266a32ca40fd6490c96311429493aa8a4705240878f5e892b1f1465c43d9876e2df41dc83bb14e20f6465d4099a866026406542bd8bea12e436d80c1298e099c1fd817f141a27fc42a88572492037441a8887101a148c15e8c31286a077c1218495029e207a337c47d0c3e1e0429084b911e65434a8f888320ca19ba408c61f0ec63eec470442390222bb2210c4230ada1074210912a8adb108c89d8433225d0a9e70486b904d60f44b1682a704b23bfa08fc747287a141c2d893df0ada1e6c3cb83d50d0e047cb4e91ed02ee41cc87d8ba507ce22f484095ef0f920cfa839c7af031a22f45e58d9922bd047e3a387970f360f541da856d2bea4f7ca1e85070b62047a5d2c7c90f82362208fc69d0d02047c5d290730f9222f46c45073a0e643ee3e488bd192541ce3e483e7067e)) (q (ReplayFast.packedGroup 6 0x94424f406380c601a4360851884a30e04128806300d2185c0ca981124a614621ecc01f07020fcc1ec81890c021314c06923b00ce019430787a100c61044168838b0ad913161c085eb003e15dc2cf850f0989167e00f875f07e60e0427f859f138e26d425a86691111167e3dd801e8aef1eec4ef43d980ca018c033806907b2407a262c7c10f7628421ecc3810c1e0f6424fc01f05b71e8416d449592363f4c2ee90d287b30194031801d07aa603491d9315262e3bf216dca1b11450946031811f009a0942010c04f00962e9a00fc01f1776008413dca091d2e2842010c27b0042180c63781890e71008613d98870dbe0e042878bbb003a006c01084c5031e36a447c82da84f7621c36f83810a1e2eec00d802104f623e44b684c51b520b6a13dc27b0e724cc213dd88717761c1430189f90f8a09ea16dc70505b60f644fe89c713be193459e43d98e0a127c4d484951262268c1ec89510d5e32da24fc6ad0bbe15dc2cf849f12a626ec87388b710f5127e30f85df0d5a1dfc3699007093e608c4c4459f8efe012402589bf13aa263c4ad81350db603046dd90068aef167c2bb893f04c6256a2cfc95304c624ca2bbc5df093e098c6be8936893f177c6be895485b727ac4f0893b137a269c539898b12ae1dec7f7404d80ca01a4305859e803f0e04032801d0042019c034849f13a6498cc06926124762614097846f13ea007c4a581fb05b6013450f838b249a179a16dc94b00c6019c50982db059645a44b3900e809b0194026804b00ce5fcc50f838b0e3238a44cc449f94362894c06850727be4c5ca318a1307aa252c165849e87b30f6409a898687030e042bb88490f821f2450f4849917a284a326c64d12c519a606089628aef0e042bb464d93fa08944cb457780ce1c14034866889e304d48544381853215dc424895f09e20e0446d8962870313c44af8963065e0194026804b00ce0e02278c95f09e20194026804b00ce1934197822513260e0635a94b707023f644928bb0932727f438288a28c9b257c46d89970c9a2e3246dc6b5296e2eec46d8aa5132519364d089df0c9a228a4d0c95f009e01244b2c47d01823f0a278c04f009a0124278495f93422eec4b283f10f7e257a4d0c3ef12c5127e4d089851296127c4fa48498aee21224b2c3ef12c9212650d87050c9a2f0430193128aef013c024804b053215dc5dc86df310e2f343018c6f109225b47098619051e1db40ca81930f261f144ec89ad132604d464c4bcd8e0a621c5e0c7c513f332f44fc46ff8bbe1bfa5dcc57714371e2c3dd92628aef0a64032804d0096019c2bb88a30d6a52dc1c587d30f2e1c4438c8365081d236ea5b92610f7e1f4c4fa898524762684afd894a9147286c3df8a248aef1c145dd89fd310e277c23e8a1b0eae019403388e111b6228c5dc85a10aee27ac3018c6f12da186438f876d031206440ca8389064e0e5a2bbc5ed0a4215da5dcc7051772184a5ddd2611775270e7ee97d08533270c4e3926105322eee03380690e0a199a4e1c7c51385167e2cf85bc9773180c13d4b8d971a27f2278cf97232613c48ca4999861226625d8c04f009247342788faa974f15c484c4b8d809e01345c0c6dd266d1fc6027804900961fc25b9c1892749086ea03944f0ac216543a5821a8fb3184c30b81910e250a3e14787d896bb06acc2a81ae933f1eec9a2497d8bfe1eec81349798bfe4b9a492c37306da030a3d8c7c514cd1d0e3e28a9e8c7f440c59145d181de02e227bc7432e490e5e1cb84f712da180ca0e966d063a123c1ca8d53124a001c5e48d8f0c3e1d8c31f87ad0f621a341f086cb0ba22d0c69c851b20ad18fe18e80070eda0e0c61383e30c7d2496492861692db180c9e9492583d60654749439789ee0c743018849072a1e1c63793130e221c7c38e87530eda0f842e990db26ba05dc1cb885326b618fc5d489df1aba302c9bf883f043e07dc0fa8dde8c7f05dc1ca935d072e214c9ad891b283a59b418e848f0c7e2e3ca6b8bf88c7f05dc1ca935d072e214c9ad863f08fa2f0ca6b8c2289ef180ca0e966d063a123c3c38b75189e298c634847d09ee3234637931319221c4438e837721b618fe2fd91e089ef1f246484395872a13dc1db8b5d175225b44bc899f000e24945c186032cda25f46ef917305fe17ec63186170c2650740f48dfd1786123c603863f08fa2eec90c4b5d863a25b24bcc78f12d924961ca84f712fa45cc1da96ef12f224924bec3b712f91b6636c93f6933f0edc5e444f7872a267c8b983b512da1e3c4bc8c4f187a12d464685010c060c74a0e8c6914c617ec27b496d872a2496208896c872b24941e2878f0f8e0e524bcc97904d2377a525c6cd096a140427c4979816e5e34288931b293657a24b6cb5d171e2d7456d897d15b225e49af80c1149618044b68ba9072a5f449548ec096bb0edc4bc4a4b9b8e0094525497996ea32544cf89791b8e009457f8a4b05fd25e61db83c5189e180c40390ab12db0ed44b6952d280253c40d5496d92da25e4403c807190525e61e283b720c525b60bc860112da25e456cc80717a1292e065897a92f31eec4bc489b913606a24bcc5ff096a2dd45d48adb2fa21d7c06089211f9222246e684cd30ed25b68b989252dde2e0a492c7bb100d1e666db8b828f1f180c63787398bd24c4a373c96d0e5919be97e840a872b) (q (ReplayFast.packedGroup 6 0x50645c8421d8c5a036c10e8c5d0d4e187458e941919d1087610e8a970cfe3504353861d19d2267458e421d88c2028a008c0112c79036e1648d408147036c10e80a289cf177401e421d8f92337208bc5f128ed036e06d80a30c5a0b243718ac08147028c3a0821d073a1aa42738d410bbe045c1e2879512264dc431881f7073a177c1e28795121634ec2848a968a970f44b1645098d720e742ef85bf186e09ac1e8962d05524a0458e8b0507de05dc0c987f3228e07047de44e7843a18b4164c67f247612fa10ec0db014608749a28cde843b336435a95850fa629f40fcc3c1187d045e830947481b7028c2ed851f0e825c4427384b7022e13fc2d085eb0c25028e3168b85130625fc5d084b708a6176c39f851f131e17ac41e972709ce045c06d88c911a2168424e84ff26322264b74854f0a960214ba987fb10e61fb499780a3047e09d40fc821d05925bc428442c984ea08fc37182c90c2a51ccada91688a97147c2ed84530a9e05642a5498fae222e8247fc8ff1925233e13282e108a6109c41488cf11921064bf2498b846207d24c4d45f079e501a33fd80d1312262c33f88bd1a75262e4c4923b07aa6044aef8b9b15222c5c16983831fa60f0c160919a931348ec4c3c98724c21f246974987b01a1f245498b1927022e724c2c7350e6e1ccc5cb4971affa0e1c0d4496f8d5a0fe24b4d80d0185259eaba945f0292051c4b485630ac200ac03d945492c72bf44af87c5301a2bfa4afcafd12c6257c5788afd0a0e259a4afcafd0f8a2bfc4af8af30b4a2b3c1bb8759247649845148af70d5607ec4c849678f8a2bfa4afc95f16022bf4c4389638f922bea4afc7bf15f9256e1188f5886a70d4c304410b8e22042a4abc26929fd0c960138023015e0c924aac3451c45254eb8c81aa92a308842c3493fa50e382c154493985e236e41b281ed00fd246617481012aea38841a7832690070df41078e228b0f1dcc72243eb821204ba1ceceb51952200c5818587194e621c65083eb186624645f1839d192d2466c438ca10eda325c6378e5107b50fae4018ca9310e32842c38ca716061b5447c8be3044a0fac48c8a6f26e620cc96c8927192d24662c38ca7160632a440188f917c60894c438ca10dbe36a448c8b7b02020f2ca1896492ff20a1c98783db2c9617c403f813512ba41fa48cc8031952621c6508b030b0e329c16f836d1232325a2c3cca91272161c401d113195d161ec4385870caa32922c3c587195e1da44018b7b19562f8c30e8ca10e6e31bc25683da9007161c6578769195632843ac8b7b160623e4619878105c2138442988030a4231bc1ed458799560ebc2c3493999523ce4c0a8cac87bb05fc17083bf2c06578a1edc93b07b6349a1c2c4b501821b6c133878105821ac4a65825384a620c4385838487b724e41ee8a8d07b62e5449f8c5307ce57ec9308d2292733c146948d270f9224e249fc93b12a224fcc0849519a4a1f24693494d926241da4a5c6df1b5124fe1ea893b9e0a34a249cd8111a491c163828460926f13148ab493388c600ba1a8c35103e63f5200dc01b1961118600d8460854f006c153448980361222498c01b1ca9236e00d8ff08c4b006c31248a380363e12313c01b0c4d222600d8e4090fb006c7044277803609da00bc01b002d21ee00d96ba8c77006c31d42d980360b6215bc01b056d02ee00d80ba8693006c1a44071803601c226fc01b09bd00e600d803890b3006cafc4849803625c2402c01b127107f600d81fc8fe3006c6ef47978036216239cc01b1bb91c1600d8c848cd3006c6ed40e38036038a2ecc01b0bb1193600d8dd88bcf006c6eb459f803637522bbc01b1b9515b600d8dc68a33006c5fe44c5803637121ecc01b1b810ea600d88048703006c6df42ab80360aaa037c01b00dd0c9600d8db0861f006c6d742db8036369214cc01b1b450a5e00d933c84f7006c6d042218036365a00ac01b0029062e00d8d8c80ff006c6bf4069803635ba033c01b1ad1019600d8d1080c7006c948402f803600ba027c01b00fd01360268e6d22c50136784905e80930f3402598870091012e36f833880930bac36f94c50d6e0124ac6964907625c147a486992dbe1954192825505a246c4af340498036012417581010d6e1b7c3c283a919ee062c34d84bb00961da493b89f3070e14dc0968ea28097006c3c286df0d6e0ea434d84bb19ee0baca62887d00365c14b6f8327064a041c12a802f05a2083403b866680930bac36f94c526ea50c484594e1116257c438e809b00363d24b82865d2dbe12341938297044100860de8f80803f1b7c34d401d8bb6035a00dc01b003e1efc16d89d90702007435a8062803b0f641c0804f00961e5c026894c80370a640348381003a183c3f8847d003e1eec4c983810c1e007c00d850f11790076034804900961fbc00f82990bf20e0430883d900d20194024804b00ce3aa400e89d104f60c3c0108541218e3f6c0e2911480430124025910f1fa2071485d401d8702184400f82990bf20f640328067301a0e2c010801d12de0ddc4e6401d87020194c068067071601a49f38611003e0a642fc86d70ebe15ac00e89e507e622f43e093ff0a1e269200ec0490096169473d90c7038a3f6a00dc3d900d20e04032801d0036603491d812f093f17440d343d9893e141c45e801e84a3066489b406987b2) (ReplayFast.packedGroup 6 0x141a38e8100ba393419780510c46187c2a3813710d221ac41087ff045608bc12182b31cb2372407393eb0149001602e8e4d00163a4419786230c3e39a4122822b103a218c0a88de5000a3a14054c49b026d0016734805d1c9a091419786230c3e08ac40e881302a237940ab8e3b1e6a1fdc3f4805109562abc31e912d04ea00b423795610a72131c05b811d1b56001405441578c461874181820082a339a419786230c3e01747268245045620743f48d9f02c2053c74284ab02a24a942aa855d06b63a0420d8e27032206747088dab0062055c12e82591cb211e471d4157865e188c30f805d1c9a09141158821008a002c748804f0cae033476e8e8c82ab097414b41518956388c18982590c7a0c820a7c32f0c46187c02e8e4d04562074431800b1d22188430e814b893611642a08e94826f188430e854708b1014ea968dc88017059c0058053029639341a58e69026e15fcb5b414b80a6002c6cf82450482052c7348e3b0ee615fc2c4834309621f7a0a5c2452d7239a2088c1c11d31014e0a5811100a659940d4414b82220cbc311861f00ba3934115882310ee014c310856b0b0a162474c8e8906de121474684f51b9254b48d381a482230cbc311861f00ba3934115882310ee1884088856b0b0a162474c8e8906de20f2088c32f0c46187c02e8e4d0456207402280531bca00cc31081eb1c2203f43e68081011656446e4405d86960d5c734841d1d01002e6cf800b1c4e01742ab85511c360d6c0a58e6880bb3a1402e8f011d0a04440058e270a72014c6f2832f0c46187c30e8e69026e053c726822b103a1fdc43196711002384474485892cc9053e1ab814b88363a0209bcd9f048a09247268e3b06aa0d74373411182223d7a02ec53900a6379419780510c46188430f861d05fa3cd41a58e4d02461fd43fd881b10ce08ac02f84588017059c6cf800b11ae2462005c5391b3e212472c800b10d6015474285570aa2386c1ad8e6908323a02005c53900a637946cf861d0ffe206409b8e1103d615fc0a58e850aae017470d8e3b001639a20a5c10d2b1e3a240f5856b0c42187c02a8493294d04de0289540814b5504708405d895221248968aaf04b200b40f788591d66558202dc2431092396202ac6210c3a3b0c41e405380aa014c73481671b3e08fc1258245049239647268e3b09be0d541ae805b062612c472f8e8d1d0a013c558857f01da37241778dab1c1a3a2202ac105065e367c311861f0c3a015495285390ab23a1402d8e4d0456207443188012b1e3a2202dc35506ba04da02acd9f025a3ae2029cd9f0b3101466cf86230c3e016c0288e2702aa05740ad814f1bca3a447348e0100a60cbc1a1834b069e04dc726953702d5014e0288e27029e38040aa8de5020a056c734815d1d2201740a58d9f0c42187c30e83051cb657fc2b585390ab23a24b5f8e8480a3057c0288e2d1c0205340c88de480a3057c0288e6902ae05446f283cf1c01014670880511bca053470081591d22057c6cf80530202162a029c15f1c2201446f281592ad23a42028c15f00aa014c02886230c42067474a8dab010a0f3c700815301fe3a443e587e7014a133c41ec6111d1905ae311861d10e5057e02a805b0c46187c197883d1d2205640a9815f1bca38047348191020a0d0c1a5834f1c223934115881d0fd205aa439c2fd063221ca0b5cd9f033a3a546d58085014a59ec26384cf1d0a3a346fa8f8902d520f6197805300a2016c31186210c3e20f4700814d1bca260c726822b103a06444bf4983907a38040a88e69029a37941a28e810322071c708497f9c2203fc3e6808511e306746d5487583223842439c2011c7520f6197805300a2016c31186210c3e20f46e4887301f204340828e111bca022c0ab87cd1cd220741a5822b1c9921ce197805d00b6052c6cf86230c42187caeb958f253215ac2bf8e891c8a120443a8821045621ca41ec05d00b6052c6cf86210c3e03941ac95d72b1e4a642b5857f1d1239142408875104220f4439ce4d06960d54734813702ae379241ec6230c3e08ac19780c700464afa3ecd1f32136074c7db47038e46400a0e6c703039a07247ab47039eda074c825421d843a34ca34fc64b1c8a103a186c301026a17ec23e830c8c63176c4fd97de87ff0ffc51945a787f612e42fa817f28321c2437d87030e16169a316c6012b9a59b43ec454f977a49845e843e59b1249846ce42839902498464a42738a9e028c01e863104e6143c35b84e3016a0b5c6e942738c5a00f4051821d0a9e18c405a844d25421a7c28792530342186cb6e802d076a1adc3e980a10076147c30e877f04e62e445278b7709721aac1328add0db60b04ad14273a4a60ed430e8283159229ac1398a3b13820f9482b8757157d0a0e92288d3105a57ac141826512c51a7e34f85dd17a22b2c92288d3105a57ac5a5469f8d3e2f443e28bce8d3f187434f8d1915962d2c403c6ab13391a7e35388f1078a0fe45444631814600f431689b68a9f028c01e862d18f114264038ad8860f447c19c42c98076254a01eca1d007a028c164931521a90b2698a8c8e807b00f41648307059642d2183c03d059242cc01e82c9216a00f416495ef083a0c1a164cd37179500f691d838d043a00f410e8d9b0d4e177479f403da476187434f803d1696506468c403d8d3e18742ee803d15ba)))) (q (q (ReplayFast.packedGroup 6 0x16e424806f0c25016629284da80ab1c441b040539e523b240e98ede80a322345604045808a429487f81c723e501163cf90f703aa4122021c1d503ae3d52020c141028e14c40878b6e807f16c43d7403382da2efa018d1990c7242bc19a91d0802318dc505400b9986177466d400984b218f43fe9554800b149410d4003800a000c70080551c4e183c74c81d30392014a002c00b0012001471393ed086e3962005c0051c4e000c02d8e0080130014713800300b23802002c0051d220024708860d000638040e48e98801300240018e011d32074c37a8dc8801300143068e90800b000c70080091c4e001407d80ff10ea3792002c0091c4e00c4746849d0006380402186230c4200fc0028de5001638440198dc90022229c3e58083008900ce74680091c4e00fc00586f51c21002e0028de5093a595474a4005806212740058e850006380402881911c2207146e48005114e11ec0204031806600c44788de4808b064c6d54041aaee39a2004ce8d093a01046f2803300a20114457803f00110106746849d000638040d881b91c2237249f68e951cb2065c6d58031099e30a4022403f80163a140018e010ad615cc5f38e88801700fc748861d0c42002c0a5403f807e3a3402e803f00aa3a3201fc6210c3a002c01f8de500823b0a02cc1b11c2100fe0b680591d1a01bc72c803f1cd210c402ec6111c4d00fe02c8e8d0c421874005803f08ae05b440280ef1d2a13446d540598c3a1884005803f08ae132474a403f82da188c30e805f0932124c7468e8900de396402a8e27007e03cc40e8677102638ec0ff827911e101560018e01036206e4029ce11234e3722005c0370006380443488611042002c71380530922017c24d84991d223a3402c8de500aa03a402dc1b91b9101660018e010086188c31080fb0f9606e404095511b9101560018e010c46187c0b681fd14c239a41e98e4c80a7002c713886b006e01160018e01008601440d881b9037638446e48e8127da396406e80610496090c1238e691c9a38ec0f683452835002e4308037001601147488547000a3792022c869104200fc43287eb10d6218401b80031c02010c02886230c4218447468045019a03c407280eb00c239646e48dab00b6092c12380a7010639347348e3b04ea1f2c76b80fb1bc901163088e8d02e221a4410803f10c221b401b80031c02011474480bf0c1a3a62022c86b000638040218051094602f411f806101aa03846e490671cb100fe0018e010c3e126c24c84931d223a34744817101e623a449886771c9a39a45598e3a801721ac3ff80031c02002c02c8de48017218401b80058006380402186230c4206740c88dab1c22021407f87ca800700140058005007e38b470880fd00063a14028861f29e615ac022886f087a3a242c48e910a8e55cc0544045807e000c742886301523a4402a80418a923a5201fce27000a00fc7489651127a38440db8e98807f00141e78de500063a14028849b0a8e04dc431886b11521ffc2d496710ad600fa001c005079e000c72c804502c653cca228041102a008c014802b1bca367c0298e690c76092c0ab912d1c7501060028045288a008c014802b29e6058c0208e11079e37946cf87fb00a639a431d912d2b0238ea029c5312c0e0b9c6f9876f236101160018e59086e389a020c005079e379401980031cb2010474680e100a238b4a0a9651261e389c7348e910ad6092c24e8011115a22ac40b822d265e055c74480451c7639340f6955c8083129c0018e5900a6389c020805d02ca10c4734405d800a0f3c02792d501de0692020c07900ea000c72c800500820502029c4a70006396400281630cae03cca228041879e010405d8e6880833794011861f0c3a09644748e3b1c9a0c0c11482af018e372201fd30f1c210046028800999663a52001c625007e39a40298011001215ac7138e8d1d22127406f8005079e3a440288de51d2a00cc2a28cb3289a22a445580030fee4cbc1ba81228013014c71380091b92010408681b31c2101060028148801300246d5808d26750026002830500a6052405080088023014c713800500a2188c31081670952097483382971b9203b40208dab0062020c02e8145060a03e46f280110a7216f202ec5850221014e078816302a900fe00281652dbd002e1e78de4800b0174726800502ca0d1c74080a51d0a002c11f82431cb20a5c07880e7029e389a005c1051bca00cc0528e85000a0174726804500163a4419780510c46187c115881b1042050c12b81511cb200fc746849d2b161f746d580d500a500fe25380f5007d0546002814304ae0cbc311861f00ba3934115881b020a379401980a51d0a0d1c740804500163a4402887cf1d1a129c32b803f1c4e03a40a7c1bf1b91050e19786230c3e0174726822b103a204c0528e85000a05940058e910c3a38ec4dc827502861274746806f04be396416182791b55050e19786230c3e0174726822b000a04144108de5006602947428165008a01443ee80cd017504160528e85000a0d3c1a1805d1c9a0cbc6cf86230c3e18740828df5254a554c17e8e3b048254e2052c005068e3a040b2805d1c9a002c748832f0c46188430f861d093602946f28105029e09041218e3b1cb2554c29c845910d22184410886d045e0acc6e49067094a3a24240856b028502960058e910936) (q (ReplayFast.packedGroup 6 0x65c37797ff0caa4a320b0c00f05ce4a6a007c2eb07624a6c0078161139d0b9e039807b05d60b9c20942f58252273a177c2eb05de0c9c195817304ae1312177c16d098a0bac12f916e85cf0aa471442c38ba206aa159c25b1c3d0abe193832b04ae453a155c0f52b950aa61be837f009d0a9632f8f92852721f4b4d428b8a4a513c6d983ce800b16c430095cd2cda00fc0028191079e122430a42798d8212f4c08979103364572129c25f060d09266b982731b09091e12387bb0f8a38e45a44247839e1efc5a380c11a29073e5a580c11a31037606e90691af107360e681d503ae073c7a540f99fe643a42a390e4817b02f46a5854b04a609ac1d8923b0e3e09e205ec0bd049203e2108d0d309de33fc3e28d0081f302f4129964904d60ec42ec82f1033a48ec98e828b05f2091c2d79445263e184ca968293092a03e449d901d0422129c15b40f98b820a7407c842d1d250a762ee85df07390a4e1498433090d0a4e8f588fd21e50a2e0b78df8848f4c7405e826b04a60ec417882470f12563417c80af005e111414584030e320674281829d27f61924b5442798f5a2872129c1930179092e72e85f521a5091e12380bc849309641554247832653d2122c0fb06d509062f085df07b508be2b085292c2108b6b6b855b1cd502f6135822d2ffe02f450e422d84d65ffcae7822d0ed21982116d0290f5908ae4928b4f123506f68068e9f1e6e06f438d422988fe472210dc32306560ba48a7401f8f0a007a100c99f20b107fe45d9349279243320fec7bf199507be91d81ef30225fcc283981524c20ed41ea87110e5e028c30281fc8147028c66741fd8d4a0e7428f85bf0c124dd41f081fd14f2295c51f875902fe3f8a0fec39d0a3e07f45bc97c516c507f635288bb269222d4462958918763adc3ac83770ef107be45b88352476326c53b94cb160d071e79381c71de507b688881c72429072635c82a88377104421041b78f46057c0cc85490e0506968f78545204905ae0af854102b9058e3be87611c2e499a0afd0a71f8206e48a5415db11242b20adcec91dbe06e477c4159ae3e11ac253861282af1dcc13d41518f8a030a0a7c6a10b4d052e1c587d104ae0a8a0a2cf6901760d920a1c25d1bde0b9416882b7016e12ac8e341378eda181430187850bd6051425b814b029e1b7c9ba83e1026e2c9c4b1811702fe22ec9a494db28722b6c51c986705d2200c65c89dd098a228c0278ec50cb205640a1414184ce094ca80413782a21db40a7937507c21b7c2f586050296051425b86030182055c6348521192204dc0ae8b7506ee05040ad928102be5c141ef91730fa23ea20afc2cd2816298c32c82b72b4a21f20a0c5eb0c0a052c0a284b7029e1db49ba83e102a2055c648815d16ea1cdc301813718d213fc3059435110a230c290940b14c6195432d8141098a1aa409589010c5d05762f586030c0a05140a5814f02a212dc3b6937507c2055c09b8c690a42030436d86df0f0a0404174812d02ba056c27f860f286a25c444583d70fae198c534415d825a181463485210c061e142f582bf02b21aec1eb8a6905a2098c07681e90bca22ca0add69b0df229a434e86b3133a18740a04137992231a462d8c390bb6509c27f813718fd0566080812d293a25c41958a0505260a4470c81ac82af1b7c197815713b60af421583b70a36272c5d441578b4e1a74133817f0a42045cc0488b282a31db40a7937507c21b7c2f58605029605143018cf5162a313c29082671ce60ed417f83b913ba2a1c65c8803009e131432c969b1146055425895990285053e2f586050296051425b814f02a2344c58a8c4f0d461b3c08b88b711764d2470341518c0a05142f5814b029e148425b876d0f0a05445a189630d9a3894b87817f022e28e445d934929b62b6c04a94af16365c440a041518c0a05142f5814b029e14840a8842b1919054606086db0d461404525888111da0b1c374414f9ab633d45938c690d46169a0a5c145096e1db4aef94e311f2531420482f107a205dc2b486e1043e052c45b95e31aa5052e41a888702a2053c6ad814b164d05466898b15150e0fbc477414f91b2221c3a48d8f167e052e0608a4a828b327c3528b0b018214841f78ebf2bbe538c47c840907a2500416993bb1f41050e9d18143198a35246808b3118ea35b46b384b5018211f436d826709fa1b243f241438286339c1ce8c5b163634c435485a68287147c0a097110d4a050c6694141828231fa0a1d40b193d050659b842b1a0d04de36f969107c2531435986550df234d409b8141018635d466d974f192105069d18735028235246808c751ada2ecc17088108283147c0a0861f0eae050c58a8c4f171e0bfc82b41438a3e1cd499688b7116a2364a5a88e117520b84634414199a62f0cba78a62826f1acc3b68785139652bcb8a93ab2af61bb4a4f8dcf2d61048eb57865282233b14304410f918652ea086c7bf1525041603b807501e603c489140ff9c1624fc07682a281fb04041a08f3481f31a942ed8d2081d71ab425b86fe81d30ee41c240e5854a18fa070d1ed072d037e098857081bb1eec42540bf87ae0c9205ec7890d8502a6134895a814f149427940a5930a38ba046c2f5005204341b140838efe401a040cd8b04e635e2037c6b709c5017e6b88c8d13fe344a02ecb9b0a7a2dc2018c6390061) (ReplayFast.packedGroup 6 0x1f2404e40e185c60fb429085f102fe61c44048692813b34543718a1d013a17ec2fa8d5d0e4e035e01f848b1916038204ecb4701820fbc37193b9143a035c6ae901b0dc2364404e888b0fae3b0415a8c91044a322c615409d8dc6287480d86e11b22030452590412b520274a1a86e5121e169c6158c8b1921035e5a380c107de1b8c9dc8a1d0f0a15ac101800701ae30ac14482a3106620dc9ad92d9101a535c49381df03ba030c6c8817703c210d4080908b0ed2186c497840b27b639d438a8ab48547030427d82b508ea2f1410f8769292d0a2606083ef110a222c9ad880f0fae535c0ef94cb1d82030c0bb8ac72c923242101cb4707de1b3c37193b90ad628743b68d150182080c42a88b705121b845e28d910ec60a8c442888b25b21f5c3238ec1043e3244a71840905e215a2151c4fb063620ca144c6e3143a34543b694c52b7232445d2809c8407030441a888709f60ad423a8a511789035e3e482888033526c00c409d8dc6437439340538cca15042a4900880a31efc6cd403f813a014430095a90f0e5d54963856d0c0e5734b3686870d321a349d48325007e0cac0ac85b50b6e1844192840f01ae16b4262842302be39bc101805309a22fb43df8da6840739240cd887d04060a8a04ec09d0c020c9494e409d813a0c74baa840e813b02741f986012ba60f9c1f6975517c1089e61687bb185502766a18601258e5734b36809d0dea064411382d9032a180434c86870c761f64193950330860eac1ca43278b6a0ada16cd5cd0c02064437a92c70d0e5d542b68195138a1f643ce8394844f512c1c18257032a0b62028c601064e00fc963868d2b9a5d540bb86e32b525efc195833509ba089c30883410c5601443de80d70bc23c4c6158c9112fa1d84171840516890d06c06838318a10cd6963868d2f7e1a1c3008619032a1e7450e432b8c0259b4296984f0b2e160430943278dc61804ad495cd1c5a59446fd92d4864b38b4b28861686431dcc23b431394aa0f8c17185eb0c0a180c5508089155614845234311952a0eec1e38a5a861f0b8c1fb8521303e045c290981c85ff0f5c40191610d8a02dc2bb895710f50bd63ac866a85df5c7444d42e796222cec16dc4b908fa17b472195e285870ddc5d941bf879a064414c40df81be477484c856f212106d60df81b51ecd0aae77a81b913ed0a9616983831f3a4eec3e28f7885330bac41740e585a63e7418580e50be243d47da81c5213109be7d991eb03a6425a115c85f0706035c81090d31236177c115409381260a32102d575034d062e080831082df0aec1398aac81eb030462540bb9a5e4cd4549407f8176306407a8c0500fe621c60f40f58176306403f8c1f01ea30748f68c0f0a0e2fec28e9811076a1ad45f9923b0fa60aecbe28bd881eb1f1460d40f3877603aa05dc7c9183501fe3df8c1a80c7003c30d8063025a01fa031c00f00c641dc94d807f0f1216c405d95df01fa149c9b740bb85d60aba03fc4b105d6003c080878900fe3bfc193407f82da16f42be861880c703cc0c282eb00c61e24080800f0c3215f405d80f3020e01fc01680f50aa60a6429b40f58176018c17587890202003c30c857d01e60acc07a929b12ba1464304407f85d60acc07a929b0f1204042be8107005e05bc260807f12ba18220b7c2eb056603d43c486ec81eb0bac3c481010afa6124096907a81e70bac15983b1309203b40d540cf84c61d9205dc2eb06560a440d740638c36003e0318001001e0bbc30b860905322852031c2eb0a2a0adc159816f076225348b7400180c600043b687690e3a0bac024800f05de02ec067810701e6185c3d491b3253657c434c8271005e04b422597ab14da0a92079d4310f52185a067c00105d60cac05d87690e3a003c06787a923664a6caf8869904e246c42258181005d033e03182ef0c2d02ee00780010eda148c03182eb075a0ec43d488710fdd018e000876d05d620bc0c883b101ea2534257916f056d0006175804905de04043c4872d01e6000416d830f0a52311400f955900c606442b040638f120404175872d00020c3ca69804905b61b7c05d8063057e0becb56812d1b01018e007878902020bac39680010a525b1c175878902021cb400082db061e469c00794d30a46011c17780490dbe02ec0318f330a720bf4102832b03160aac13780cf14ea3b8a137c26f085e44c424b913484df46ac24b91ae840b04b4000418b86560aac80a842f1ff9018e11f8f9305560bec25796ad00c63602000c78902020bac396800101e70a6499840018de2003c08080490f120bac39686df26624dd49d5860f0002007c6d482710585003ec43800e81770bac0808da900fe0824482964a801f03cc17580bb0762003c3c4858703ea1314102818a83eb1e242c382eb07624a6c4aa81f50317061411040f38176104c94d40bb81ea04042f3841328e209c413782210d32003c1758181005e3c5405d80f302de013a05dc27104de51c40c0802f001e040417582210d320bbc3c485170c2e163421080bb089505be0c889ed04ae0c9a07ac2eb01ea0accc24416195920b045a4400f85d60404007818b0ede09c413782210bce1a6403c82ef02c251c417a816f2a1e46c40c0802f0896164430b4161801e04042f38412801f01cc03d82eb02021e2494d83b1001e058420982a90ee625544e789391c16))) (q (ReplayFast.packedGroup 6 0x185c02a85bf06a505765e58ac51b0a57ec647405580aa05741ea9811220d0576c06923b00aa4984081815d1d62498402a923b301a040c0b280c306c22aa20b2c0552476603493081030f7e05765da8aad18ee5cdc6bb413f8d6a3b2a081c35517590156930980d03f248ec15a83650d6a141cbf9981100aa4f9cb369831033256dc02d91a706ce185c05d966530b206f48108303119a1efc34540bb89861a6438c803f0b6e131432d93a70c8604fc4c5802e80b718643098dd302e2016a02ac36530221ad40fc923b06de01540cd84d922b901561b7860f0c16498412885072f561804bf582b5247601540dd87bf07e610449ed81030176059410240bb8176057a081d3db1ea20b14081815c837701541b7860f24c2094428397ab0c020ebc15a923b0f7e6034af097eb0bd60df40dd92812f0a45d21becc5914ce216c63e41bb837604345428f0d153d06ee50183ff1076341202ac36f0c1e015437b81bb06eb450421b91a28377498491d85070c025fac12883af06de5eac305860f00aa1bdc15a81bb0f7e0fcc1ba80bb8a8202ec62c4375a27a10dc8cf41bba3ae134478b405586de183c30097eb247601547d292812e0a08148ba405586de183c28b926104a2141cbd585150c026044bf597f32476603402a81ba836f10443d14055a5025c143f0841107e601540a381b71fa50dbe3008251075e1ad428382b5247649841b7861b20de3b2c83d82d086df604428386b5301a079c0ca819f034218348ae96e11ba656dc3e882cb06d63e1c1b784cb207a0c0c8bd436f9daa3c1a1b5c36b0992133c76883031e050dae1b584d122ee0c0c81d436b9de23cc47698f2b0eee58ba1b3d3e7032a24221b2c8bd03f10b2e1b38f1923b10ad6c0682798f7e030a128c279117907e61b2836b076a4f9cae681f9098e6034930923b2fd6094425f873f0f060b2c8ae868d2dc256dc15a861d06de293c5358aa315920f9c28e875920ae28ea1b7c453098e0dbca6f88d111320df41ba8c93119e030a1becc6b119e2eaa1bac51d0b4a45e42a6907b0c1a046451181a686df07ec1be8b7685970d941b583b522b657340fc980d24c248ecbf58251097e1cfc34086870d3a1ad42eb8533056a18741b782cb149e29ac5448aa305c20f9c3c08811157e048c51d821f0c650b2e165837f06ea2dda15acc81056a0aea1b7cac5191e233c5e5436b8f3660ec3ce436583f248ecc0697eb24c209440bb836b30220d9447f8f0b06dd0dae0fc923b301a5fac9308251097e0ed41b5817706de29ac5bb842711a620b4af5895e86df498425f837f149e0f9c1b7437f919e0df65c880e915b90dd6414826312bd0dbea6d974b10a90dae0fc923b2fd649841b2c2bb24c2320415acd0901d22ce20fcd23b301a5fac93082510f1607e46408bbd199e0f9c92986c1097a0f948ae8177033620fc4db80131b3107e691d980d2fd6498412884bf03f22e1492986c1097a45740cd89b700262f2a128c11f262e1d1c128883883f314e41b297eb03f25fac93092530d8212f48ae819b136e13ac226924511a6210c1b58c93056a06321b5c1fb0f925ccc6474365afd648ec53e8a6b0d8256a425e83e715922a8c8ae87590a3a05dc71997d686c307945974321ab9a1804126832086bb1ccc39b8bb686b701ccb159818840b5344102405380a619948ac854520090d5663683e706aa562442a88351652532c67c4355a4760aea1a7d693069d0216042843a869f34f43df8d40869725e468085f71a310d1e3e283439ae2323469c8b431c8e344a006c76300190d0612f8eaf28210cd6471923d2bc500f61ed898900790cae13284b90efa5624bc09349123a13b2193c48b007d0c963bd84b525f632ea18dc2df0e6e1dfc3ad81350a4219f442292f50cf223ca16cc7590a425cb408b42c78eb2027211ac147029201e40158029046a048a15cc3fb12c90a8e1fd81dc813b1cdc170866a807b437c85440138f921f0401e809d2476498400982a3159247b455482b914ce0f5498a931714f228dc45c89868573169c51b42a3813a48ec9308013301a030c01e86e305960f0c15191ed05720b1c16c861d0cf61c24bd78c7c85b312e4366899d15fa29c459a42c781860f0c91d83d52bbe000c1c182d3133a466c4928ae88573030c1e182cb24761b8c6b282b518e60f54aef838321a65e6a151c09d301a030c3e0803d0f160f9415190cf2fd6324c15ac3e72bdd0a8e3c583e5301a030c36684b904e629c498b83d5192500f601e82b4849b1cac17981130c9900f601e809d23da33fa01ec03d0be217dc2f5809d1a2e09346268cf3077a2c4c6728267054605fc1f383b92872519442a8c9d10564f5cbe689770e8a030c0fd8d04849b5074371923b11ba3de45428d0d17ee2c4c13190e112d100f601e8c4d013a0934151d23b150909361dc8aed104a0a8c1dc8aed104a3394a328c9d2f9a498412642a3a7be6034126c0c31336341201ec2a3013a1e2c37187c12476603493080c3049a0f94473803c849b1b8c3028a851a0a33cc16581fb1dd62fdc20494c529c60bc43b6856916260b4c12683ef22cd0a8e15182b5283a3432151c2a311ba0ad63e08d168547190404e86e31d362c4c91d82c705a608ec8c1409d8f8e0272144c8a10af5080e2f887670ef617243c6830e83bb077442a88b71749077613382b8813b) (q (ReplayFast.packedGroup 6 0x2e4c02a84d5173e1dec5a98b670eb60c3c1ed82e30c0650745698b5906022e1a15acb7716c214f45d042ab8c2e137c30c42838dbe097419c42738eda31ba041c5210db617b404186fb0e1626c2128d2b10ac9091e02a8246849f4f6ca78861a849b469c37a861a8493015452a87c514a508be0c4896c843b24947c641ff80aa0c420fcc055069d0796ad481e503df16c431641e580aa00fc3b983272b5218043d087872eaa15b4963929d064209341ca802903de17fc0fc90870b6e16d4116875103fa07941a791fb205e152490541fd80aa28720fcc601007e59b429687732b521654309848909424f920f7c7bb0379079602a83df0336082c43e8ffe837b015472741bb830a504a0dbcde12da505c602a8135185d05be19b8dc282cb5bf4a65415d981a31aa09fc3b904ca4b3a09cc65b009d047eba28d86821f0fcc5cc410dad3a4e9434385aa8207215427040ef85160cca06dc2ab20b63df40e8913a80ab01548f6923b301a498406d85073022621c8b283b507c203bc1ed810f02060aec54c8aa9148a187428e875920ae28c2081c10f04ca01548f680db0a0e03bcc0883b50d6a1f4c930980d02061aac1e08b8915aa0b04a6580e910622dfc413810c821f01548f680db0a0e03bc1ed86b50fa6621c930980d247631cc6368b6b14be317c1bb87590d5607ec2d2899081df043c07780db00aa5fcc38893310bd645941f09811076a1ad43e9850724c2603408f988712be098c16081390a424e0463e8c4718aa0ddca6588b3106620d444f885d08725e4a09ccc6118861874403411f821e03bc06d86b50fa64984c068b6516da1874355899d12c5043e07780db00aa5fcc38893310bd645941f09811076a621c2839261301a0994052923910aa214c42b88350faa047c170810f027212e4a658117163d04e63bf8d0505b233b208fc11f0a3e14845c9411f84ca48e442a882b02fe39cc92497af0ce22b445bc82c1021b5dfc4db40ef80aa036c35a87d3310e141cc06923b150203bc5208a3d0856289a077c05524c248ec06d97f30e2245941f09811076a141c35a87d3310e2a040778a85146e10ac53340efb10e0aec99885eb0dbe03bc52e8a5b284e295c4db80b505ae0ce2077c2e128422a0442988571c661f543ac8a8b2ea229fa06dc01300aa4984c06923b23da06341ae80ef0d021b842ce87d3023e1dfc06d8a650576292451a8a9115720b84270861d0a3e1d5c92f40db80aa47b491d980d24c2004c0c680ef0d021f4c08f879d076a167437086c701b604e4800810d16e104e609c8c7b1a5a35ec17084e10c3e1d5c521885282730b04131877f03ca522c282411f954e358c5d78c712f9e2cb2077c01300aa603491d91ed01de0f54a6283830d220b4c08f830b175e466c1e18aa6823f015407783d5262e406c9308013262a04e42f58e3702ee19fca628bdb031a1e84a378d1d0b9607bc9fe97111a9903be02a901b00260634c06923b23da03bc5538a65149228d41638a9c81df015480d8013031a4984c0691ed01b6098c07790d718f60b041f7861d0d56252462540ef87720b041ae80ef175e04365068b8a81df0b840f28d6305ea353206dc013031a4984c068ad716665cdc4b140c781de02c683d861a814733cc6708c430a7a2fba02ac11f301a01542df926101b604343df980d0146057430d80c72c3e498408f80b12f420f541da923b021a015406183f3027e05bc0b8413fb01a028c0ae861b018e48ec08f80550b7e49840b2970b027d05be16a84350595031e051815d0c36498408f80b12f420f541da923b021a603402a807d00ea031c0cd816f01860fcc0b882d5086a10dc1658381131905c661d81bb1995031e08f980d00aa16fc93080c72fe60592063d80d0146057430c811f0c3641bc2c2858300ea02c41ea923b0f061c640b8822d0046031c0db41718e32186c30c906f0b0a160c03c8075034e54640de40b18146057430c861b07aa047cc0692610d824f5c01d80b1033602d40b8906f018e161430d906f00f21c6438881bd837a10442108d03070506f6755824f1c52103c3d141718146047c0ae861b016202d491d82d102ba028c08f861b301a01542df9261027e05920aec11f301a01542df9261034205744db816482bb068408f810d01460154930815d0c265e840b885f7067905c693083d52476603408681fd02de030c61d83c114f105be3df810c82bb0f541da811f021a01540ae839d03fe1efc61d975119390576306819f034206540f383d52476047c08680a3301a4984ada87bf01860fccb4782cb086626349df836b08222ada08fcf63021b603402a85bf24c2047c0868055301a047c930923b0b7e05bc1398c8104ca2ef41e1821d0a3e5ebc684411fa476603493093170a0e0f54009818d191e0f9c0ae40a380aa603408f874724c216fc051810d87aa036ec088164814748ec08f874709fe603402a926102e2143cc0883b501461efc06181bd07d2036c0dd87bf021a33944678a84821b0fa42f986311466043206dcccb057642c468240a3b01a05c4287811f0e8e0154930878b04e6028c06d82832e9e153a0decc3b18fa31343188c58837729e464e86ab0dae0caa0b8c11f0e8e603402a85bf24c2059208fd261301a047cbf980550b7e059645e80130491047e9eb9261023e0594117856282cb1e6c0cf8199023e) (ReplayFast.packedGroup 6 0x6740228169025a5ada022c19f032200cc308860d02d201140be8229025e156c2a985b9056e017c1be81d3018a02f4a09830505aa1c7c3d640c58322577c0038169025e156c2a9837d2aea18340be80e50e3e212406240e5a6621a44a7880e4818b0644a7095df0f121844306822d07621e9c3449077018a1a44152437d8f120e0c86d82f10759074e30884e5040210a4165405f8c22139430685031c56074c281861109ca1834003830506fa0b2c02f869086fb36dc1be43058dbe0a4a114c1272d6d0116022819100661844272860d02d205f402f81d38402144c19e405f83c21db4aef933100bd05f69d28f410ad901160098191006618443068305008a05f428c896d081d05f61c182290c52434c2f891fb21fe3c94902817d0875058e26784d123e905762648f1c829f004c0c687c50b0500860e98020823f180c01f8539023e14140ae87c50a7214140a78c92823f180c20a803f023e00fc30185eb0f6e41ac298852f09ea53bc28e85a5123a378c42884e1097d047e21185eb023e16740de8f0d0a5d047e835877d0bd6258c5ee8c67143253bc16f81350a3a247c6f181631d4238141e7811e8b3b41ac1df8d0f029e2c922ccc915198617841ed4597896205cc0274595882652822c7c3b905c60ffa2c6c3cd0bb116263d1819b122d047e2a285430a7637a447a405580aa047a06ec05501b9160e02a8d5285870154161434380aa0d0a189c055062508ae02a822a80a30154028422780aa089a152c05505490d2e02a834a8b0301543cc420180aa0802108c0550421125602a84948aff01549ab41cf80aa073a09bc055026d020602a80808af70154500400b80aa002a284c0550a110e5602a83948aef015462b457380aa246a2b8c055208d15be02a93a08abb01545e2455980aa22422aac0550c9d153e02a90548a9b0154725453780aa34d2298c055205914be02a909c8a0f01549af450580aa3c4a044c0550111140e02a917281b3015406c450180aa39fa1e4c055079108e602a823882f701540bd44fb80aa4c0227ac05530ad13ce02a96bc89db0154b8744eb80aa544a271c0552775137e02a93a289bb01546c544d980aa288226ac055184512fe02a8bde895f015460b44a980aa302a253c0551661129602a8ada8947015459344a180aa313a24dc05519e9126602a8b8e892f01546c3449380aa2b1a248c05519b5122e02a8d14891301546ae448780aa3242242c05518d1120602a8d7488ff015463a447b80aa352223cc0551ad911de02a8bc888df01546a0445980aa2baa22bc05517f1112e02a8c2e888b01546c8443d80aa30aa21cc055168d10c602a8d9c885701545a5441d80aa355a20dc0551ac1106602a8c94880b01546ca440380aa356a1ffc055184d0fde02a8d1287cb01545a143df80aa34621eac05519bd0f4e02a8d9a877b015456543b980aa32321d7c0551af10eae02a8d70874b01546c7439780aa0f7a1c5c05517a10e1602a8bb287030154526437f80aa327a1bec05519ad0dbe02a8b0a86d70154662436780aa2faa1b2c05517050d8602a8c3c86bb015453d435580aa2aaa1a9c05515410d3e02a8ac2868f01546b3433780aa3332199c0551aa10cae02a8d3c864f0154600431180aa34e2187c0551a410c2e02a8b9e8603015462d42f980aa1d4217ac2f505f248442a2903085f3151c2a0903885eb3d3c90b406980d227a431383b30982130c179c2f9005d054e9009207099e3c820a6c15321420534815415382a63f920d2c1a523e10b1e02a83b915550b1602a950881530bcc054405f80aa004c0c687c500be2d0a15dc605310e406ca0e86810d1a0b1415d8e8b254607a43098561252e067427542bb858e0b14302941d0ed623740f382ba858f406c3469887258e0154009834703190b1602a98870026063418e85b1068e0b14009831d0b621844a78901b0d1e1814a0e988705ea064c1d88cd525465b8c2418055058d0bd602a8013063a16c4a78901b310e18141d28483058f0b1c5a142d585a603c400c42c580260c742d894f12036621c30283b503420e941628483058f015469c8cd71a2635c42ed9310858b01545968b11162e2d0c4b78b06857714bc30942b580b61b2a0eec8eb2802163a0ecc14f077607642fd8bf683b3004c15d8bf7002606340ec8c150dbe0774637941d0e3a1d4c15a8c20857706342f085dd17d22e8c60a42b58da6187c3c2873b0a3a14e491682e10186076460a989b17d21ab465d84b5064a242c88c8261049237acb72807e83bb17ac3018c1517ee17740ecd3c30ce624420a7c73b029e015411394b901b9053e02a822705c60154009818d0ad605e42078227026a053cb7781d904020e54387414f80aa089c09a840f02f21cec28e856b111e1e4c2f0814f04022b24bca974c83b30154b7783d70402148c2f090ae829f07643af873b0a3a5eec48e97d117ee17f4651405d80aa030c02e814f0a7a1f145af414f829e004c5b8414f829e2da40ee85fb16c9077602a80c304f20ad45a6814f16d204d45ba805d2f26228444e88d925ea07745ab977d16c907765a68c6f0ed22d644278962829f030c13c82b500ba00fcc4389e716ae0f840a7853d159a2d440ee8b5a829f01545ba87c316e1017602a80c304f20ad415d8b67173e2d4c01f988716ae01745c3814f15a50aee0618279056a))))) (q (q (q (ReplayFast.packedGroup 6 0x128c0bf831a807b00f45868203161d00f61be80d907da1c44101813508fa2bd401e40d99642080c59540cf87da49c494082bf009a036406782670479027693885eb25020afc137804d01b203fc5a88bef17ee02745f8426f92c62b8c5708ae715ca11645668ae91afa148425c817f2bc61e4c7f1422980324dd43a993130c061b7cb48801302f6422c4f3822904de2b8c5708ae728162b92137c9e72116004c0bd80190dbe4c4cb48860326ea1d4c114928107da09bc29189170f461afc3c98fe7094613ec24784f084df004c0bd83ed13ce422c00c86df26265a4430193750ea608a438f928104de1e8c0cc83d70d760df4b828389053704d4664426faaea051c35d8073270508a693885eb25020afc02680d904ce0fec11480cf047b0304a368fc910621e4cbee40cf87f6033c6778361126a1e4c8cc40cf87f6080c09a8cff19f608940674229857e03fc3e28bf681ff0fec13380c128da3f247c0883310621e4c44f8851141a5d1cc428c03182206c4386947c81b3298c06c8bd517ae502c5e940d9880208948938f97037203040678c4c809b013453184bf094208a4242404d8bd6099c1fd804d0952115c5f284ae809b013423d841d11f6126a026c3fb0bd610f409a80cf044a036423c817f06690066940823d0f46004c0bd804d17b655943018fe71ede1db4845808d005e023c11e836305d20b744f3848f02ee17acb48868f0d020b4c128826f076a006403a80ff06b509be94082bf0d7e09bc4b18b11165a2c8c1f28ad709720f72137c26f14c603d4625977118c909be133839910aa20d4a368d0b19e233f41fb87630f1a19aa128c3ef07ce258a11ec9e7047a5364a68423d93ce55d414a82d2809b004c0bd908b13ce0cbc938916b01ca4a04a6c82d3028e1afc3c9891707ae3bec4b0804d0372332211ac3bb126905ee000937502f508ae0c981952051072e3b1866a836b30c40da90cb186206d40e58f7a81bf037c0bdc483013104ee37094c5000208bc3c283cd0c96593c09193c512e625ac0968e3c81bf1f1c04cc001045e026420482f129c6322c2b4814f043e004c1fb83ab167a05ea04cc0992116279c09d4099800208bc04c80df0456185c30d85eb0f564f6c00983e1031a2f6c1fb840307ca0eac072813506e612e429080c1046a3d4c57c8f4d22fe10dc55a422b8132037ca7994f1002606345ed83f708060f9409a837301823d4c108c25f289504ee00980e584a2100a06fc2bb190d02661f08001045e026480d86050b620aec3708013031a2f6c1fb83e507560c441d2877f0bea1cd428f82251f4e11dc1e6828721d502662d08007031a2f6c1fb840307ca0eac2758135018209441b989f108be1b844528475109a51aa000c7690eda02641d6822f00821db43b587a90002185ca2f835d30a618649ed87ef074208aa000c46700821ea43d380990eda1da43b5871d0e3e1c44108822f0002184ca7880de81c70b5c83b40df81be07a40f394f30536016c07180e5079a04ec1c1823c81cb504c1d881ad04e202e206fc0450c250006108822f08ce01043b6876b29e61ea404c87690e3a1c7c38885150c224f6c24680e504de067c0008e9307061e4c2b980de84df53cc3088515091a0394287941302760ec40d682710ba104ee1e681a10275084602086f508ce1db43b594f30f5202643b4871d0e2208bc0df819103260e0c09d82110c220a6c11ec28f1cba09ba108c61301ca1454246413b870653cc09d85630c26125428a848d01bd04eea7986110536016c86c8383042217c411e81350276177c22b857309dd04ee09d979717d108f68618ee9099e32d2020c0990eda1da438f823d083e010418683ad80261052186c3b30d1e1a241d692928083119c3b6823d083e1c7c1d9826b04e21a3c18687110f460f3c020893d2e0a186c19c849e88cf004c04c876d0ed210560c687c504a32f6c1f283f704520e9211ec76b0eda08f4009871d1c3a0e0c12887c5031a06fc1ae4251870650c4b7c930f09e650c41e681bf00c6138c128423d81321db43b4876b0e3e0c3498784152626180ca6484672ade0cdc11e92711e3657c221ec43d088a10e4114848a88cf1f14211813507da332484781bf1249108e5748c21182a2fdc124861f0d5e267219bc4f308460cdc21e44238846116426a896508ad108e1b9853e882b004c0c68bdb0f8a0dcc279853e875b03c4a6482d686bb0f340314337888a4c2421c40cfa0f224f497891970eee461a04cc0cf0eda1da43b58785066e1e9c3d4835d029e1ae404c823b06fa0eb46048d5519e60c841128f9b0bea351cbfc83830c523e521d6c76b0eda1da43e284a9083a126c1b9822501823e6c7ca85f507065fe423d437d89461f14592436199de08945f74337819e1dac19b835d8e860d4a19bc71f29910c8659280c119e50c36a1994010765033e3b5876d0ed2053c067877b0d5e1f146048d55164a08bc3a682c104c6351c25b90e10d4a012406140cf8eda1da43b584a9083a13cc25182c1019d0b562b996cd0f721a42152c18704ed08a611286d50619074e1b087c5187505f6190803e82e3119c095804e82d33a1c1d7412f85d65e1c2ca83cd001e41dc03182b303d20b42072c0e5218a402c86440e581ca48a42ba922281cb402ca2440c586ca0d741b79381066d02f60b8841a80bf430466390b8808b) (ReplayFast.packedGroup 6 0x34a07ac08301b31f1454940d387f219cc34e8e791911033e3e287bb1591020e05f80cf00320f84026804101061f1401b8a7914ce17c40754083819e00640268001081209244b38a09266217ac02087c5006e29e45428a370ece04d435685df28fe020c851873d04c20e84a0780c2819f006402687850f8e120c36f98870a1e0a0c19c87c5006e2a14a058abb0ed2196415b861b0b76013c07690d909ca27cc1a88db4817f18142d882bb0c2d02ce1a684690522471a026c04d045e1fc4301878f12da00b4a0e831d2802123c05987c7146902ce3e38a83157237b454e40af88160062026c7c515510106020804d078e025e3e28a8480831eec02680410f120f141e383b50f261f140618ac902020bac0008019081202ac4978a37012e0924b1080368157621c06f408f84d61e242c381f504120882026c0410e0a023c1da80ab05e25e9458280dd02ee01341a482130f8a07f4b49899f00aa0d744f781f713d902ae02080ab009a59240df835d03f902ae0208705011e0f1400080df310e252c40f81508147003c071409d859e4d32048c1812c81023e02083b50a31023609681011c6250247474057825a079c2dd81af28b202bc02b401b8d7219a4096810110fa4cccb9f80bf00ae236cc3d808d0166006a046cfe70359010602083bb00f31f143dd8c9280db0f6436280b70591015e09685290a561c84032404180821f1c36f8482808301b41da804d0776010400c840b10062774174876d12c61f1c3c28101203656e424186b91972131470c804f0df21964258861b00f206b43c987c5025a313463980571892316203cc99501223a0a020c06d0f8e01341da84830d8a02dc4ab87f1008101b63e29504809b0f140a840418dbe1ae405b850f067261444a98849028500f6224859a8023004437c4037807a2c9401b8c6709120eec02689d700da302413980411a8d01b601b8c6709120eec592832f07ea01b46aa404d9bce1222020c2bd19e500de01b803d9abe1eec244403789121dec11780df0032351c2048b25181233cc19084b9006e030c3148383078a0b7c01e83d1153e1abc420874d1a9e19546aa403d9f524a04a7882fa806f006406f832108123024592822f1a8e12241e682eb0276012404b82871aaa1a9411285df1f3100c62b883da8033422c4f3801300621db4ab293750c0600641fb840307ca0e941d584b901821d8c23e8b3d19d6117c10f888302620da497a82f1022e0ee200cc0312aca180c3b693750026422c4f38037007a01047f38019091e0132020c0310eda4dd406f401980621db4845803d011a4dd4ab286032d221a0400989e70f0a3dbc0c7808f00321e343c8807909fe5b4402040798d8e05dc04e80cf0bba01044a785a700f2338c16e82e10ad237d45c58e0b2daa41f204eca6318960b6c63240798b4e342c0e58cf0803300f401895650c061db4845808d031e023c4f38fe7091e3dbc0bb803726ea5a4436380190026027405180ab0c3613fc06782ad1f3e01e410286be819f0b9c59140abacde1afa051c6810c1e07ac11596d106c60944a3c90bd05d214345078b8a807b00dc018876d26ea559430196910d8e1a0400c80132116279ca71803d0c1e028c055809d02fe094488240ab93ce422c00980312d2255943b693750c0600dca7180190d021b1c01e860f01461e4c3c88041120655ac055896314c603d46258c6508fa06847dc40ab808255ac0bf80ab16762c4459181a108fa43e2055c17f07f6010487b81a12ad5028e3408c71165a33f402683fb01822f9c4818fc91f8a3f042648cc0807b00f40518c71165a33f41fd9890814702740bf91051efe3dda04ec96314c603d46258a1718c900f62f5878d0f261e4401e8903009a02744b18a6301ea312c63287a308fa1d8c098845e813b1e8c0bf8131013a2cec5888b2308fa12e43b1852114b244041c98fde813b05fc0da83fb086e4342026cc711a8a2cb467e82b91ad500f63d18131007a1c343858707008231c46a28b2d19fa35ac660826708fa260414440418bbe2c1c0e985a7193500f601e8c71165a33f46b58cc104ce0fecc42861f209d00f62ef8b0703a6326c668833f0d4900de018876d2116279c47580cb0192009403a836306be0ba4b154031a116279c01883ad029d00c601880190842279c84593130c064dd402086df15be00c438e8019067255bc1c192f12682502401e804d0f461afc2b28fe728b211ac21b816b02be3e0482f9151224e453401b80d3048602aa026c60b068100f612793db068100c600c93130c1e0844845823b1d8a279ca7994f126ea0104301956f15be00c419b87c5084604d48418433211d00c64f3908b29e24dd402080192626183c11d86df0c063b1419c837d0d4a0ab4018804d090a1224160831280631f142ef8d468033004c84589e7003205ec01e809d26264dd430187110e3e1c74bf0860f0c1a53cc938928115be033c0a1956f0956157c018852f0146346c14e850c80630cdc90687c500622f740ec8bfe80633f6401884c9053a330a067c48d29e649c415f80cf06fa01343e28c67181208d46aa40cfa4e24a0419b87c503ce49c4078887d009e0b142118331033e1aec1cb409d862a006201ec0f10eda4dd4ab840198026422c4f3817b00321b7c98993752d22180c11487530bd602741f680cf12c600f42528439094e)) (q (ReplayFast.packedGroup 6 0x1e1c6f9831914da1ed20e8c9431db5070e0008051055904e6143813880871f6402190a503a23efa0dfc0210386075c7a6402b8056575a0b7d08d21da07147d4403da02200f411040ef8c06104206fc43f1d39034e46d8065024e24cc2af40bf8b6203bc231855e80d306fc1a8405d80ba01a203fc6ad1a3d017611d801300ba15cc49287bb0f8a07ac061823517d2012c059807f0c3a1a9c05f80df05c208740b78e5c817f030c492821d27021184124405d8ae63f4c009835904a6017400082b5043a0f8405f90d3046a08ec72e80d3124a1f140e68be8817f0d64117805d853e3f4c2b9838d00ba02fc03443598ae61eecb66429f80ba037e492829e80d301a486940518dc6037a002c00500a1053e0a7805081a7034c028413b82760142026c04d00a108a6114805081eb03d402840b381660142071c0e300a1028e0518050860b0c14028401180220142037c06f00a10d461ae8050813b0274028412f825e014200dc01b00a104360868050869f2e04028413982720142141c28300a1016e02d8050817702ec028400f801e014200fc01f00a1018e031805083930724028429385260142025c04b00a104460888050869b5e4402841e383c601421a1d1c700a1041608280508287050c02843418a960142183c30700a10cfe49b8050867336a40284337adde0142153c2a700a10cd675780508663436402843258dd60142190ce7700a10c766c18050862b3f540284313affe0142188cf7100a10c3645180508607374c02842f790fa0142179d69b00a10b9e6f7805085cb4f3402842dd98f2014216dc33900a10b669b4805085af0b9402842d598de0142169d88700a10b3ec558050859b26dc02842c9b0a60142163c4c500a10afeb16805085771bbc02842b9aab2014215ad37500a10ab6998805085574a4c02842a18caa0142148c65f00a10a3e32e80508513196c02842878cb20142140c6f700a109ce379805084df1bc402842538dbe0142128c6dd00a1092e35c805084871adc02841dd8d6601420e6c50f00a1047e28b805081830b3402840878a2a0142034ce5d043a00fc31485730ef6090cb66841307de41ac0ee8069023e0b5404380cb280237da043c39501823edc1cb82752dde1ae4043411f9fa6047c02e408781823edc7e4803f0a72259c7ab80872d3a1e8c346929303d2079c306819f01a305542b0408781823edc6e681cd12421b6c0bb819903360ff4150845b1d92074c06884d3010e398a034c243082601a2121c019045e102a0eec1dd12f508f61da8519072908ae398822a846b16fc05780df310e092c3148235047701042b942358ae651fc3ba822b8e7a030a114c1430671089617b82f283ab051c0a4807306b106360bf818c81e70f9c079409f813e0d92010c1d50041015e1eb8056811f0f2c0474091879a0242110c5cf188907f6bc1857e83cb06242c641e380f6228a0e6c4070db1069612f8596831b1bf41cc867303c504d60e68f7481cb17d445940d78082103205fc17f09ce0efc17086730ce20e6c91e96ca80a306343e2805080cf1a54033865113e502ae0bb827a80a302ac06b805103fa181405f88dd068502ae0fe8051017e02ac2bd40d781ae0f4c0f2805081af035c028409985c21e0439b82d880a302640bb840307ee01441e9875f0bf203941d58521034a3b82072c0e503120262028c0e500a2025c1ff40e587ca100c1fb83b91ca20eac07283d30132500406085fb0c06507447283a5091e4caa04cc05107fe100c04c83d3012e0ee41f283f712da39441d5409987ee02641f280e587721b5c20185f90ebe0fcc3d2891d10a24bd449088d90f4201441ff84e101822e942088477120e0eac10f878709b6395c07240998dae100c2fc875f07e61e9449088350f420f94a658b05069d0146197805101320f4a028c7a100a1039647083a480a301440c6409987ee100c5ed80990756180ca0e80e4813317ec00c83e10132148409a83b90b1e05fcc3888450e5206320eed4f103b9084e3aa875f006d08160b3966f0555080e7d79093037244fa0fdc37105be30d409a88451bfe23ca090c1210e9e26bc18187db03723e420f5c2270f8a112a0dec5fb083505ee82981bd07bd058e26e83bd03f60e2a0aec16302b9017e0bd805e83b315bc1ef41cb851e17fc2fd85e1083506d612f84b1056d06961e983f107c905ee4a284d109923b920b5c2c708fd058602483bc80f301e420c87bf090d057e2c083b703a505462cf843115921abc68b8519076a07f40a88cdd2f222d240b080a104c6224ca65415195921ce468b9755006e17ec28c83b508621abc0a88b73169234fc13186db0bc23af41924151818610c435685eb0b3e345c56484b51692091c0b0826329961b6c4188837121a209c36494750502133c27c414f83ce07a44514141832a06440d2413bab36184430682b481ff01043bd86db018210cc0a04005ab52001207acdd32646094a06ccfa506e9033e170816e80d30624034409788120062041ce711eb63daa024c049019d013623491c7168202d445140498106013402480df0f8e2a445328a831c8e28d2024c097010600641f0804901b2013402083f90ce626ac3d84049809a17d4c43801901060104204824901ea28b4517892d0ece28ac3368049144d03d602685f50dbe00641f0804101821b6c07a93d109fe) (q (ReplayFast.packedGroup 6 0x1e14a96928127b606ac0888397031604b40928f82813316e4095812d05ee140c1cb808280d701741c1874e8023037c00882d70166186c169824d00321ea4129878504de3864444806b0c363f9c11083250136063c0838717010e11b400f839d00a61a940e9810104c20a040bb84df07c2057c1cc843710a6215cb8387d5013e087417c82e109ee02641508cbe80d7006406f87a90f0a02cc12980110c3609bc70c871705ae021c7f38221064a026c0c7810708da007c397871911120b4cb6382e702ee17ac035819b01ce102c0ba83450ca603b429b842f026503b602081330fe60f6a073c0df00220b5c0598fe70c3608843c28325013600643d4825304de386438b8087031e041c236801f0e5e05dc02983db0bd60064205813700821fca035c01901be1ea43c280b304a6004430d826f1c321c5c16b80871fce0884192809b031e041c236801f0e32222416996c7049a0b9c2f583e1035e0ed42058175068a194c035805307b63104075853680d7186c14084372e0e38fc2688fa303724212008c0b30032037c3d482530f0a00447f3952f05723862008c0e701be01ac0d782d301663f9c3058f6f00321ea4129878506863114076811100220e5c080838727d203dc0d2907d081503b6142839704e6040470c406b81ce037c00c87a901661e140cd97fd12e2044c08a81010166006430582d32cca3dbc3d484b1021603b4755825d009e16ec17c82a100d6102a085c0b303360b4c12982db0222251c70e82fa81cf02cc0cb819912a61e1408393e90642039a078c7c506cd039e06f860b01ee069417d40df813a02ba06ac0d501b6151485c910d038a3f3a06dd0b71f9a071488540d59e863fa40e28ff481a325642a38fed1e8e07147fc40cd8706017473a40bf8ed2048a031d0951f62071487840218042018a059c2d5003200042f440b1834e0a54b81408fa502023a053c1d90ade06f204ec76d0559023e9d4830280f703b407880190a221a1407380cd08ca131c29c892900f6056c35f80db0042023c73785bf013a029c0098310814f16c48a1944f0b2237c4085409d8c1216c4a038e9c80cf40cc0bd404b8096019c06f814280cf0a0c0258785039a0b4407680f1013a186c059961d06620d0c3b485510aae36d44f981f300cd027607880b0811f178c45f88c10ff21fb4a9d811c804306fc010407b8e463cea010c0211eae070482f406383a239ba01ed3f90c1100b6aa893eb049a005c83d401f8a56515a00ec01d2c920f44135801f00a2534c034401f803a59240c297f904d60f4494d87b30f12004c031800f025e1c141a481930322023c10080fd0a261824221833c803b0f4413580130496027400f801d03ce2c1481a8191005a037c068402d80260f44135801d003e2c140c981c9049602742cf8461040205dc0539035018200b403d820b03ee03740fc851f0bb627bc01e80550f8a137203dc1e3043100b6009801d003e0f440f38b05014e021c13581930392092c81a80c1030a052c230820100ba5e1c165822508ba07c200ec59f003e118400e80d5005a2c140c297870c121c6438f872b017e0892016c01d01aa17ac2cf801f0026092c23083d104d60bc4ae180dd040206eca0983e1096e05dc01681af02360afc0bd8609048e16c4503807b0c363cbc196814b09fe1104714833902621b1c0ef94e709f1046e17881bb0b3e037c08d402d85e2504c0dd859f08c20f441358197005a0c4c08dc22f0c350356009826b07a20274064859f003e118406e820103f2176c1238fbd085e3e2a016c7b32dae05b42dc82a6803b09ac1e88013013a1e24064801d28261fbc38c82f10b16185a00ec01304d60f4404e80c908c2007c100859f01ba185c01683410182037c0fc8205003900b61e88013005a061423080d51d062d7406fc5b90b760bda06ac3d105f500b612b961e803f004c00082ad04d60f44a69838300ba092c04e80c9003e167c3d982d3029200b4a09958d1cea05bc38c872b062a079c307860d13e60c1418684ab2a52157c0ce901d006b010429b402d84d60f44a6987b300260b4c0a48001055a0e0c02e824b013a032400f859f04a622c4230878904ea06141d39011188a11040168449062a1cb406f8b7d01aa1d3c30d8035045a27247a98f3d02363e3a06ac26b07a2004c125801f0b3e11840008c45089200b4129878911620e9c39689c900260a041a040358e9e186c101822d139203544948f0f027a41b480b87db006904f60dc811b2235037e04e824b03ce0aac0c9830d018208640e4407b8ee6149403d85b3025604f42b080df28ad08be043826b0f120aec17b84411681029e125903501820ada01ec2f1282605dc2fb85c524b6004c01e821329de1eec2a7403d88c20bc4bfd87bf007a029c10ec599090212442ed832a814f092c17894c907c21b44a09817707a209acbfd87a10f7e00f43dd848109220cac22285c7096e232443c93cf0542015201ec7bb05e253241f087bf0ee609ac1e8809d0da25feca098445050e0a24128804f067216c409e803d014d042e085805c802f149c2dc85bb002e0874117801305260bdc16c825104b2199c8d8874b032e159a00bc60d0b7616e400b85bb0b725a7434680130525005e009829304960bdc3479401002d08be0cd821d8b7616e4293969d24aa130c009868d06060a4cb8141d78a4e) (ReplayFast.packedGroup 6 0xd4013815900260064003856d004a5644308962700b617540c9817b040200840fc4027800e15b401495d700261b2c013861100b500d60098007069a064caf2402780560064003856d004a5644acd93a5072a0654013403185da0f5c1258209132a255a015c0130032001c2b6966d03ce167c993818903ca2dccbed85d30baa1c5c343805b02b20b1caf684132b6e08c47ae40278822010a010c1cb0679001e003817d2cda4b1c2b695a90c32185c0f785b705f2004c05d8207058d001e013856d004a1864aa887ef0042062400380b30821001e30b856d004a1864aa880270fde062401080070821009e2b680292da6185a011c3bd0f7e124a00cc013000100461f39588801707ac3df82268003002c04b801106a201740e182d3003a0e0c0158027000224f41e7930f0292186c16b81a700461742000c351012e0e0c00e805d0032000416980cd03020e9c1d0806b0f2600c417d8abd05a2416c12a82830112446c4a3827d1ded00c61c182d30f0a0b9c83d822d0096374417d4027812e0b4c12980c925022a3c065807700ea01cc01380bf067d00ae8a0802b1f6650040ea90f30362425a015c1b3037243cc98790968023006400581c3012e0b4c12981e703d253cca78860d0c1e08a4186801d01c600ac023805d070600c4811909723c6479c00880fb093a064c01a8be7008a477c29c8eac808f0f3414c403181660b4c00581e90032070c306809704a608a40f3860f061a0074071802b29e253cc2f5800107c21e1402e8383006205dc0ca8193030a00d4220869b0d3a011429c8053008e1e4c01b81390879014e0a690191e22014c84640478f26011c1c283c306a9011e023837d09360ccc1a9861d1339011e290804709320e04252842d04c60392023c31b07860922022c2f92cc22572018c383003a0f8401882f9014a01140d6816f01721e4c0138471203a0f6c056830f06160c9c3bf85210eb207ea022c1a1073e1cb4b308035a03a021a018c063013612747b080e3263e15841d88be703423b3c023829702aa08fc54d934700c2225428584cf1dda3b1c0e28e66805700740e1860f0c1a53c404b94f303d2079c0008785033a067c0c8940f076201741c187190e56026c0b783eb0abe00443c980c502aa133c2168ed88023425c7d981c521e5002e169801904a600440f381e9005655d4022819d033e0644005840b049e1db404e8083006a183c096850304960bcc0608139127e05543e88e528017002c008802b033a07a40f381e105a600c4025802b002207840f381e9033a002c018812d0232006420581e903ce02cc04e830d00320f84049822b0f8a1e4406180990bbe2c240e985a7193902666398b2f19fe330c38084b501fd024e09b847f068e120425382c3070a1d04380403185a602cc1ed8099073a0904187830101c20c9c09b809c801700440f482d3005601140c8819d2aea079c05987850a72024c04c80310eda0274127830d05f204241f589cb088602bc04f800b0482176c240409f8b4a027a057c5390d4a09042ed847a813f036c3e28137068e114c1b54099861a0b32018c03103a6002c29e80f0812714e400881e9005606440ce81e70032102c041c2d3008a55d405987850eda0274307824f061a0be408483eb1396110c041808b1f9e3f5c0428ecc8117022c0e290c11dce10ec85c4083a21a3bcc7bb8683222100d685190fd038a3ef2015c01103d2079c16980190166094c3c2802b01be17ac30687a925020c340578229006a14e417c8e210106024c1258a0517ea0b4483e807d072e140c2398132812714e4ada8e1900c9020e00c80df0f5200440f3878505a607a43068253061a02cc01585eb015e00d429c82f91c4208a49408083049656d470c8098810714e430681e901260b4403e8472806b08a40f481e7006a04e40aa8561013d00d60f481e707c200d409c81550ac2020c1ed4035827205542b08034806314e41208030815b0e74120832a813743bc7d781c52125021e2b082cb0739014e8e282451f5100c62ed8030805700440f481e705a600641298053010e501c3d682ab0056102a043c0190bd2094c16d801103d2079c18695b500a60be409c80b3010e0b4c3c287ad1c420aac125809f0c1e024c108901d086610a40998195034203e44c6800b0f8a08e2049c24f012604cc0ca809981aa15242a08f451fd607147fb40938f2604dc0b54087802207a40f3805304a60b6c00c83e105a602cc3c280df0bd61ea415581dd049604e4057824f00560be4ada8e21010e01940ca85cd026603f4281408787b607fc041cc41031a14da032c0d101a900ae98f8561057200ac0a240538032183404e840a8023037c00880830352069ca9680190f520b4c05982530f0a026416d8065051a0bcc04993ad0c16021c2b092830136542c0a483570ca603642b0809f00a610d480e409f87b60a7429b409b816606a412981a70f0a024c1eb82b11d4e3c7c066854907b60a7409b40658f0a094c00c80df0022020c04c81a72a5a06a43d482d3072e040404d807700ea047c17380ad063a031c19a8447292e19bc82e85ef00ca41f45aa409b82020b6c511826f0c3606dc0d28e028133069c14a880a8107004416995750136020c140861b02da12c404c85bc810700441699575013636f4701842d062e020a04dc0df00320b4c00887a90166)))) (q (q (ReplayFast.packedGroup 6 0x429c808b01aa1d649f8801b047a01ac1f39057011100c60098029014e14e4043807701aa00c428e8aee80a300a4043800f000201dc25a80a700a2020c23e86d301164f74450888701da13f2028c013001a003c00080730d6200a403b878704a21dc401d80bb0c3a014439c8e45010a14cc3c082650246022410f89b280a300ec05d8073021201ac0078001084e234c41686b1001a08f413f80888077004c1504029804e0032007c00d004e004c00684bd001e4aac12192550a7260a40c18337039a0d349fc81970336064c30d96b92cb63cd411e806b155e0482007c539001a14b406a80870a6614d438e851b00ee029c0078aef0105003e009824304a2048c11982a1007600ba006c08b00e2003c0068085005203bc00087350a3e14e4bd4946501c622d408782e9112e0f5cb98402980ee5d4402888bb00d64d241ec813f00e50036009800f001a021c00e80730052000415080770112020c36d94cb0eae20cc96c806380260bc414782910c8a0adc10f82d705920d44b0f85851c5100a600e807300e2022403b81652de1003e009800d010e01c428f853901760be40408063000201f40468029010a00746d985e7079a003c030966103ea2fd44c64029802651940bf810f13de0f5c01481f703910236009853900e202041a880850112391c03b407d802602ec29c80710a3e003404382f90102018c00084530d520ba430e80a110fe135c0fb8879132a0d4404280772b7a0222031c01305d21dcc16e82cd00e602d403e82d700ee064c0d0827b010a018cbe2407d85d216dc2da82a9009e38d40d1819d05660bea032c01305120a1c15b804f0b6e0b5a006c0130ad614e40068059812e0b3a006c56b0a7203540538071000203bc97180bb00ee004c00680318542020a010c01700c9006e009802101fa079c0f480310272006c02c800107b20b7202cc021002603f40f3803103d204e4066801b803a004c1eb8101025a025400d80ad00fa0234718823700b103f6010802d00da0004066c0dd0bb603da036c01d07ae01b2016c01d00260f5c02b80950c3616e400d4021822a04640108001000a009cbfc83d701ee01e42f080cd015a03f41778187005a3edc2178f808233004c19b4115802e566a04ac057025a0f5c04a82c7041e097c191409f921a214465d87c5013e177c089c0f70f7601e406e8527002e516406180cb89c2029200bc0050c16005a04fc90d0d5a1f1465d8c250f2a1eec07b809f0cd208aa031c0410195006600c806280c30064030411180321562022c0190089010e00c8042806b006401a40238032008a005c0190015043e00c8160804b0064012403d803200f2053c019014d02f600c80bc821700640a841098032058a03cc01900f1041e00c816881ff006409740fd8032091a07dc019021d015600c805481bb006406e40f980320d2a07bc01903f103c600c817a81df00640fe40ed8032073a040c0190101039e00c869e81cb006428440e3803215da070c0191c29037e00c905081b700645e340d580321552069c0190a99034600c8530819b006428340cb80321402064c0190791031e00c8308818b006411140c180325a4a05fc0190a2502ee00c84dc8173006426c40b38032104a057c019081d02b600c8410814b00645a4409f8032362204ec0191925026e00c8d76813300646c9409780321822049c01908dd023e00c844a811700642184089803210aa043c0190835021600c841881070064202407780320f7a039c019077901c600c83ae80d700641c5406980322b22033c0191a7d01963a5913701a6049c1524047808e0d42031c4970f7e1372030c3bd058210aa02fc0c3076e121a029c4870656122cba8848080971dcc01381010e0a012c17f8975024a278a028c5a32b5d012e1eb89dd100601c2000c05300c20f5402f800106d601440e9804b06dd018610087c70001017e301800480bb01a4a0740538f420802025c2a306fd01160c282710675010e020838b07860ef201fc24309d100d606e892b03f100ae30c966f0c3500a634b826d04d22542013c6010009001e09d80068043004c003c021000e14640cf81e703d20014306860f0c02180c0fc8201005201f401385d72e2a00aa013c08f06060c34ada8027247e051a014c00700421464002860d0c1e180430182b7005200ac12e8302805708040fc819f08a253c40134029a8525b642eb4007829e001430181f9000e067400286012aea0084014860d0c1e180c0cf802b005201e40bd82010f0212d401a85e1007e132426784cd1b5a3bbc7968391071e14ec2a185550426237a01fc5930bc212d43c0853b0a8615042aa91091d4a3cac10986d707220e3c269951e806b017c01a841103d900d602f8035221a022ca788fce806b132c20881c6805708040a9802b21fa480c791808523f100ae0ae854123e9001e0028021005218343018411000d00a6b7096610bad009e06a8065099215042a4903e804b05ec2ae87bf083611f42024021831200140c8860d0c0600840fc80ef000d0086002860117ce00140c886f50c1a183c30180ef02f2019c0fc817b048e14342a28fc6800f05e417a40058f0e001c2b681e903ce59b40128013004200fc29680050f2e0c3417c4021806a00ac00c80070ada0094ac880292cda575c0138159004210440bc813503220bd40fc4021acda) (q (ReplayFast.packedGroup 6 0x16ec0b981670b6e002c0f38035000a182c3dd801101ee1f1417489dd1d76003404e80fb07ae012401d80010bc2115406c81770d7a0ac201dc0130486002401e40358f76004400589dd07ae0124357803302e60ba400681f7008216ec06d81070f8a019c2ee8795122620ac13f80a480670044009800b03ce27749c983b5079a0f5c16b800100f203c4011c0170f761f1402480e90149005e25a83e70f02000c01182130dae113c35882652f022472005c0130022079c01982d7000200d43dd800b0bc2177c060959b020d002e00981e700660b5c00080350d5a1eec005801106a201e406280f1096a185c2f5803b01826194acd8057006e0374024972b002d00ee02080c507c62444bb6803b020d00d600981e70066002c008835100f20b8c1f180f10c2e17ac09480030ec21b5c3d2891d10a24e1401183d7035205dc95380d08023004406182790f8a000a019c0110b7600cc13c80e08067079c2db816702da05cc75d807900160f8c0628037015e0a6a018c635056e3742017c01304860734c2881010662139434284bb00b60c0c1d484ab04ba0adc16b81a70afa00ca014c2a91e69007e009834d03364ce200ec01305d20734c32812d005238d42dd85b9009e007405a869509ca41143b88940803b004c05a803e802f14842e140118026004400187bf05fa03c436b8017054211143ae801d090217cc01783f129de4e34490891d0016236442888e1003e00dc5038063043a00d2017c01101a10076013803707e6270a00bc01100061efc00c801d002e008a00ec0f1002200bc00084b50032000c3df801d00f210e4ab68102805f006400187bf05fa00bc011801d006201e402f875f0bf2343c21c402f80061efc00bd3810871004607880110f8a01543dd80170002029400986a70c3a1f143dd80412702012400e833700f2033c04d4017802600443e280550d4e00bc3dd80410e7a211c6f581070182042c03c80fb0782012400b809f05ce2354470809902722d042268ffb014900be00887c50f76015401b80270136037c017806927020292017c7c50f7600dc013809b003a00c403c80f30001004600987c50f76010439e828f05220a8407882b701320044024801d00f20b840218037005e242c92e80ca80871f143bd88e11022235497a8851008a044a008c7bb0f8a026439e8043006e238446a92f510a20114083810b002201e2022c0130082211cbbe8001009a0302021c2fd00261f143dd8027013609d402180f71a5617ac30c86170b6e0b1a021c013042a4fcc2d8861b0e2604ac163403b804e00da018c013039a0b74a0b80370b621a34114402f8026000c013810700fe00040e682d7016e15e42db82f68053004c0e680970c25008625884ab2b31007e02f848711ee10e2007c0b50026629c01f400d82520ca2001c00d01a600a4049801f0706003c3a5808b011e0dcc00180210a4a16c4a2884250516186c0cc93db1ce90086009808b001a034c0148093003e0e0c007808f06e6013405e896709e602cc84740038116003406980290126007c0358737011e0084021800f00061464038802f095a021a017c0130e9616c4a2882e702560c32014c00d01a6022c04780c7004b004c07f400f801e008600e800d01a5003e009800d001e034c1e6835100ba1a2408280a2803f004c0968046801f02ec035800d011e0b7c039836d10820222006c08b006201ac39b8025010e1d640068071001e0214170866b0111003603b8013001e00c40358025001a024c010808304a20a2400f969d02ee00bc1a7828705422f9c05d82e51682000416386a905260424ac38028805f00c4035800f010a087c04480ed04ce1b6c1fd93bd1ab1007e009802f0ee20a2412884c3097a13042e789f3046609dc1438127003e0adc058810c805f1dc42b690370d950086009803100d6009404380210176238446a88c7297601cc19b80210176009404388e125b21b4c30f800f010a1e0400084b50d5200bc3f14021802600340498527004a021c00780850e96304c000803b00e6005c01085630abe0b9c0548170807712d4369861f0f020994358837a80630094043800f010a003404980770076020c022811500e600c438692df063d00c601280a700ee021c01d808300621684577404580ee0094043803b010600c42d0807102221484577403b80260034049812d0202009401885b9088e16ec03b800f010a1e04128828905423f2c1a782c7017601c404484ed043e0a4c30e84b904ce1b6c03986ab29264dca018c013001a024cacc94590a5200ec0418251045200c201dc077001a024c080812d226e01c40128087001e0214ba184b9116e045a018c013054256ca017c267011100a6035808500e60324a1f402580ee15ac0078085001a024c19780b9004e619403880e5057a0222007c00d0126003c503801d017601cc30e86ab00ee009c014400f80ee003c00e8073004a02ec355861d005301c44ce8088804b004c0068093004a04b41e6867512d601140a7820d012200ba012c013001e0074030808900e60034049804d00021ac40888077011601c40358377012e267473e970d1cc9003e178800d01262dcc29397fb031217ac39c85d700e6022403584b300ee1b6c07694cb106220dc41386c92bd613f405d803b0049003601880bb0c3a0144006859f010a00a4043851d001e) (ReplayFast.packedGroup 4 0x3e2f08016801b004c00580270012454c21b8435236e474412d96b9058e186a001c04100061efc1628013001608f402080030f7e00340038417085e006c0569152801b004c0e6978d0589002e00687bb0032004417481010016003400780010ee60904020810701b601fc48581db0f8a019c04e83a3079a02aa00cc0190019003e006800f0033004407b80dd0f761f1401280d70139003e008800b001a010402580490d5e03dc06e83f901e10036006800101f2004c001800b002203dc06e87bf01e20404007891d25ea014cb7a80ff05d60f340bb8156801f004c00187bf039a0fcc368844500ca0a84007400d8026000c1f980f701ba1efc2fb88cb116e1f549b889230da2111415097270031002e00580c100161eec08387c500820034000892d0be200da005c00d000203dc00580dc801b004c02c400b80061efc08888cb0faa248c245800307e6084cc2f4009806616dc0b985bb02da00340018213006a002400080111d7603dc06e87bf00f2033424583e91255002601a80330b76079c008806d002600cc0b9800b02da004483e81cd0b7600240379705060500d6009803302da16ec0b985b7001600143058035048600f4bc6800920fa004201ac00d006605b40b985b70016000400880f113ba3aec03c83b507ae005a006c03302da))) (q (ReplayFast.packedGroup 3 0x5400e8e35071202bc56f82b7060e013c05a84e5005e00ac03d400180020f34001807907ce001406e83d7076a619405f80f101d6005a002c003004e001c0088115001600040788079000a0ed401140058016001400180112b36183408a812d1b02374403a82fb03ae086a005c013000a000c008959b0c160404293812d1c62090cc28834d002a007c05a8029055d000e0058003000f1ce40084003815a004c005807907ce03dc0088003000a009c004800d000e183c306824330a20d3425e81412b2206841bc9128801b004c005807907ce03c407b8011000600140138009001a006c0078001069a12f4a9683790b11) (q (ReplayFast.packedGroup 2 0x16e40008007001600340da8351005a360403a821b14da3d942b3400d80060014000800730ca527417d87250e3e1cac30680e7017e4132005c01304860734c2880f50071001e0098001000616e4096800500120bdc0188635009a00741c482168003004c00185b9025a001400483cd0002090c0e69851009a) (ReplayFast.packedGroup 1 0x22004c0018001025a4c7c1738009004238d402740018026000c09680050202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36884 : (runProg 6 (evenMask 217) (s36884,get4 s36884 0) p36884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7072,(R u1 Z4 1)⟩,⟨Z888,Z4708,Z7754,Z888⟩,⟨(R u15 Z1570 15),Z5471,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u112 Z2428 112),Z6193,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z175,Z3680,Z7228,Z175⟩,⟨Z1100,(R Z5142 u103 103),Z1100,Z1100⟩,⟨Z1789,Z5576,Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6533,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3860,Z7363,(R u1 Z401 1)⟩,⟨Z1300,(R Z5234 u87 87),Z1300,Z1300⟩,⟨Z2033,(R Z5730 u103 103),Z2033,Z2033⟩,⟨(R u57 Z2919 57),Z6794,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4310,(R Z7574 u110 110),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),(R Z5360 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2220,(R Z5857 u124 124),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6937,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z7123,(R u65 Z27 65)⟩,⟨Z922,Z4729,(R Z7819 u110 110),Z922⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5500 u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6298,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3721,Z7252,Z228⟩,⟨Z1123,Z5163,Z1123,Z1123⟩,⟨(R u68 Z1851 68),Z5663,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z6585 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3884,(R Z7407 u110 110),(R Z465 u14 14)⟩,⟨Z1334,(R Z5280 u87 87),Z1334,Z1334⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6843,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4420,Z7637,(R u78 Z692 78)⟩,⟨Z1476,Z5381,Z1476,Z1476⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨Z3211,Z6973,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,(R Z7159 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z5077 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),(R Z5532 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨(R u15 Z301 15),Z3746,(R Z7279 u110 110),(R u15 Z301 15)⟩,⟨(R u32 Z1184 32),(R Z5187 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u117 Z1914 117),Z5683,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z6714,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4174,(R Z7440 u110 110),(R Z540 u79 79)⟩,⟨Z1368,(R (R Z5307 u87 87) u124 124),Z1368,Z1368⟩,⟨Z2147,Z5788,Z2147,Z2147⟩,⟨(R u57 Z2955 57),Z6892,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4542 u103 103) u124 124),Z7675,(R u15 Z714 15)⟩,⟨Z1509,(R Z5409 u124 124),Z1509,Z1509⟩,⟨Z2299,Z6042,Z2299,Z2299⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7001,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3632,Z7194,(R u4 Z158 4)⟩,⟨Z1023,Z5109,Z1023,Z1023⟩,⟨Z1744,Z5553,Z1744,Z1744⟩,⟨(R (R u116 Z2713 116) u124 124),Z6462,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3803,Z7333,(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z5211 u87 87) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1966,(R Z5708 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z6756,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4246 u87 87),(R Z7483 u110 110),(R u68 Z574 68)⟩,⟨Z1389,Z5326,Z1389,Z1389⟩,⟨(R Z2184 u110 110),Z5816,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3012 57),(R Z6913 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,Z4632,Z7715,Z758⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨Z2365,Z6114,Z2365,Z2365⟩,⟨Z3355,Z7038,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z7077,(R u1 Z14 1)⟩,⟨Z895,(R Z4712 u124 124),Z7760,Z895⟩,⟨Z1592,(R Z5478 u124 124),Z1592,Z1592⟩,⟨(R (R Z2453 u79 79) u103 103),Z6206,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z182 1),Z3686,(R Z7234 u110 110),(R u1 Z182 1)⟩,⟨Z1107,(R Z5147 u103 103),Z1107,Z1107⟩,⟨(R Z1814 u103 103),Z5580,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),Z6541,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,Z7371,(R u65 Z421 65)⟩,⟨Z1311,(R (R Z5255 u87 87) u124 124),Z1311,Z1311⟩,⟨(R Z2055 u48 48),(R Z5742 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2926 57),Z6819,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4336,Z7582,(R u78 Z635 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5365 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2224,(R Z5861 u124 124),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6941,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z7131,(R u65 Z31 65)⟩,⟨Z940,(R Z5059 u87 87),(R Z7843 u110 110),Z940⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5505,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6310,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3726,Z7258,(R Z253 u14 14)⟩,⟨Z1127,(R Z5169 u124 124),Z1127,Z1127⟩,⟨(R u68 Z1859 68),Z5668,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6610,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4124 u87 87),Z7420,(R u78 Z478 78)⟩,⟨Z1338,(R Z5286 u87 87),Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2943 121),Z6853,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4496,Z7644,(R (R u78 Z701 78) u110 110)⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨(R Z2264 u48 48),Z5986,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3256,Z6982,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,Z7178,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z5084,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R Z5537 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z6402,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3775,(R Z7287 u110 110),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1195,(R Z5191 u124 124),Z1195,Z1195⟩,⟨Z1935,Z5694,Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z6722,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4186,Z7450,(R Z545 u79 79)⟩,⟨Z1374,(R (R Z5311 u87 87) u124 124),Z1374,Z1374⟩,⟨Z2154,Z5794,Z2154,Z2154⟩,⟨(R u121 Z2979 121),Z6898,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4552 u103 103),Z7694,(R u15 Z718 15)⟩,⟨Z1518,Z5413,Z1518,Z1518⟩,⟨Z2320,Z6061,Z2320,Z2320⟩,⟨(R u64 (R u32 Z3282 32) 64),(R Z7005 u110 110),(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,(R Z7198 u110 110),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z5113,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1755,Z5557,Z1755,Z1755⟩,⟨(R (R u116 Z2717 116) u124 124),Z6493,(R (R u116 Z2717 116) u124 124),(R (R u116 Z2717 116) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3809,Z7338,(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),(R (R Z5219 u87 87) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1974 u110 110),(R Z5716 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2882 u52 52),Z6761,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z583 68),Z4266,Z7504,(R u68 Z583 68)⟩,⟨Z1393,Z5331,Z1393,Z1393⟩,⟨(R Z2188 u110 110),Z5827,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3036 121),Z6921,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4643,Z7724,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1557 32),(R Z5451 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6133,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3373,Z7045,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7089,(R u1 Z18 1)⟩,⟨Z903,Z4716,(R Z7772 u110 110),Z903⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5483,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2498 112),Z6253,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3691,Z7241,(R u65 Z207 65)⟩,⟨Z1114,Z5153,Z1114,Z1114⟩,⟨Z1818,(R Z5584 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R Z7384 u110 110),(R u65 Z428 65)⟩,⟨Z1320,(R (R Z5264 u87 87) u103 103),Z1320,Z1320⟩,⟨(R u112 Z2071 112),(R (R Z5747 u103 103) u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2930 121),Z6829,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4358 u124 124),Z7594,(R u78 Z679 78)⟩,⟨Z1455,(R Z5372 u103 103),Z1455,Z1455⟩,⟨Z2232,(R Z5866 u124 124),Z2232,Z2232⟩,⟨(R u64 Z3172 64),Z6949,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,Z7137,(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,(R Z5065 u87 87),Z945,Z945⟩,⟨(R u32 Z1623 32),(R Z5521 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2582 u52 52),Z6326,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u78 Z263 78),Z3733,Z7262,(R u78 Z263 78)⟩,⟨Z1137,Z5179,Z1137,Z1137⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5672,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2763 53),(R Z6638 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z4144,Z7427,Z493⟩,⟨Z1346,(R Z5290 u87 87),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z5777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4506,(R Z7648 u110 110),(R u15 Z706 15)⟩,⟨Z1498,(R Z5394 u124 124),Z1498,Z1498⟩,⟨(R u112 Z2269 112),Z6002,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3260 u128 128),Z6987,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3591,Z7182,(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z5096,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,Z5542,Z1724,Z1724⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z339 4),Z3782,Z7298,(R u4 Z339 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5197 u87 87) u103 103),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1942,Z5698,Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z6740,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4208 u87 87),Z7456,(R u4 Z554 4)⟩,⟨Z1378,(R Z5316 u103 103),Z1378,Z1378⟩,⟨Z2164,Z5805,Z2164,Z2164⟩,⟨(R Z2998 u124 124),Z6905,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u15 Z722 15),Z4584,(R Z7701 u110 110),(R u15 Z722 15)⟩,⟨(R u78 Z1534 78),Z5417,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2342 u110 110),Z6070,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,Z7013,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,(R Z7211 u110 110),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z5129,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1763,Z5562,Z1763,Z1763⟩,⟨(R u53 Z2724 53),Z6498,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3833,Z7348,(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R Z5225 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1984,(R Z5721 u103 103),Z1984,Z1984⟩,⟨(R u116 Z2897 116),Z6773,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z590 68),Z4282,Z7516,(R u68 Z590 68)⟩,⟨Z1398,Z5336,Z1398,Z1398⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨(R u121 Z3040 121),Z6925,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R Z7737 u110 110),(R u65 Z845 65)⟩,⟨(R u32 Z1562 32),(R Z5456 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u15 Z2414 15),Z6146,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3382,Z7053,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7118,(R u65 Z23 65)⟩,⟨Z914,(R Z4723 u124 124),Z7800,Z914⟩,⟨(R u32 Z1611 32),Z5495,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6270,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3713,Z7245,(R u65 Z214 65)⟩,⟨Z1119,Z5157,Z1119,Z1119⟩,⟨(R u4 Z1831 4),(R Z5654 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z6557,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,Z3880,Z7399,Z440⟩,⟨Z1328,(R (R Z5274 u87 87) u124 124),Z1328,Z1328⟩,⟨(R Z2079 u103 103),(R Z5752 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2934 121),(R Z6835 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4368,(R Z7601 u110 110),(R u78 Z684 78)⟩,⟨Z1471,Z5377,Z1471,Z1471⟩,⟨Z2238,(R Z5870 u124 124),Z2238,Z2238⟩,⟨(R Z3206 u128 128),(R Z6967 u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3543,(R Z7141 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z5071 u87 87),Z967,Z967⟩,⟨(R u32 Z1627 32),Z5527,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 Z2600 116),Z6358,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨Z277,Z3739,(R Z7268 u110 110),Z277⟩,⟨Z1153,Z5183,Z1153,Z1153⟩,⟨(R u53 Z1885 53),(R Z5677 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),Z6662,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z522,Z4158,Z7434,Z522⟩,⟨Z1363,(R Z5302 u87 87),Z1363,Z1363⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨(R u57 Z2951 57),Z6885,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4512,Z7657,(R u15 Z710 15)⟩,⟨(R u32 Z1502 32),(R Z5405 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2279 112),Z6030,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u64 Z3266 64),Z6994,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,Z7190,(R u4 Z154 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5104 u103 103),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1736,(R Z5548 u124 124),Z1736,Z1736⟩,⟨(R u116 Z2698 116),Z6453,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3789,Z7302,(R u4 Z346 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5205 u87 87) u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6752,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4230 u87 87),Z7463,(R u4 Z561 4)⟩,⟨Z1385,Z5322,Z1385,Z1385⟩,⟨Z2177,(R Z5811 u124 124),Z2177,Z2177⟩,⟨(R u57 Z3002 57),Z6909,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4612 u124 124),(R Z7708 u110 110),(R u15 Z728 15)⟩,⟨Z1544,Z5425,Z1544,Z1544⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨Z3341,(R Z7027 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,Z7218,(R u68 Z171 68)⟩,⟨Z1088,(R Z5135 u124 124),Z1088,Z1088⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨(R u53 Z2731 53),(R Z6517 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z387,Z3841,Z7355,Z387⟩,⟨(R u121 Z1280 121),(R Z5230 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨(R Z2909 u128 128),Z6784,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4304 u124 124),Z7541,(R u15 Z612 15)⟩,⟨Z1409,(R Z5352 u103 103),Z1409,Z1409⟩,⟨Z2212,Z5837,Z2212,Z2212⟩,⟨(R Z3076 u52 52),Z6929,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z877,(R Z4700 u124 124),(R Z7744 u110 110),Z877⟩,⟨Z1566,(R Z5462 u103 103),Z1566,Z1566⟩,⟨Z2418,Z6170,Z2418,Z2418⟩,⟨Z3415,(R Z7064 u110 110),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,Z7073,(R u1 Z9 1)⟩,⟨Z891,(R Z4709 u124 124),(R Z7755 u110 110),Z891⟩,⟨Z1571,Z5473,Z1571,Z1571⟩,⟨(R u112 Z2430 112),Z6194,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3682,Z7229,(R u1 Z176 1)⟩,⟨Z1101,(R Z5144 u103 103),Z1101,Z1101⟩,⟨Z1790,Z5577,Z1790,Z1790⟩,⟨(R u117 Z2738 117),Z6534,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3861,Z7365,(R u1 Z404 1)⟩,⟨Z1302,(R Z5248 u87 87),Z1302,Z1302⟩,⟨Z2042,(R Z5731 u103 103),Z2042,Z2042⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4311,Z7575,(R u78 Z632 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5361,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2221,Z5858,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6938,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7124 u110 110),(R u65 Z28 65)⟩,⟨Z928,Z4730,(R Z7823 u110 110),Z928⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5501,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6302,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3722,(R Z7253 u110 110),(R Z249 u14 14)⟩,⟨Z1124,Z5164,Z1124,Z1124⟩,⟨(R u68 Z1853 68),Z5664,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6602,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3885,Z7408,(R Z466 u14 14)⟩,⟨Z1335,(R Z5281 u87 87),Z1335,Z1335⟩,⟨(R u57 Z2102 57),Z5762,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),(R Z6844 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4472 u103 103),(R Z7639 u110 110),(R u78 Z695 78)⟩,⟨Z1479,Z5382,Z1479,Z1479⟩,⟨Z2244,Z5966,Z2244,Z2244⟩,⟨(R u64 Z3221 64),Z6974,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,Z7173,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z5078,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),(R Z5533 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6378,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z304,Z3749,Z7280,Z304⟩,⟨Z1186,Z5188,Z1186,Z1186⟩,⟨(R u117 Z1917 117),(R Z5684 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2788 117),Z6716,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4178 u124 124),Z7441,(R Z541 u79 79)⟩,⟨Z1370,(R Z5308 u87 87),Z1370,Z1370⟩,⟨Z2148,Z5790,Z2148,Z2148⟩,⟨(R u57 Z2956 57),Z6893,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4544 u103 103) u124 124),Z7688,(R u15 Z715 15)⟩,⟨(R u32 Z1511 32),Z5410,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2316,Z6046,Z2316,Z2316⟩,⟨(R u64 Z3275 64),Z7002,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,Z7195,(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),Z5110,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1746,Z5554,Z1746,Z1746⟩,⟨(R (R u116 Z2714 116) u124 124),Z6470,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3805,Z7334,(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5213 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1971 u110 110),(R Z5713 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2859,Z6757,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R Z4248 u87 87),Z7501,(R u68 Z577 68)⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨(R Z2185 u110 110),Z5824,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3013 57),Z6914,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4638 u124 124),(R Z7719 u110 110),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1554 32),Z5444,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6126,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,(R Z7078 u110 110),(R u1 Z15 1)⟩,⟨Z897,Z4713,(R Z7763 u110 110),Z897⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5479,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2485 112),Z6210,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3688,Z7235,(R u1 Z186 1)⟩,⟨Z1108,Z5148,Z1108,Z1108⟩,⟨Z1815,(R Z5581 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z6542,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,Z7372,(R u65 Z422 65)⟩,⟨Z1315,(R Z5256 u87 87),Z1315,Z1315⟩,⟨(R Z2056 u48 48),(R Z5743 u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z6821,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z644,Z4340,(R Z7584 u110 110),Z644⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5369 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2225,Z5862,Z2225,Z2225⟩,⟨Z3158,(R Z6942 u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7132,(R u65 Z32 65)⟩,⟨Z941,(R Z5061 u87 87),Z941,Z941⟩,⟨(R u32 Z1620 32),(R Z5506 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6314,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3729,Z7259,(R Z254 u14 14)⟩,⟨Z1128,Z5170,Z1128,Z1128⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5669 u124 124),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2760 53),(R Z6614 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z479 78),Z4126,Z7423,(R u78 Z479 78)⟩,⟨Z1339,(R Z5287 u87 87),Z1339,Z1339⟩,⟨(R u121 Z2119 121),Z5767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),Z6857,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4502 u124 124),Z7645,(R (R u78 Z702 78) u110 110)⟩,⟨Z1495,Z5389,Z1495,Z1495⟩,⟨Z2266,Z5989,Z2266,Z2266⟩,⟨Z3257,Z6983,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3578,Z7179,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z5085 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,(R Z5538 u103 103),Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z6406,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3776,Z7295,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u32 Z1197 32),Z5192,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1937,(R Z5695 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6725,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z4188,Z7453,Z546⟩,⟨Z1375,(R Z5312 u87 87),Z1375,Z1375⟩,⟨Z2157,Z5795,Z2157,Z2157⟩,⟨(R u121 Z2980 121),Z6901,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4566,Z7697,(R u15 Z719 15)⟩,⟨Z1531,Z5414,Z1531,Z1531⟩,⟨Z2321,Z6062,Z2321,Z2321⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,Z7199,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z5114,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1760,Z5558,Z1760,Z1760⟩,⟨(R (R u116 Z2718 116) u124 124),Z6494,(R (R u116 Z2718 116) u124 124),(R (R u116 Z2718 116) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,(R Z7339 u110 110),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R Z5220 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u110 110),(R Z5717 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2891 116),Z6767,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4272 u103 103),(R Z7508 u110 110),(R u68 Z586 68)⟩,⟨Z1394,Z5332,Z1394,Z1394⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6922,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R Z7727 u110 110),(R u1 Z814 1)⟩,⟨(R u32 Z1558 32),Z5452,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨Z3375,Z7048,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7107,(R u65 Z20 65)⟩,⟨Z908,Z4720,(R Z7778 u110 110),Z908⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5484,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6254,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z7242,(R u65 Z208 65)⟩,⟨Z1115,(R Z5154 u124 124),Z1115,Z1115⟩,⟨(R u4 Z1822 4),(R Z5585 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R Z7388 u110 110),(R u65 Z430 65)⟩,⟨Z1322,(R (R (R Z5265 u87 87) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2072,(R Z5748 u103 103),Z2072,Z2072⟩,⟨(R u121 Z2931 121),Z6831,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4360 u124 124),Z7598,(R u78 Z680 78)⟩,⟨Z1458,Z5373,Z1458,Z1458⟩,⟨Z2233,(R Z5867 u124 124),Z2233,Z2233⟩,⟨(R u64 Z3174 64),Z6956,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3539,Z7138,(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R Z5067 u87 87),Z958,Z958⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5522,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2585,Z6330,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z268 78),Z3735,Z7265,(R u78 Z268 78)⟩,⟨Z1146,(R Z5180 u124 124),Z1146,Z1146⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z6642,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4148 u103 103),Z7428,(R u15 Z500 15)⟩,⟨Z1347,(R Z5299 u87 87),Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z5778,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z6871,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4507,Z7649,(R u15 Z707 15)⟩,⟨Z1499,Z5395,Z1499,Z1499⟩,⟨Z2272,Z6006,Z2272,Z2272⟩,⟨(R Z3261 u128 128),(R Z6988 u110 110),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3593,(R Z7184 u110 110),(R u4 Z149 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5099 u124 124),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1729,Z5543,Z1729,Z1729⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3783,Z7299,(R u4 Z340 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5198 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1944,Z5700,Z1944,Z1944⟩,⟨(R u53 Z2818 53),Z6742,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4212 u87 87) u103 103),(R Z7457 u110 110),(R u4 Z555 4)⟩,⟨Z1379,Z5317,Z1379,Z1379⟩,⟨Z2166,Z5806,Z2166,Z2166⟩,⟨Z2999,Z6906,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z723 15),Z4588,Z7702,(R u15 Z723 15)⟩,⟨Z1535,(R Z5420 u103 103),Z1535,Z1535⟩,⟨(R Z2344 u110 110),Z6074,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3335,(R Z7018 u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,Z7212,(R u68 Z168 68)⟩,⟨(R Z1070 u87 87),Z5130,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1764,(R Z5563 u124 124),Z1764,Z1764⟩,⟨(R u53 Z2725 53),Z6502,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3835,(R Z7349 u110 110),(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R Z5226 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1986,(R (R Z5722 u103 103) u124 124),Z1986,Z1986⟩,⟨(R u116 Z2898 116),(R Z6775 u110 110),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,Z7525,(R u68 Z592 68)⟩,⟨(R u32 Z1401 32),(R Z5337 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨(R u121 Z3041 121),Z6926,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4688,Z7738,(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5458 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2415,Z6150,Z2415,Z2415⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7119,(R u65 Z24 65)⟩,⟨Z915,(R Z4724 u124 124),Z7803,Z915⟩,⟨(R u32 Z1612 32),(R Z5496 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6274,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3716,Z7248,(R u65 Z218 65)⟩,⟨Z1120,Z5159,Z1120,Z1120⟩,⟨(R u4 Z1833 4),(R Z5659 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z6558,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3881,Z7400,(R Z461 u14 14)⟩,⟨Z1329,(R Z5275 u87 87),Z1329,Z1329⟩,⟨Z2083,Z5753,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4410 u124 124),Z7633,(R u78 Z686 78)⟩,⟨Z1472,Z5378,Z1472,Z1472⟩,⟨Z2239,Z5871,Z2239,Z2239⟩,⟨(R (R Z3207 u110 110) u128 128),Z6968,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,Z7146,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u87 87),(R Z5072 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1659,(R Z5529 u124 124),Z1659,Z1659⟩,⟨(R u116 Z2601 116),Z6361,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨Z281,Z3741,Z7269,Z281⟩,⟨Z1154,(R Z5184 u124 124),Z1154,Z1154⟩,⟨(R u117 Z1903 117),Z5678,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z6674 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z523,Z4160,Z7435,Z523⟩,⟨Z1364,(R Z5303 u87 87),Z1364,Z1364⟩,⟨Z2137,Z5785,Z2137,Z2137⟩,⟨(R u57 Z2952 57),Z6886,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4520 u103 103),Z7661,(R u15 Z711 15)⟩,⟨(R u32 Z1504 32),Z5406,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2281 112),Z6033,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6995,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7191,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z5105,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1738,Z5549,Z1738,Z1738⟩,⟨(R u116 Z2699 116),Z6454,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3791,(R Z7303 u110 110),(R u4 Z347 4)⟩,⟨(R Z1234 u96 96),(R Z5206 u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1957,(R Z5705 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z6753,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4236 u87 87),(R Z7464 u110 110),(R u4 Z563 4)⟩,⟨Z1386,Z5323,Z1386,Z1386⟩,⟨Z2178,Z5812,Z2178,Z2178⟩,⟨(R u57 Z3003 57),Z6910,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4613,Z7712,(R u15 Z729 15)⟩,⟨(R u78 Z1545 78),Z5427,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2353,Z6102,Z2353,Z2353⟩,⟨Z3351,Z7028,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3674,Z7221,(R u68 Z172 68)⟩,⟨Z1090,Z5136,Z1090,Z1090⟩,⟨Z1776,Z5573,Z1776,Z1776⟩,⟨(R u53 Z2732 53),(R Z6518 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,Z7356,(R u1 Z389 1)⟩,⟨Z1282,(R Z5231 u87 87),Z1282,Z1282⟩,⟨Z2002,(R Z5727 u103 103),Z2002,Z2002⟩,⟨(R u57 Z2916 57),Z6785,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4306,(R Z7542 u110 110),(R u15 Z613 15)⟩,⟨(R u32 Z1412 32),Z5353,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2215,Z5853,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6934,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z882,Z4702,Z7745,Z882⟩,⟨(R u15 Z1567 15),Z5467,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2419 15),Z6174,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3417,Z7068,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7074,(R u1 Z12 1)⟩,⟨Z892,(R Z4710 u124 124),Z7756,Z892⟩,⟨(R u15 Z1572 15),Z5475,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2433 112),Z6197,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3683,Z7230,(R u1 Z180 1)⟩,⟨Z1104,(R (R Z5145 u103 103) u124 124),Z1104,Z1104⟩,⟨Z1791,(R Z5578 u124 124),Z1791,Z1791⟩,⟨(R u117 Z2739 117),Z6537,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R Z7366 u110 110),(R u65 Z415 65)⟩,⟨Z1305,(R Z5249 u87 87),Z1305,Z1305⟩,⟨(R Z2052 u48 48),(R (R Z5740 u103 103) u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2921 57),Z6800,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4312,Z7578,(R u78 Z633 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5362,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2222,Z5859,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6939,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7128,(R u65 Z29 65)⟩,⟨Z935,Z4732,(R Z7827 u110 110),Z935⟩,⟨(R u32 Z1617 32),(R Z5503 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6306,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3724,Z7254,(R Z250 u14 14)⟩,⟨Z1125,Z5166,Z1125,Z1125⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5666,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2757 53),Z6605,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3886,Z7412,(R u78 Z472 78)⟩,⟨Z1336,(R (R Z5282 u87 87) u124 124),Z1336,Z1336⟩,⟨(R u121 Z2112 121),Z5764,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2941 121),Z6845,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4477,Z7640,(R u78 Z699 78)⟩,⟨Z1481,Z5386,Z1481,Z1481⟩,⟨Z2245,Z5970,Z2245,Z2245⟩,⟨Z3237,Z6976,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7176,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z5080,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),(R Z5534 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z6386 u110 110),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3756,(R Z7283 u110 110),(R (R Z328 u79 79) u87 87)⟩,⟨(R u32 Z1187 32),Z5189,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1919 u103 103),Z5685,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2789 117),Z6719,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,Z4182,Z7444,Z543⟩,⟨Z1372,(R Z5309 u87 87),Z1372,Z1372⟩,⟨Z2149,Z5792,Z2149,Z2149⟩,⟨(R u121 Z2977 121),Z6896,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4546 u103 103),Z7691,(R u15 Z716 15)⟩,⟨(R u32 Z1513 32),Z5411,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2318,Z6050,Z2318,Z2318⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7003,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,Z7196,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z5111,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1749,Z5555,Z1749,Z1749⟩,⟨(R u116 Z2715 116),Z6481,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3806,Z7335,(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),(R Z5214 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1972 u110 110),(R (R Z5714 u103 103) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u64 Z2873 64),Z6758,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4252 u87 87),Z7502,(R u68 Z580 68)⟩,⟨Z1391,(R Z5329 u103 103),Z1391,Z1391⟩,⟨Z2186,(R Z5825 u124 124),Z2186,Z2186⟩,⟨(R u57 Z3014 57),Z6917,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4640 u124 124),Z7720,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1555 32),Z5445,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6129,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3359,Z7043,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7079,(R u1 Z16 1)⟩,⟨Z899,Z4714,Z7769,Z899⟩,⟨(R (R Z1601 u87 87) u96 96),Z5480,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 Z2487 112),Z6234,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3689,Z7238,(R u65 Z202 65)⟩,⟨Z1110,Z5149,Z1110,Z1110⟩,⟨(R Z1816 u103 103),Z5582,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z6545,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R Z7373 u110 110),(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5259 u87 87) u103 103),Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R (R Z5744 u103 103) u124 124),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2928 57),Z6823,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,Z4346,Z7585,Z645⟩,⟨Z1447,(R (R Z5370 u103 103) u124 124),Z1447,Z1447⟩,⟨Z2226,(R Z5863 u124 124),Z2226,Z2226⟩,⟨(R u64 Z3170 64),Z6943,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R Z7133 u110 110),(R u65 Z33 65)⟩,⟨Z942,(R Z5063 u87 87),Z942,Z942⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5507 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2560,Z6318,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z256 78),Z3730,Z7260,(R u78 Z256 78)⟩,⟨Z1134,Z5171,Z1134,Z1134⟩,⟨(R u68 Z1862 68),Z5670,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6618,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4128,Z7424,(R u78 Z485 78)⟩,⟨Z1340,(R Z5288 u87 87),Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z5775,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),Z6858,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4504 u124 124),Z7646,(R (R u78 Z703 78) u110 110)⟩,⟨Z1496,Z5391,Z1496,Z1496⟩,⟨(R Z2267 u48 48),Z5997,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3258 u128 128),Z6985,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,Z7180,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z5086,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,(R (R Z5539 u103 103) u124 124),Z1712,Z1712⟩,⟨(R u116 Z2648 116),Z6409,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z334,Z3778,Z7296,Z334⟩,⟨Z1221,(R Z5193 u87 87),Z1221,Z1221⟩,⟨Z1938,Z5696,Z1938,Z1938⟩,⟨(R u53 Z2809 53),(R Z6727 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4190 u87 87),Z7454,(R u4 Z548 4)⟩,⟨Z1376,Z5313,Z1376,Z1376⟩,⟨Z2160,Z5803,Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z6902,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4580 u124 124),Z7698,(R u15 Z720 15)⟩,⟨(R u78 Z1532 78),(R Z5415 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2334,Z6065,Z2334,Z2334⟩,⟨Z3319,Z7011,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,Z7204,(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z5127 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1761,Z5560,Z1761,Z1761⟩,⟨(R u53 Z2722 53),Z6495,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3826,Z7343,(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z5221 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1976 u110 110),(R Z5719 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2892 116),Z6768,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z587 68),Z4274,Z7512,(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),Z5334,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,Z5830,Z2193,Z2193⟩,⟨(R u121 Z3038 121),Z6923,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4678,Z7733,(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5453,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2412,Z6138,Z2412,Z2412⟩,⟨Z3376,(R Z7049 u110 110),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7108,(R u65 Z21 65)⟩,⟨Z911,(R Z4721 u124 124),(R Z7783 u110 110),Z911⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5485 u124 124),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6262,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3696,Z7243,(R u65 Z212 65)⟩,⟨Z1116,Z5155,Z1116,Z1116⟩,⟨(R u4 Z1825 4),Z5586,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6553 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,Z7389,(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5266 u87 87) u103 103),Z1325,Z1325⟩,⟨(R u112 Z2073 112),(R (R Z5750 u103 103) u124 124),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2932 121),Z6833,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4362,Z7599,(R u78 Z681 78)⟩,⟨Z1469,Z5374,Z1469,Z1469⟩,⟨Z2236,Z5868,Z2236,Z2236⟩,⟨Z3183,Z6960,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,Z7139,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u87 87),(R Z5069 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5523,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u116 Z2598 116),(R Z6334 u110 110),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u78 Z269 78),Z3737,Z7266,(R u78 Z269 78)⟩,⟨Z1150,Z5181,Z1150,Z1150⟩,⟨(R u53 Z1874 53),Z5675,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z6654,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4150,Z7429,(R u15 Z512 15)⟩,⟨Z1349,(R (R Z5300 u87 87) u124 124),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),(R Z6878 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4508,Z7654,(R u15 Z708 15)⟩,⟨Z1500,Z5396,Z1500,Z1500⟩,⟨(R u112 Z2273 112),(R Z6014 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3263,Z6989,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z7185,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z5100,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,Z5545,Z1734,Z1734⟩,⟨(R u116 Z2693 116),Z6438,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3786,Z7300,(R u4 Z341 4)⟩,⟨(R Z1231 u87 87),(R Z5200 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1945,(R Z5702 u124 124),Z1945,Z1945⟩,⟨(R u53 Z2819 53),(R Z6744 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4220 u87 87),Z7458,(R u4 Z557 4)⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,⟨Z2171,(R Z5808 u124 124),Z2171,Z2171⟩,⟨(R u57 Z3000 57),Z6907,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4604,Z7706,(R u15 Z724 15)⟩,⟨(R u78 Z1536 78),Z5422,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2345 u110 110),Z6078,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,Z7019,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,Z7216,(R u68 Z169 68)⟩,⟨Z1076,Z5133,Z1076,Z1076⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6503,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,Z7350,(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R Z5227 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1995,(R Z5723 u103 103),Z1995,Z1995⟩,⟨Z2901,Z6781,Z2901,Z2901⟩⟩,⟨⟨Z595,Z4298,(R Z7535 u110 110),Z595⟩,⟨(R u32 Z1405 32),Z5338,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2207,(R Z5835 u124 124),Z2207,Z2207⟩,⟨(R u64 Z3065 64),Z6927,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z859,Z4692,Z7742,Z859⟩,⟨Z1564,(R Z5460 u103 103),Z1564,Z1564⟩,⟨(R u15 Z2416 15),(R Z6154 u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3412,Z7060,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7120,(R u65 Z25 65)⟩,⟨Z916,(R Z4726 u124 124),Z7805,Z916⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5497,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6278 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3718,Z7250,(R u65 Z219 65)⟩,⟨Z1121,Z5161,Z1121,Z1121⟩,⟨(R u4 Z1836 4),(R (R Z5660 u103 103) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩⟩,⟨⟨(R Z462 u14 14),Z3882,Z7401,(R Z462 u14 14)⟩,⟨Z1330,(R Z5276 u87 87),Z1330,Z1330⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6840,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4414,Z7634,(R u78 Z689 78)⟩,⟨Z1473,(R Z5379 u124 124),Z1473,Z1473⟩,⟨Z2240,(R Z5872 u124 124),Z2240,Z2240⟩,⟨(R (R Z3208 u110 110) u128 128),Z6971,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3564,(R Z7148 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u87 87),Z5074,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6362,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u15 Z289 15),Z3743,(R Z7274 u110 110),(R u15 Z289 15)⟩,⟨Z1155,Z5185,Z1155,Z1155⟩,⟨(R u117 Z1905 117),Z5679,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z6689 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z529,Z4166,Z7436,Z529⟩,⟨Z1366,(R (R Z5304 u87 87) u124 124),Z1366,Z1366⟩,⟨Z2141,(R Z5786 u124 124),Z2141,Z2141⟩,⟨(R u57 Z2953 57),Z6890,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4524 u103 103),(R Z7663 u110 110),(R u15 Z712 15)⟩,⟨Z1505,Z5407,Z1505,Z1505⟩,⟨(R Z2292 u124 124),Z6034,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u64 Z3269 64),(R Z6997 u110 110),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3617,Z7192,(R u4 Z156 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5106,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1741,Z5550,Z1741,Z1741⟩,⟨(R u116 Z2704 116),Z6456,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3792,Z7304,(R u4 Z351 4)⟩,⟨Z1235,(R Z5207 u87 87),Z1235,Z1235⟩,⟨Z1962,(R Z5706 u124 124),Z1962,Z1962⟩,⟨(R u117 Z2833 117),Z6754,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4242 u87 87) u124 124),(R Z7475 u110 110),(R u4 Z564 4)⟩,⟨Z1387,(R Z5324 u124 124),Z1387,Z1387⟩,⟨Z2182,(R Z5814 u124 124),Z2182,Z2182⟩,⟨(R u57 Z3010 57),Z6911,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4614,Z7713,(R u15 Z730 15)⟩,⟨(R u78 Z1546 78),(R Z5428 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2354,Z6106,Z2354,Z2354⟩,⟨Z3352,(R Z7031 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3675,(R Z7223 u110 110),(R u68 Z173 68)⟩,⟨Z1093,Z5137,Z1093,Z1093⟩,⟨Z1782,(R Z5574 u124 124),Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z6521,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R Z7358 u110 110),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5232 u87 87) u124 124),Z1288,Z1288⟩,⟨Z2003,(R Z5728 u103 103),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4308,(R Z7553 u110 110),(R u15 Z614 15)⟩,⟨Z1422,Z5354,Z1422,Z1422⟩,⟨Z2216,(R Z5854 u124 124),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6935,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,Z4704,Z7749,Z885⟩,⟨Z1568,Z5469,Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z6178,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3418,Z7070,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3430,Z7076,(R u1 Z13 1)⟩,⟨Z894,(R Z4711 u124 124),(R Z7759 u110 110),Z894⟩,⟨(R u15 Z1573 15),Z5477,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2439,Z6202,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z181 1),Z3684,Z7232,(R u1 Z181 1)⟩,⟨Z1105,(R Z5146 u103 103),Z1105,Z1105⟩,⟨(R Z1813 u103 103),Z5579,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),Z6538,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,Z7367,(R u65 Z418 65)⟩,⟨Z1310,(R Z5254 u87 87),Z1310,Z1310⟩,⟨Z2053,(R Z5741 u103 103),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z6802 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4324,Z7579,(R u78 Z634 78)⟩,⟨(R Z1444 u124 124),(R Z5363 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2223,(R Z5860 u124 124),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6940,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7129,(R u65 Z30 65)⟩,⟨Z938,(R Z5057 u87 87),(R Z7837 u110 110),Z938⟩,⟨(R u32 Z1618 32),Z5504,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6309,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3725,Z7257,Z251⟩,⟨Z1126,Z5168,Z1126,Z1126⟩,⟨(R u68 Z1857 68),Z5667,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6606,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4122 u87 87),Z7414,(R u78 Z473 78)⟩,⟨Z1337,(R Z5283 u87 87),Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z5765 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2942 121),(R Z6852 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4484,Z7643,(R (R u78 Z700 78) u110 110)⟩,⟨Z1485,(R Z5387 u124 124),Z1485,Z1485⟩,⟨Z2246,Z5982,Z2246,Z2246⟩,⟨Z3255,(R Z6978 u110 110),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z7177,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z5082,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5536 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6390,Z2639,Z2639⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3763,Z7284,(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1191 32),(R Z5190 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R Z544 u79 79),Z4184,(R Z7449 u110 110),(R Z544 u79 79)⟩,⟨Z1373,(R (R Z5310 u87 87) u124 124),Z1373,Z1373⟩,⟨Z2151,(R Z5793 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2978 121),(R Z6897 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4548 u103 103),(R Z7693 u110 110),(R u15 Z717 15)⟩,⟨(R u32 Z1515 32),(R Z5412 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7004,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3637,Z7197,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z5112 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1752,(R Z5556 u124 124),Z1752,Z1752⟩,⟨(R (R u116 Z2716 116) u124 124),Z6482,(R (R u116 Z2716 116) u124 124),(R (R u116 Z2716 116) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3808,Z7337,(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z5217 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1973,(R Z5715 u103 103),Z1973,Z1973⟩,⟨(R u64 Z2879 64),(R Z6760 u110 110),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4254,Z7503,(R u68 Z581 68)⟩,⟨Z1392,Z5330,Z1392,Z1392⟩,⟨(R Z2187 u110 110),Z5826,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3015 57),Z6920,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4642,(R Z7723 u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5450,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6130,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3372,Z7044,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3467,Z7083,(R u1 Z17 1)⟩,⟨Z901,Z4715,Z7771,Z901⟩,⟨(R (R Z1602 u79 79) u96 96),Z5482,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u112 Z2489 112),Z6238,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3690,Z7239,(R u65 Z206 65)⟩,⟨Z1113,Z5151,Z1113,Z1113⟩,⟨(R Z1817 u103 103),Z5583,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z6546,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,Z7374,(R u65 Z427 65)⟩,⟨Z1317,(R (R Z5260 u87 87) u103 103),Z1317,Z1317⟩,⟨(R u112 Z2070 112),(R Z5745 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2929 57),(R Z6825 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4352,Z7588,(R Z651 u79 79)⟩,⟨Z1453,(R Z5371 u103 103),Z1453,Z1453⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R u64 Z3171 64),Z6948,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7134,(R u65 Z34 65)⟩,⟨Z943,(R Z5064 u87 87),Z943,Z943⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5508,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2581 u52 52),Z6322,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u78 Z262 78),Z3732,(R Z7261 u110 110),(R u78 Z262 78)⟩,⟨Z1135,Z5178,Z1135,Z1135⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5671,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2762 53),Z6630,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z490,Z4142,Z7425,Z490⟩,⟨Z1341,(R (R Z5289 u87 87) u124 124),Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5776 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4505,Z7647,(R (R u78 Z704 78) u110 110)⟩,⟨Z1497,Z5393,Z1497,Z1497⟩,⟨(R Z2268 u48 48),Z5998,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3259 u128 128),Z6986,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,Z7181,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z5087,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1720,(R Z5540 u103 103),Z1720,Z1720⟩,⟨(R u116 Z2649 116),Z6414,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3780,Z7297,(R u4 Z335 4)⟩,⟨Z1224,(R Z5194 u87 87),Z1224,Z1224⟩,⟨Z1939,Z5697,Z1939,Z1939⟩,⟨(R u53 Z2810 53),Z6737,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4198 u87 87),Z7455,(R u4 Z551 4)⟩,⟨Z1377,Z5315,Z1377,Z1377⟩,⟨Z2161,(R Z5804 u124 124),Z2161,Z2161⟩,⟨(R u121 Z2982 121),Z6903,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4582,Z7699,(R u15 Z721 15)⟩,⟨Z1533,(R Z5416 u124 124),Z1533,Z1533⟩,⟨Z2336,Z6066,Z2336,Z2336⟩,⟨Z3323,(R Z7012 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,Z7205,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z5128,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1762,Z5561,Z1762,Z1762⟩,⟨(R u53 Z2723 53),Z6497,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,Z7347,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5224 u87 87) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1982,(R Z5720 u103 103),Z1982,Z1982⟩,⟨Z2895,Z6771,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),Z4276,Z7514,(R u68 Z589 68)⟩,⟨Z1396,Z5335,Z1396,Z1396⟩,⟨Z2194,(R Z5832 u124 124),Z2194,Z2194⟩,⟨(R u121 Z3039 121),Z6924,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4682 u124 124),Z7736,(R u65 Z843 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5455 u103 103),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2413,Z6142,Z2413,Z2413⟩,⟨Z3380,Z7050,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7109,(R u65 Z22 65)⟩,⟨Z913,(R Z4722 u124 124),(R Z7787 u110 110),Z913⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5486,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6266,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3710,(R Z7244 u110 110),(R u65 Z213 65)⟩,⟨Z1117,Z5156,Z1117,Z1117⟩,⟨(R u4 Z1827 4),(R Z5653 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z6554 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z436,Z3879,(R Z7392 u110 110),Z436⟩,⟨Z1326,(R Z5273 u87 87),Z1326,Z1326⟩,⟨(R u112 Z2076 112),(R (R Z5751 u103 103) u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),Z6834,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4364,Z7600,(R u78 Z683 78)⟩,⟨Z1470,Z5376,Z1470,Z1470⟩,⟨Z2237,(R Z5869 u124 124),Z2237,Z2237⟩,⟨(R (R Z3205 u110 110) u128 128),Z6962,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3542,Z7140,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z5070 u87 87) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5524,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u116 Z2599 116),Z6338,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u78 Z274 78),Z3738,Z7267,(R u78 Z274 78)⟩,⟨Z1151,Z5182,Z1151,Z1151⟩,⟨(R u53 Z1879 53),Z5676,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z6658 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,Z4156,(R Z7430 u110 110),Z517⟩,⟨Z1358,(R Z5301 u87 87),Z1358,Z1358⟩,⟨Z2131,(R Z5783 u124 124),Z2131,Z2131⟩,⟨(R u57 Z2950 57),Z6884,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4510,(R Z7656 u110 110),(R u15 Z709 15)⟩,⟨(R u32 Z1501 32),Z5404,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2275 112),Z6018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 Z3265 64),Z6992,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,Z7189,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z5103,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,Z5546,Z1735,Z1735⟩,⟨(R u116 Z2696 116),Z6450,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3787,Z7301,(R u4 Z345 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5204 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1949,Z5703,Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z6750,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4224 u87 87),Z7462,(R u4 Z560 4)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨Z2176,Z5809,Z2176,Z2176⟩,⟨(R u57 Z3001 57),Z6908,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4609 u124 124),Z7707,(R u15 Z725 15)⟩,⟨(R u78 Z1543 78),Z5423,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2346 u110 110),(R Z6086 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3339,(R Z7023 u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7217,(R u68 Z170 68)⟩,⟨Z1087,Z5134,Z1087,Z1087⟩,⟨Z1770,Z5565,Z1770,Z1770⟩,⟨(R u53 Z2729 53),Z6510,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z384,Z3839,Z7353,Z384⟩,⟨(R u121 Z1279 121),(R Z5229 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1998,(R Z5724 u103 103),Z1998,Z1998⟩,⟨(R u116 Z2904 116),Z6782,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z599,(R Z4302 u124 124),Z7540,Z599⟩,⟨(R u32 Z1407 32),Z5339,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2210,(R Z5836 u124 124),Z2210,Z2210⟩,⟨(R u64 Z3071 64),(R Z6928 u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z864,(R Z4698 u124 124),Z7743,Z864⟩,⟨(R u15 Z1565 15),(R (R Z5461 u103 103) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),Z6158,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3413,Z7063,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7122,(R u65 Z26 65)⟩,⟨Z917,(R Z4728 u124 124),(R Z7812 u110 110),Z917⟩,⟨(R u32 Z1614 32),Z5498,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6294,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3719,Z7251,Z225⟩,⟨Z1122,(R Z5162 u124 124),Z1122,Z1122⟩,⟨(R u68 Z1848 68),(R Z5661 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z6582,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z464,Z3883,Z7405,Z464⟩,⟨Z1331,(R Z5279 u87 87),Z1331,Z1331⟩,⟨(R u57 Z2089 57),(R Z5758 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6842,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4416,Z7635,(R u78 Z690 78)⟩,⟨Z1474,Z5380,Z1474,Z1474⟩,⟨Z2241,Z5914,Z2241,Z2241⟩,⟨(R Z3209 u110 110),Z6972,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7158,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5076,Z970,Z970⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6370,Z2611,Z2611⟩⟩,⟨⟨(R u15 Z290 15),Z3745,Z7275,(R u15 Z290 15)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨(R u117 Z1907 117),Z5682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),(R Z6690 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z535,Z4172,Z7438,Z535⟩,⟨Z1367,(R Z5305 u87 87),Z1367,Z1367⟩,⟨Z2143,(R Z5787 u124 124),Z2143,Z2143⟩,⟨(R u57 Z2954 57),Z6891,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4536 u103 103),(R Z7674 u110 110),(R u15 Z713 15)⟩,⟨Z1507,Z5408,Z1507,Z1507⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6998,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,Z7193,(R u4 Z157 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z5107,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1743,Z5551,Z1743,Z1743⟩,⟨(R u116 Z2705 116),Z6458,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3801,Z7332,(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z5208 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1963,Z5707,Z1963,Z1963⟩,⟨(R u117 Z2834 117),Z6755,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4244 u87 87) u124 124),(R Z7479 u110 110),(R u4 Z566 4)⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R Z2183 u110 110),(R Z5815 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3011 57),Z6912,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4616,(R Z7714 u110 110),(R u15 Z731 15)⟩,⟨(R Z1548 u96 96),Z5429,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2356,Z6110,Z2356,Z2356⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3677,Z7224,(R u68 Z174 68)⟩,⟨Z1098,(R Z5139 u103 103),Z1098,Z1098⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R u53 Z2736 53),Z6522,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,Z7359,(R u1 Z398 1)⟩,⟨Z1299,(R Z5233 u87 87),Z1299,Z1299⟩,⟨Z2030,(R (R Z5729 u103 103) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2918 57),(R Z6789 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4309,Z7568,(R u15 Z615 15)⟩,⟨Z1423,Z5355,Z1423,Z1423⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6936,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z887,Z4706,Z7751,Z887⟩,⟨(R u15 Z1569 15),(R Z5470 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2421 15),Z6189,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3420,Z7071,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36884 ok36884)
