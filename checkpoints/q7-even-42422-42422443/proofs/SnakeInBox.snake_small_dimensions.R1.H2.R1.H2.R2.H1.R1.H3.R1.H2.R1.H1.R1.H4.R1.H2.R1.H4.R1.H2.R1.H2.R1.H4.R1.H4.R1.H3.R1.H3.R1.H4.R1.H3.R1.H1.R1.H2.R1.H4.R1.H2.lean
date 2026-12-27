import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211577) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 918834390145531958) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1044959917515800588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699579599) (lf 990893079265738784) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 24741897609229) (lf 1026926279700283436) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1022421580024102948) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 8117423179721670639676) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 1035922481355735084) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1144034164199866420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 1022438076188426328) (lf 14430134467) (lf 14430134467)) (lf 2056437)) (node (node (lf 14698111123) (lf 1035940073541779532) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 1026933977623855182) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973401625) (lf 8191183109130111352846) (lf 5973401625) (lf 5973401625)) (lf 3547567))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 139650460270650) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 1022424877485293588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 990910671452045344) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 1026919677798285358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271347279) (lf 1044959919260631078) (lf 61029271347279) (lf 61029271347279)) (lf 1941675)) (node (node (lf 117110136316053) (lf 17046028295) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 981890284097585206) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237843) (lf 7231790286609372577804) (lf 121510599237843) (lf 121510599237843)) (lf 16443547829)) (node (node (lf 14832328845) (lf 1035945571099918422) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148527) (lf 139653413339238) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 846758097832902676) (lf 52232909905947) (lf 52232909905947)) (lf 3260687))) (node (node (node (lf 122887) (lf 3260753) (lf 122887) (lf 122887)) (node (lf 1035927981128999046) (lf 954876381304094798) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012103) (lf 1022438071759241238) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 7231952430489609371686) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113810124972175) (lf 94568604295212) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282405043) (lf 139652338729006) (lf 12282405043) (lf 12282405043)) (node (lf 8781587041621250719886) (lf 882808887701962812) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 892973)) (node (node (lf 7895918115861830975622) (lf 963870384741597238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 1144034164334084150) (lf 106115288719541) (lf 106115288719541)) (node (lf 9002984002601856041108) (lf 8117396131735627300876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144050110474928310)) (node (node (lf 122606218076303) (lf 810742501530304556) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575613) (lf 8043744303011894837332) (lf 12953575613) (lf 12953575613)) (node (lf 6241869909) (lf 8560172037099036901396) (lf 6241869909) (lf 6241869909)) (lf 3178785))) (node (node (node (lf 598041) (lf 3440987) (lf 598041) (lf 598041)) (node (lf 1515689) (lf 139653413060710) (lf 1515689) (lf 1515689)) (node (lf 14698537163) (lf 124806918242336) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 7969849224932702535736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 126454441230341) (lf 14026940559) (lf 14026940559)) (node (lf 11363464594523139899412) (lf 1144016572013559860) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1712333) (lf 1044959920871243838) (lf 1712333) (lf 1712333)) (lf 16040911055)) (node (node (lf 12416393367) (lf 112163072041036) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455804051498) (lf 7896161328929044070458) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804250415303) (lf 8117261024846317568014) (lf 135804250415303) (lf 135804250415303)) (lf 208914457788476)) (node (node (lf 158331889188880) (lf 113260301500462) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042086981) (lf 1022398488668962828) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070935) (lf 7010591495007622332442) (lf 14967070935) (lf 14967070935)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 981884784928833590) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 1022420479036063758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9371950412022486253726) (lf 936852081955274784) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812045835) (lf 3441003) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1144026467081486380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1022439172210409508) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 8560262131081817030716) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 139649520558124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 864793395250806838) (lf 34638441930775) (lf 34638441930775)) (node (lf 8043744303020015894674) (lf 1022439175968505948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056439)) (node (node (lf 102815008776339) (lf 139651802259534) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187765) (lf 1026937276158738516) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564384981) (lf 8191201123528620867598) (lf 14564384981) (lf 14564384981)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 117660630368342) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 1022439171136667668) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 7231952429390097743908) (lf 1892579) (lf 1892579))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953428137) (lf 139650190983214) (lf 12953428137) (lf 12953428137)) (node (lf 100949364644899552838074382) (lf 1022424879901212728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958059)) (node (node (lf 10256632912558071889926) (lf 105565196951604) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 7822338321638029361206) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 7674521151578461880332) (lf 117112149942421) (lf 117112149942421)) (lf 974951)) (node (node (lf 14832607381) (lf 1026940570734198874) (lf 14832607381) (lf 14832607381)) (node (lf 106115691372703) (lf 1144030867275546700) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765561280206010400794) (lf 8117306064141126238228) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227925))) (node (node (node (lf 1171591) (lf 3473749) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 981901277603250260) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022408385213284378) (lf 14564335817) (lf 14564335817)) (node (lf 8707908163813707907236) (lf 8560262118987189125158) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 927820697673220230) (lf 100066162417718) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550856883) (lf 6863008549512073887796) (lf 12550856883) (lf 12550856883)) (node (lf 44535523155985) (lf 936852083230507068) (lf 44535523155985) (lf 44535523155985)) (lf 1941677)) (node (node (lf 1253401) (lf 139650191630390) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 927847088837476410) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232775721031) (lf 8117450174931155845132) (lf 52232775721031) (lf 52232775721031)) (lf 7986815033)) (node (node (lf 122608365592727) (lf 918828892587393068) (lf 122608365592727) (lf 122608365592727)) (node (lf 4765294659) (lf 1144039663905570900) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 6789095455934860443670) (lf 14832853205) (lf 14832853205)) (lf 3293473))) (node (node (node (lf 1253511) (lf 3178845) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 864790096044785708) (lf 3154485291) (lf 3154485291)) (node (lf 8043708269824413548682) (lf 124807857881120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 8117450199120411656248) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 17046945799) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 963875885453852724) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1022438074846249028) (lf 1728595) (lf 1728595)) (lf 1941737)) (node (node (lf 14564139161) (lf 117660630179926) (lf 14564139161) (lf 14564139161)) (node (lf 11584834533905444192282) (lf 8412697184591615311930) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 118211661586583) (lf 936826793187606542) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 87650737709102135901454371) (lf 126454441230382) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681115943860034904068) (lf 1022407284762116108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967038159) (lf 828752495148040224) (lf 14967038159) (lf 14967038159)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 105565599809594) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1044959917650018318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832836817) (lf 1044942872669356064) (lf 14832836817) (lf 14832836817))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1144031964639707180) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 1022420480646676518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 8117504248913009967172) (lf 811083) (lf 811083))) (node (node (lf 10182981044251920580612) (lf 12885991470) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 7896044233139708969014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 5534662810227242549260) (lf 51133264076869) (lf 51133264076869)) (lf 2056419)) (node (node (lf 120409073901723) (lf 1035944471454072916) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 1026938375670366294) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 8117459183229922230286) (lf 14564384921) (lf 14564384921)) (lf 3178765))) (node (node (node (lf 106501) (lf 3375437) (lf 106501) (lf 106501)) (node (lf 88859811120685952352403462) (lf 17047224478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286981) (lf 1022407285433204758) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 7674692301558441803812) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 1417361) (lf 112163071557678) (lf 1417361) (lf 1417361)) (node (lf 122609573945543) (lf 1022435875017654328) (lf 122609573945543) (lf 122609573945543)) (lf 2056363)) (node (node (lf 100615985504407) (lf 1035926879268028468) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 7822347328837284118582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 936825693675978764) (lf 134704738771141) (lf 134704738771141)) (lf 7986798647)) (node (node (lf 120958896783508) (lf 1035953267547095140) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200551866551) (lf 1144034165810479180) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 7674674278363839266836) (lf 122610245001371) (lf 122610245001371)) (lf 3162391))) (node (node (node (lf 139271) (lf 3424599) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 981902377114878038) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022431474957811738) (lf 5302231115) (lf 5302231115)) (node (lf 65428391796839) (lf 7674692312553558081592) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1140973581) (lf 12886196357) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 7896026217641687826484) (lf 12550824083) (lf 12550824083)) (node (lf 1513254010252492816) (lf 990895278759051324) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1957999)) (node (node (lf 5972893719) (lf 954865384510095418) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495992472) (lf 139650863153210) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232641372183) (lf 8117504218126684389388) (lf 52232641372183) (lf 52232641372183)) (lf 7047159865)) (node (node (lf 999903581552459926) (lf 981879287370694700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 1144039664039788630) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 8560036930209727168534) (lf 14832853197) (lf 14832853197)) (lf 3178789))) (node (node (node (lf 1253509) (lf 3375461) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 7600878308063751618604) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688525) (lf 120952923586592) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 8191246182614638837816) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 810742499852582956) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 139650863104052) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1022435875957178438) (lf 6107619411) (lf 6107619411)) (lf 974947)) (node (node (lf 50031738707979) (lf 126456722931717) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 1144040761672384570) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571270) (lf 7231862345302922264590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371)) (node (node (lf 11476983971) (lf 105565197156404) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 846753702403866636) (lf 125908377182403) (lf 125908377182403)) (node (lf 14966972575) (lf 828753594659684384) (lf 14966972575) (lf 14966972575)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 963872585442574394) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1022408384810631188) (lf 127008023109831) (lf 127008023109831)) (node (lf 14899970256) (lf 1044943972181000224) (lf 14899970256) (lf 14899970256))) (node (node (lf 10403045515) (lf 3424627) (lf 10403045515) (lf 10403045515)) (node (lf 12684992653) (lf 1144039661221216300) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 1022431475763118118) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 8560226107782356140102) (lf 1958125) (lf 1958125))) (node (node (lf 12147925139) (lf 119855693643822) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 1144016572147777590) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200349672429731908) (lf 8117206980551277395980) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1859763)) (node (node (lf 10403094669) (lf 139652204494855) (lf 10403094669) (lf 10403094669)) (node (lf 12953559213) (lf 1035947773948379226) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 675621310113693716) (lf 1794139) (lf 1794139)) (lf 3326221))) (node (node (node (lf 1155205) (lf 3440975) (lf 1155205) (lf 1155205)) (node (lf 127005875298467) (lf 981896879556739148) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159881) (lf 1022424877619511318) (lf 7047159881) (lf 7047159881)) (node (lf 13134568224772871192612) (lf 8560172045895129923620) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13758734477) (lf 3473789) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 17047224366) (lf 1466419) (lf 1466419)) (node (lf 122609439695047) (lf 1022439173552586808) (lf 122609439695047) (lf 122609439695047)) (lf 893029)) (node (node (lf 118208171532435) (lf 837769595174993974) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 1144030865799151670) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 7010591487311040937996) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 87421577519247) (lf 139653412855910) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019871287689398) (lf 1144031966921408590) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9224362949183415074970) (lf 8117414150532183326740) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463))) (node (node (node (lf 204817) (lf 3211609) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 1035947771666677850) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1044959918455324698) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 8560136028093227171896) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957261) (lf 116558836850772) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 1044959920737026108) (lf 14027448521) (lf 14027448521)) (lf 1958119)) (node (node (lf 3825475609) (lf 139650460065850) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1144026468021010490) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 6124994650483552600078) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 158331889188880) (lf 100066161770542) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 1144040763819868250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 8117450180428713984022) (lf 14832804045) (lf 14832804045)) (lf 3309861))) (node (node (node (lf 1384593) (lf 3506533) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 864793394579718188) (lf 12550758563) (lf 12550758563)) (node (lf 51132458639373) (lf 1022408385884373028) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047258153) (lf 8191327247407931654200) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403094675) (lf 105564660080684) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 8043735278220454035508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1022435876628267088) (lf 14698586323) (lf 14698586323)) (lf 811059)) (node (node (lf 10671579275) (lf 17047224327) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 981896881838440524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061472918) (lf 7231952417295469838350) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293443)) (node (node (lf 55528894275619) (lf 981883685417205812) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 1022425976460066828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610245099679) (lf 846777889042399264) (lf 122610245099679) (lf 122610245099679)) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3227961) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 927841589400289334) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022398488803180558) (lf 1630279) (lf 1630279)) (node (lf 122609976598687) (lf 999900278654697504) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7379454317793767374980) (lf 3506535) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 1035933478955040812) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1022424878559035428) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 8117450201319434911804) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 139649519812613) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8486529193584326639668) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1022439175700070488) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 12550627467) (lf 139651668025420) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 139651802726478) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 8560117990604973473806) (lf 5973385289) (lf 5973385289)) (lf 3383707))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 112163072229452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 1022425976996937748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811075) (lf 1044956066809085984) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 139650056749102) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 846777891659677752) (lf 52232238784527) (lf 52232238784527)) (lf 1958115)) (node (node (lf 14295670933) (lf 17046757422) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 1026926280371372086) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 8559955859918876213260) (lf 119311307530437) (lf 119311307530437)) (lf 16443416757)) (node (node (lf 14832607387) (lf 139652339114070) (lf 14832607387) (lf 14832607387)) (node (lf 106115691405495) (lf 1144027568740614220) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287955625001034) (lf 990873288056242196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326223))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 981897979068366926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 1022439171270885398) (lf 14027399365) (lf 14027399365)) (node (lf 134705543946405) (lf 8560118003799113007142) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113810124955787) (lf 10604290094) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 139652607197230) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297806) (lf 1022424880169648188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7315497005)) (node (node (lf 7896026202252887867526) (lf 981884783251111990) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 1144039661892304950) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002017000365523092) (lf 8191183108030599725068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974953)) (node (node (lf 122608365592731) (lf 819749700785061932) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575609) (lf 1144031967324061780) (lf 12953575609) (lf 12953575609)) (node (lf 6241869901) (lf 8117504222524730900500) (lf 6241869901) (lf 6241869901)) (lf 3211553))) (node (node (node (lf 598057) (lf 3473755) (lf 598057) (lf 598057)) (node (lf 1908905) (lf 105564659367980) (lf 1908905) (lf 1908905)) (node (lf 13893197963) (lf 103360737280032) (lf 13893197963) (lf 13893197963)) (node (lf 135805324288167) (lf 8117423177522647384120) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187981) (lf 126454441500774) (lf 1187981) (lf 1187981)) (node (lf 103916265447603) (lf 918839889180065844) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027432081) (lf 1022425980218163268) (lf 14027432081) (lf 14027432081)) (lf 17114718415)) (node (node (lf 14563877015) (lf 113262583668814) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051482) (lf 1144030866067587130) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 828740400520101902) (lf 119311441649815) (lf 119311441649815)) (lf 140204310257855)) (node (node (lf 2617548835) (lf 116558836432942) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 1022399588180606988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 7674674281662374150170) (lf 14967070927) (lf 14967070927)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 99517145063587) (lf 1026920781202620470) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1022424877082640398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967087321) (lf 891820483057057824) (lf 14967087321) (lf 14967087321))) (node (node (lf 2885787659) (lf 3457387) (lf 2885787659) (lf 2885787659)) (node (lf 11611234469) (lf 1144027566593130540) (lf 11611234469) (lf 11611234469)) (node (lf 121510062301325) (lf 1044959919126413348) (lf 121510062301325) (lf 121510062301325)) (node (lf 892971) (lf 7674737355146901635140) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 98964972404782) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7527109351664846848054) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1044956066809143388) (lf 1744981) (lf 1744981)) (lf 2023651)) (node (node (lf 120407194820755) (lf 963886877550231636) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187757) (lf 1035944475413495892) (lf 106115557187757) (lf 106115557187757)) (node (lf 119311441764553) (lf 7305793436785970806798) (lf 119311441764553) (lf 119311441764553)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 119859653623898) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1044959918052671508) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 7674674287159932289060) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417385) (lf 105565598990382) (lf 1417385) (lf 1417385)) (node (lf 114912858300615) (lf 1022425979412856888) (lf 114912858300615) (lf 114912858300615)) (lf 1859787)) (node (node (lf 10256777027746147745798) (lf 105565196967988) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 8043699250522946633782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 8117243009348296425484) (lf 121510599237829) (lf 121510599237829)) (lf 974935)) (node (node (lf 14832607373) (lf 139652607549530) (lf 14832607373) (lf 14832607373)) (node (lf 140200686117047) (lf 8486466156383682871372) (lf 140200686117047) (lf 140200686117047)) (node (lf 12765570287405265141786) (lf 8560027921910960783380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277077))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 1026937273877037140) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 846761398985261082) (lf 15638077641) (lf 15638077641)) (node (lf 9003056068993060733092) (lf 7010609525898806263864) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 927828394321764486) (lf 100066162434102) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12282388643) (lf 864791196093300788) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252525640) (lf 1022431477239513148) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 15906676941)) (node (node (lf 1677910037) (lf 139650191646774) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703145) (lf 963875885856505914) (lf 106115288703145) (lf 106115288703145)) (node (lf 52232775720983) (lf 8560172032700990390284) (lf 52232775720983) (lf 52232775720983)) (lf 860249)) (node (node (lf 122608365592719) (lf 927836091842150444) (lf 122608365592719) (lf 122608365592719)) (node (lf 97322144410151951708749891) (lf 1144040763417215060) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853197) (lf 828744798566613014) (lf 14832853197) (lf 14832853197)) (lf 3326241))) (node (node (node (lf 1384583) (lf 3244383) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 8043591158634331406380) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 124808529051680) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 8191237175415384080440) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1543675923) (lf 17046945927) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 981890283963367476) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 1022439174357893188) (lf 5839167571) (lf 5839167571)) (lf 1941713)) (node (node (lf 972878684850667668) (lf 119859653419098) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105016045559963) (lf 1144034164602519610) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 990869989521358862) (lf 122609976533143) (lf 122609976533143)) (lf 1148555360443547838)) (node (node (lf 11208532131) (lf 17046945838) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1022408384273760268) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587351) (lf 846766893925957664) (lf 17114587351) (lf 17114587351)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 918836589168787514) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 1022399588717477908) (lf 127007486189767) (lf 127007486189767)) (node (lf 122060556402896) (lf 936857579513495584) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 12684992677) (lf 8412697176895033917484) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 1022421580158320678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 8560226106682844512324) (lf 811051) (lf 811051))) (node (node (lf 83418980840614172431630340) (lf 112159112134702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 8043618185729653817398) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076821) (lf 639588115048153100) (lf 51133264076821) (lf 51133264076821)) (lf 2056403)) (node (node (lf 120409073868947) (lf 1035944471588290644) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1035945574925123670) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 8560181040999756775438) (lf 14564368585) (lf 14564368585)) (lf 3195149))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 927853684028194892) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028805) (lf 1022408384944848918) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 8117414159328276348964) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 1581225) (lf 117660629778478) (lf 1581225) (lf 1581225)) (node (lf 131405666967751) (lf 990893079735795768) (lf 131405666967751) (lf 131405666967751)) (lf 1663147)) (node (node (lf 118208171548823) (lf 139650056749061) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8043708257722201391158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 990868890009731084) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 120958896783500) (lf 139653278638180) (lf 120958896783500) (lf 120958896783500)) (node (lf 140200551866527) (lf 1144039663368699980) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956933029675210) (lf 8117396136133673811988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543))) (node (node (node (lf 139269) (lf 3473751) (lf 139269) (lf 139269)) (node (lf 11342766245) (lf 1035945572643422294) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 972862188551864346) (lf 6107537483) (lf 6107537483)) (node (lf 61029942616103) (lf 7969840217733447778360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731791) (lf 12886196359) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1482805) (lf 1482805)) (node (lf 1513254010118275088) (lf 999902478013808700) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 7449927759)) (node (node (lf 2214797333) (lf 963872583899070522) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 7600977394952135344186) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215151174) (lf 6789068429939049660430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338057388088)) (node (node (lf 999903581552459918) (lf 1026915283644481580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13624729795) (lf 1144040763551432790) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 7010591492808599076886) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 1384581) (lf 3391845) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 7896026213243641315372) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 124809334456352) (lf 51132727140421) (lf 51132727140421)) (node (lf 7047274597) (lf 8117504242315940200504) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812127763) (lf 819749699107340332) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 7822338320538517733428) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586627) (lf 1022438074980466758) (lf 6107586627) (lf 6107586627)) (lf 974931)) (node (node (lf 1270046982567772170) (lf 126456723185766) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911211163) (lf 927853686309896268) (lf 105015911211163) (lf 105015911211163)) (node (lf 8191327264458147414166) (lf 8117306060842591354894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 12013854883) (lf 918833290633904180) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 1022420478901846028) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 846767993437601824) (lf 17114587295) (lf 17114587295)) (lf 3522863)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 981886983952089146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 1022418280415428628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14899937488) (lf 990906273405468704) (lf 14899937488) (lf 14899937488))) (node (node (lf 11476787339) (lf 3473779) (lf 11476787339) (lf 11476787339)) (node (lf 15906349229) (lf 1144040760732860460) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 1022435873809694758) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 8560280160873489334360) (lf 1941731) (lf 1941731))) (node (node (lf 14295408787) (lf 125353251864622) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 918839889314283574) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200349672429731860) (lf 6051198665889813790732) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1728691)) (node (node (lf 12684845205) (lf 139652204912724) (lf 12684845205) (lf 12684845205)) (node (lf 12685058221) (lf 139652608032858) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189267) (lf 6789077440436839301140) (lf 52233044189267) (lf 52233044189267)) (lf 3162383))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 819747502366670982) (lf 1026932875830526028) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512069) (lf 1022425977131155478) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 8560280132286187012132) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 139651667558446) (lf 3691421747) (lf 3691421747)) (node (lf 122609439662223) (lf 1044959920468590648) (lf 122609439662223) (lf 122609439662223)) (lf 7315693645)) (node (node (lf 118209782145171) (lf 105565331169334) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 7231952416195958210572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 105014032031895) (lf 139653412601863) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019871287689374) (lf 1144034165944696910) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9224371956382669815962) (lf 8560136008302017871892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231))) (node (node (node (lf 335889) (lf 3227993) (lf 335889) (lf 335889)) (node (lf 1384613) (lf 139652607754330) (lf 1384613) (lf 1384613)) (node (lf 14698520779) (lf 124805575901216) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798886) (lf 7231979461982978293816) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 117658348478550) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 7600896326860307644468) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712335) (lf 1022424880303865918) (lf 1712335) (lf 1712335)) (lf 2089199)) (node (node (lf 5972959257) (lf 139650459451399) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 7822347331036307374138) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881991) (lf 7305586271203111387150) (lf 122610110881991) (lf 122610110881991)) (lf 893021)) (node (node (lf 19327623192) (lf 102265185058862) (lf 19327623192) (lf 19327623192)) (node (lf 1613893) (lf 1144040764490956900) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8117504223624242528278) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 1646737) (lf 3539301) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 8043618180232095678508) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1022418281489170468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257893) (lf 8191345261806441168952) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 954857687928700972) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 8412670159695316156468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 990906273875329104) (lf 14295916739) (lf 14295916739)) (lf 679987)) (node (node (lf 12550660251) (lf 17047224455) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 1035940077366984780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798001593970114710) (lf 7305739393590442262542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 29140078370853) (lf 139650057617460) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612367) (lf 855785088431357984) (lf 140202699612367) (lf 140202699612367)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 954863187164561462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 124804099473422) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202699579551) (lf 1044936275599491104) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059428) (lf 139650863038508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301381) (lf 1022425978070679588) (lf 121510062301381) (lf 121510062301381)) (node (lf 1049465172316979368) (lf 8191237177614407335996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 139649520541740) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 1144039661758087220) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569923) (lf 1044959922616074328) (lf 14698569923) (lf 14698569923)) (lf 2007251)) (node (node (lf 14698111115) (lf 139651668041804) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 963886881375436884) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 7231970431693979353102) (lf 5973385241) (lf 5973385241)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 113262583857230) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 6789149506826970382372) (lf 811043) (lf 811043))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 61027123585063) (lf 105565330522158) (lf 61027123585063) (lf 61027123585063)) (node (lf 52232104501263) (lf 1022420481854636088) (lf 52232104501263) (lf 52232104501263)) (lf 2056431)) (node (node (lf 7822230218758660702340) (lf 819754097153851444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 1035933479626129462) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 6789077436038792790028) (lf 119311307530389) (lf 119311307530389)) (lf 134705476960436)) (node (node (lf 12684796045) (lf 139652338728967) (lf 12684796045) (lf 12684796045)) (node (lf 106115691405471) (lf 8412670172889455689804) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765570287955625000986) (lf 6789140490831622602772) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178773))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 139651802447950) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1044959918186889238) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 8117414160427787976742) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 711647915559436422) (lf 10604306478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170915) (lf 139653278367790) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125265038) (lf 891816086956720188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1941733)) (node (node (lf 7896026205551489900678) (lf 1026920779524898870) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 1144040761403949110) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834291348) (lf 8560117989505461846028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974937)) (node (node (lf 105014031999119) (lf 837764099294576684) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559225) (lf 8412697198885266473044) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 8560226080294565445652) (lf 6241820749) (lf 6241820749)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 981879282806931500) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 124807186710560) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 8560145035292481929272) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 17046945797) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 927847088434823220) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712329) (lf 1022431477776384068) (lf 1712329) (lf 1712329)) (lf 1958121)) (node (node (lf 12416393365) (lf 116561118535764) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455803985946) (lf 8043744288718243676218) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804250415255) (lf 846754799298019342) (lf 135804250415255) (lf 135804250415255)) (lf 140203773386943)) (node (node (lf 2885984291) (lf 117658348077102) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 1022401787203895308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 7969822186842263846938) (lf 17114587355) (lf 17114587355)) (lf 3375405)))) (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 125905424130211) (lf 1035927980457377846) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967087313) (lf 936856480001851424) (lf 14967087313) (lf 14967087313))) (node (node (lf 1812062219) (lf 3506539) (lf 1812062219) (lf 1812062219)) (node (lf 12684992683) (lf 1144030865128063020) (lf 12684992683) (lf 12684992683)) (node (lf 121509793800333) (lf 1022418281623388198) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 8117459212916736180292) (lf 909411) (lf 909411))) (node (node (lf 46732801122323) (lf 100064484048942) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 7600896327959819272246) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369429) (lf 1044959922884509788) (lf 48933972369429) (lf 48933972369429)) (lf 2023635)) (node (node (lf 102815008776331) (lf 1026937272199315540) (lf 102815008776331) (lf 102815008776331)) (node (lf 12953559227) (lf 139652205379668) (lf 12953559227) (lf 12953559227)) (node (lf 119311441764505) (lf 8117450176030667472910) (lf 119311441764505) (lf 119311441764505)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 125357211762788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1022401787874983958) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 8117396144929766834212) (lf 1859747) (lf 1859747))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953428113) (lf 954865381221548078) (lf 12953428113) (lf 12953428113)) (node (lf 122609573945547) (lf 1022431476971077688) (lf 122609573945547) (lf 122609573945547)) (lf 1859755)) (node (node (lf 84023517546404981246148614) (lf 954862085975212084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 8486421108292781178934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007239381) (lf 828739301008474124) (lf 134705007239381) (lf 134705007239381)) (lf 974903)) (node (node (lf 103364428988556) (lf 139652607197191) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200686117023) (lf 1144031966787190860) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610379350227) (lf 6789149498030877360148) (lf 122610379350227) (lf 122610379350227)) (lf 3293461))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 1035944473131794516) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1022420479841370138) (lf 15638143177) (lf 15638143177)) (node (lf 9003074083391570215076) (lf 7231970454783723536440) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927828394254614662) (lf 102265185673274) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 7527091336166825705524) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 972880880249536572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 15906676909)) (node (node (lf 2214797335) (lf 105565599604794) (lf 2214797335) (lf 2214797335)) (node (lf 106115288703129) (lf 981890284366020666) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 8117459182130410602508) (lf 48934106488855) (lf 48934106488855)) (lf 860217)) (node (node (lf 855771350710796430) (lf 954857689606422572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 1144034166481567830) (lf 13356277955) (lf 13356277955)) (node (lf 1810651) (lf 936831191234117654) (lf 1810651) (lf 1810651)) (lf 3359011))) (node (node (node (lf 1646727) (lf 3318163) (lf 1646727) (lf 1646727)) (node (lf 3959808043) (lf 1144013272941756460) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688581) (lf 118753900298272) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076843046387410583718) (lf 8560172056890246201400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 94566925844524) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1026926280237154356) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 1044942872669610052) (lf 6107603027) (lf 6107603027)) (lf 1908945)) (node (node (lf 1269787) (lf 119859653435482) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8486529196882861523002) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068439) (lf 999877188910317582) (lf 135804653068439) (lf 135804653068439)) (lf 1148555359906676926)) (node (node (lf 11476967587) (lf 819754098831573044) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 828739303894351884) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038111) (lf 936838887815544864) (lf 14967038111) (lf 14967038111)) (lf 3408175)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 927843788423544890) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 124804502126612) (lf 127008023060679) (lf 127008023060679)) (node (lf 122060556402896) (lf 990900775847247904) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (node (lf 11611185293) (lf 8486484153190006341676) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 1022424878693253158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 8117540277710028996676) (lf 614443) (lf 614443))) (node (node (lf 10182981059645284720644) (lf 116557158711342) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107957911) (lf 8412553067204515938358) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 6789041407241773760524) (lf 48933972254741) (lf 48933972254741)) (lf 2056371)) (node (node (lf 120409073868939) (lf 139652204494853) (lf 120409073868939) (lf 120409073868939)) (node (lf 106115557138605) (lf 139652339597398) (lf 106115557138605) (lf 106115557138605)) (node (lf 14564368537) (lf 8117504219226196017166) (lf 14564368537) (lf 14564368537)) (lf 3244301))) (node (node (node (lf 303109) (lf 3490125) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 954875281792467020) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352521) (lf 846759199962005526) (lf 5973352521) (lf 5973352521)) (node (lf 13134568226422340206660) (lf 8117423166527531106340) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 1581201) (lf 119859653066798) (lf 1581201) (lf 1581201)) (node (lf 114912858267791) (lf 1130524465097834552) (lf 114912858267791) (lf 114912858267791)) (lf 9224444023323630321834)) (node (node (lf 118209782161559) (lf 139650057412660) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1144027567264219190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 6936714439023520940044) (lf 134704738771093) (lf 134704738771093)) (lf 17114783975)) (node (node (lf 990895282450497676) (lf 139653278654564) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551833759) (lf 1144040762880344140) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956933029675162) (lf 8560117993903508357140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927))) (node (node (node (lf 335877) (lf 3490135) (lf 335877) (lf 335877)) (node (lf 1384615) (lf 139652339318870) (lf 1384615) (lf 1384615)) (node (lf 6107553867) (lf 990876587061379098) (lf 6107553867) (lf 6107553867)) (node (lf 65427989127239) (lf 8117414170323392626744) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5435957263) (lf 112160790339660) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1144014372990271540) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448525) (lf 1022439173821022268) (lf 14027448525) (lf 14027448525)) (lf 7449927727)) (node (node (lf 3825410069) (lf 981886982274367546) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495894168) (lf 7896125300132025040954) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151126) (lf 8117234003248553295886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 999903581552427150) (lf 1035922482899238956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 1810645) (lf 8117396137233185439766) (lf 1810645) (lf 1810645)) (lf 3227941))) (node (node (node (lf 1646725) (lf 3424613) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 8486322023603420708908) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 124809468690464) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274537) (lf 8191291218610912624696) (lf 7047274537) (lf 7047274537))) (node (node (lf 5570256915) (lf 819749699241558060) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 1144026467618357300) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 1022439174492110918) (lf 6107586579) (lf 6107586579)) (lf 974899)) (node (node (lf 1270064574753816586) (lf 17047224325) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029098) (lf 954875284074168396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061571222) (lf 6936804512115580141582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 8338730055520019054755) (lf 954862087652933684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1022421578413490188) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099727) (lf 936839987327189024) (lf 122610245099727) (lf 122610245099727)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1026922980225876026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 846758100450377748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14765719760) (lf 999913472794427424) (lf 14765719760) (lf 14765719760))) (node (node (lf 13624270987) (lf 3506547) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 837768490630152238) (lf 15906218125) (lf 15906218125)) (node (lf 52232238784583) (lf 1022438072832983078) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 8560289168072744091736) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 126452763508782) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 927847088569040950) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 6789068428839538032652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9224480056518695862450)) (node (node (lf 14832328853) (lf 981902375571374166) (lf 14832328853) (lf 14832328853)) (node (lf 864795044787683500) (lf 1035953271506518116) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 52233044189211) (lf 738671705165398036) (lf 52233044189211) (lf 52233044189211)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 1035940075085283404) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1022431474689376278) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 6936804525309719674918) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 139651801792558) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 855787289937690684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7315693613)) (node (node (lf 118209782210711) (lf 918834388467810358) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 1144031965310795830) (lf 3825639465) (lf 3825639465)) (node (lf 8117540287063797563540) (lf 7305739392490930634764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781943)) (node (node (lf 122606218076311) (lf 139653412872294) (lf 122606218076311) (lf 122606218076311)) (node (lf 1144019871287656606) (lf 1144039663502917710) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810525) (lf 8117423157731438084116) (lf 1810525) (lf 1810525)) (lf 3162395))) (node (node (node (lf 598033) (lf 3277145) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 1035953269224816740) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 124805710135328) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563297027211302) (lf 7305766438277950718008) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956877) (lf 119857371734106) (lf 9731956877) (lf 9731956877)) (node (lf 11363464596172608782372) (lf 7896044232040197341236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 1022431477373730878) (lf 14027448465) (lf 14027448465)) (lf 1958095)) (node (node (lf 5973155865) (lf 139650460082234) (lf 5973155865) (lf 5973155865)) (node (lf 33539064487963) (lf 8043708259921224646714) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653084887) (lf 7674521152677973508110) (lf 135804653084887) (lf 135804653084887)) (lf 892989)) (node (node (lf 19327623184) (lf 12886196270) (lf 19327623184) (lf 19327623184)) (node (lf 55530505150531) (lf 138001326563388) (lf 55530505150531) (lf 55530505150531)) (node (lf 52232909938767) (lf 8560280124589605617686) (lf 52232909938767) (lf 52232909938767)) (lf 3211559))) (node (node (node (lf 1384601) (lf 3408231) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 1144016571476688940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 846766896543399972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 8560280143281303289912) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 1026915281966759980) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1144030865664933940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1022439175163199568) (lf 14295916691) (lf 14295916691)) (lf 1666396739890462770)) (node (node (lf 14698143899) (lf 963882479503720524) (lf 14698143899) (lf 14698143899)) (node (lf 9224227823600260169882) (lf 139651668508748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 7674674275065304383502) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 55528357437477) (lf 837769596852715574) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 1022435872064864268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122610245034143) (lf 891813885987192864) (lf 122610245034143) (lf 122610245034143)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 963870386419318838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 846754801915494414) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699514015) (lf 855787287454646304) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1006739467) (lf 3391851) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 8043699245025388494892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 1022431475628900388) (lf 130306155323589) (lf 130306155323589)) (node (lf 893027) (lf 8191291220809935880252) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 139649519812615) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1144040761269731380) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 999920070199853148) (lf 14698569875) (lf 14698569875)) (lf 2007219)) (node (node (lf 14698373275) (lf 963883579015348302) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 981901279884951636) (lf 4094074925) (lf 4094074925)) (node (lf 12691760790363645214744) (lf 8117414147233648443406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 116561118740564) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 1022435872601735188) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 6936804524210208047140) (lf 1876195) (lf 1876195))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 918834384642424878) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929465414) (lf 1022421581366280248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1958091)) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 139650863120438) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 7231799293808627335180) (lf 121510330785989) (lf 121510330785989)) (lf 2023543)) (node (node (lf 14832279693) (lf 139652339130454) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117051) (lf 8486457149184428113996) (lf 140200686117051) (lf 140200686117051)) (node (lf 12765570287955624935450) (lf 7674584206371291693076) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195157))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 963886879093735508) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 124804904779802) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 8560145025396877279270) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600770206283894702214) (lf 98966650789940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 139653412601902) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1022425979681292348) (lf 1712209) (lf 1712209)) (lf 1941709)) (node (node (lf 7896026205551422750854) (lf 1035927978779656246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 918839889582719034) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761367) (lf 8191201122429109239820) (lf 1761367) (lf 1761367)) (lf 7986815065)) (node (node (lf 122606218043535) (lf 105564660285484) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 1144034166347350100) (lf 106115624304824) (lf 106115624304824)) (node (lf 1567303803656110156) (lf 8560280123490093989908) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3277089))) (node (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 139649519829036) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 124807723647008) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394310) (lf 7674728341350577111096) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1712273) (lf 17046945925) (lf 1712273) (lf 1712273)) (node (lf 101716973740181) (lf 954868686199095348) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712273) (lf 1022435875822960708) (lf 1712273) (lf 1712273)) (lf 1958097)) (node (node (lf 14563877013) (lf 116561118552148) (lf 14563877013) (lf 14563877013)) (node (lf 11584825526706189451290) (lf 1144031965579231290) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122609976631447) (lf 891790796242812942) (lf 122609976631447) (lf 122609976631447)) (lf 1148555360443678942)) (node (node (lf 3422855203) (lf 119857371365422) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 124803965255692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 8117396139432208695322) (lf 14967070879) (lf 14967070879)) (lf 3440941)))) (node (node (node (node (lf 286739) (lf 3506491) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 139650191835190) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 1022435872199081998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967054545) (lf 990899676335603744) (lf 14967054545) (lf 14967054545))) (node (node (lf 5033385995) (lf 3539307) (lf 5033385995) (lf 5033385995)) (node (lf 11611234445) (lf 8043744281021662281772) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132676) (lf 846767996055027750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 8560181070686570725444) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 102263507337262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 7822257256844736544822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 1044959923018727518) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 120407194820747) (lf 1026937272333533268) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399665325) (lf 981902379396579414) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564384969) (lf 8560172033800502018062) (lf 14564384969) (lf 14564384969)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 126456723390566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 124804636344342) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 7231970443788607258660) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1581229) (lf 139650459451438) (lf 1581229) (lf 1581229)) (node (lf 114912858300559) (lf 972878681226281016) (lf 114912858300559) (lf 114912858300559)) (lf 2056395)) (node (node (lf 10256777044238889312262) (lf 1026919680013271092) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925142) (lf 1144026467752575030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237781) (lf 882782497342226444) (lf 121510599237781) (lf 121510599237781)) (lf 7986798679)) (node (node (lf 120956615032972) (lf 139652607565914) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015911309471) (lf 8412697194487219961932) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066907) (lf 7010591491709087449108) (lf 122610245066907) (lf 122610245066907)) (lf 3326229))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 139652205101140) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022424877887946778) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 7305757431078695960632) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 102265185689658) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 7600878312461798129716) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010252525584) (lf 1022435875286089788) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 15906480301)) (node (node (lf 3825410071) (lf 105565599621178) (lf 3825410071) (lf 3825410071)) (node (lf 864792845495992488) (lf 1035933479894564922) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65427317907527) (lf 8560181039900245147660) (lf 65427317907527) (lf 65427317907527)) (lf 729145)) (node (node (lf 999886538786652302) (lf 963864888861179948) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13624713411) (lf 8486529212276024311894) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 990874387567869974) (lf 14832853205) (lf 14832853205)) (lf 3457315))) (node (node (node (lf 1187973) (lf 3514795) (lf 1187973) (lf 1187973)) (node (lf 3959775267) (lf 864791195556429868) (lf 3959775267) (lf 3959775267)) (node (lf 42336231399437) (lf 124809065988128) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 7674737348549831868472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422724115) (lf 94567060062252) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 1035933479491911732) (lf 134702859493557) (lf 134702859493557)) (node (lf 5704933395) (lf 1044959921273897028) (lf 5704933395) (lf 5704933395)) (lf 130857723298000)) (node (node (lf 50031738707987) (lf 125357211557988) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 1144039662160740410) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 6789140487533087719438) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 12013838499) (lf 837768497341087796) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1022418279878557708) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587343) (lf 1044925280483049504) (lf 17114587343) (lf 17114587343)) (lf 3440943)))) (node (node (node (node (lf 1335429) (lf 3359043) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 954865386187817018) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1022407285298987028) (lf 127008023044291) (lf 127008023044291)) (node (lf 14899970264) (lf 999907975236206624) (lf 14899970264) (lf 14899970264))) (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (node (lf 15906218149) (lf 1144034163662995500) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 1022425978204897318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164704931299370) (lf 8560280149878373056580) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10268876947) (lf 117656804573230) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 8486340043499488362550) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 7674485122781442850828) (lf 51132995510293) (lf 51132995510293)) (lf 1859795)) (node (node (lf 8043618172539877081226) (lf 139652204896340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 1026940574693621850) (lf 12953559221) (lf 12953559221)) (node (lf 977398781112287384) (lf 8560262105793049591822) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260685))) (node (node (node (lf 565253) (lf 3408207) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 963882481047224396) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 1022420479572934678) (lf 7047094345) (lf 7047094345)) (node (lf 13134568226422340206628) (lf 8117450188125295378468) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 13758505101) (lf 3441021) (lf 13758505101) (lf 13758505101)) (node (lf 105564660367504) (lf 125357211287598) (lf 105564660367504) (lf 105564660367504)) (node (lf 122609573945487) (lf 999900278990553144) (lf 122609573945487) (lf 122609573945487)) (lf 1941613)) (node (node (lf 100615985488019) (lf 139650056749063) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 7896161326730020814902) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 6936804511016068513804) (lf 121510330671253) (lf 121510330671253)) (lf 17114783959)) (node (node (lf 120958896734348) (lf 139653412601861) (lf 120958896734348) (lf 120958896734348)) (node (lf 864796144299327646) (lf 1144030867409764430) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956933029609626) (lf 7674692292762348781588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079))) (node (node (node (lf 598021) (lf 3178841) (lf 598021) (lf 598021)) (node (lf 12416524455) (lf 1026940572411920474) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1022439171539320858) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 8191201146618365050936) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 113260301967438) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 864793395116589108) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448525) (lf 1044938474623098940) (lf 14027448525) (lf 14027448525)) (lf 7449731119)) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 864792845361676440) (lf 8043699252721969889338) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110882003) (lf 675618011578810382) (lf 122610110882003) (lf 122610110882003)) (lf 2056411)) (node (node (lf 158331889188880) (lf 139649520746540) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161633475) (lf 1144039664308224090) (lf 14161633475) (lf 14161633475)) (node (lf 1810637) (lf 7674728322658879438870) (lf 1810637) (lf 1810637)) (lf 3260709))) (node (node (node (lf 1253521) (lf 3457381) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 1144014372453400620) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 127558583386144) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047258185) (lf 8117540271112959230008) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1144027567130001460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1044959921408114758) (lf 14430150867) (lf 14430150867)) (lf 811091)) (node (node (lf 10671579283) (lf 17047224453) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 963882483328925772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076770979996205891734) (lf 7010591488410552565774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 1351717) (lf 963869286907691060) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1022424876948422668) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612375) (lf 990883183660941344) (lf 140202699612375) (lf 140202699612375)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1035930179480633402) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1022420479438716948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 1044949469739221024) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3539315) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 105565196288046) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 1022439172344627238) (lf 44535523106831) (lf 44535523106831)) (lf 1941707)) (node (node (lf 14295441557) (lf 17046741038) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669479) (lf 963875885588070454) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429617172) (lf 6936642381429482881036) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 16443547861)) (node (node (lf 12684845197) (lf 1026938371845161046) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 139653279121508) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 828743699054985236) (lf 51133398278171) (lf 51133398278171)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 139651668230220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 1022435872735952918) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 7010591501604692099110) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 139652204494894) (lf 3959873587) (lf 3959873587)) (node (lf 8191291231262545068174) (lf 1022421581634715708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 893005)) (node (node (lf 6715326495144419672198) (lf 954863185486839862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 8486484158687564480566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002018649834406036) (lf 7674674273965792755724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577650871)) (node (node (lf 105014032031887) (lf 94568603566124) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 1144040763014561870) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 51133398294605) (lf 8117450179329202356244) (lf 51133398294605) (lf 51133398294605)) (lf 3277083))) (node (node (node (lf 335897) (lf 3359067) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 139653278842980) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 101161713991712) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 7674701319752812838968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187983) (lf 125354929856612) (lf 1187983) (lf 1187983)) (node (lf 11363464596172608782356) (lf 8043618184630142189620) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027432137) (lf 1022435875420307518) (lf 14027432137) (lf 14027432137)) (lf 17114718439)) (node (node (lf 10268893333) (lf 112163072024652) (lf 10268893333) (lf 10268893333)) (node (lf 33539064422427) (lf 1144027567532654650) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610110881943) (lf 8117243010447808053262) (lf 122610110881943) (lf 122610110881943)) (lf 761917)) (node (node (lf 158331889188880) (lf 112160789856302) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042054213) (lf 1022395190134030348) (lf 55531042054213) (lf 55531042054213)) (node (lf 192420910907470) (lf 936833390257373210) (lf 192420910907470) (lf 192420910907470)) (lf 3227943))) (node (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 963875884916981804) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1022420480512458788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 8560289150480558047288) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403111059) (lf 1035922481221517356) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1144031965176578100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 12550627475) (lf 1026932874152804428) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 954876383585796174) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 8117396132835138928654) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 55528894308389) (lf 105565331374134) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 1022439170599796748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699612319) (lf 936849882931986464) (lf 140202699612319) (lf 140202699612319)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p30083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40162f78766a007031404d9001813a1ad27ffc41f0c560f5438e4ffd8d5a09ec13c871d1ff71404281802e9ff31ab435580a31e193fde19681c906613fd625685e508d13fce015802308d13fc61eb8469004614227f7c1b70362024c05d44ab89560f4c20e4fed813a031a7f5c6bd04020a122bcc2c9075e15e27f4c04f0ae53f9e0e5861a9d7f17b475f4fe5887e11141ec4fe38dba115c2614fe19fbe00a407f823d06693f7e025804d06693f761d089489fb723cc47683a111ed201e31086d50e62201a7ecc4e90a85201e114865a8f071e0c40347f58d72187c43887f5116218e417085170ec13f5e16e8fd5850a3f4e3fc87e991261fa27e8c039007e138424c4fcf88aa3a9a7e6c03b007206b27e5c6dd09b61312758c26d1d610a3614686b49f930ec47214fc784da0e841b04fc58baa150a7e1c03b007a0b0c1c882fe9f830b7443bc87711261fe27dfc39705ed3ef61cd82b69f7721d445387e69f731fc44064899914e13a444c4fb78baa14f27dac5e90c353e2e7c580649f6701947c580ae9f6313843774e438db61da2712c03d007e389472186331c813ebe36c86689f5b181479e4fab8dba136c3774fa989f2173c2a1487f90fe229c41c4fa785920cb27d2c89310ed3e8e2f8861a817f010405f478991421e240324fa19086076440987ca9edf13447b780649f3f0e5c17d4f9d90ea229c45b4f9b82c2020a7ccc8570f6322b43d84f9784da3bfa7cac88110c5225e45a88970df929e67ca8a79070629a27cac385070e2b5a7c1c1d91f061ed27c9c8590f4f22bc3d34f9194da3e3e1c18a7c9f1b01940548f8b9eee1e1a7c4c0eb02553bae0b1813e8f273bac3c947fd914e1ff27c3c8a71133226437e4f858f821e6e456879a90b7216c7c1c8a10f893e062ed861a9eff22044064f7d80ca1e244508f7b8f8a0762781c72f0aa63c0c32c4f79907a3dde45787929eeb24141c289589ee70e84562478b80ca1e2c42e4f7180ca134c7b7c789114220fa7b6c2b101051f5645087d49ed726cc4da80829ed31d543ac83ba9ecf03840414f6582d2020a7b1c2b50566020a2a2c26b070a0d9229ec53d0e0a1512756c17b07263ab27b0c2d1059e3c42408c811102a219a7afc7550e6a1b7c3b44f3f9e7e1da2428c8a710a13d7607380829eb720544084f598ffe220644988809d5717cc7554efd8d2e3bf44064f579d8a22c27aacf0d0d693c163108f049ea71aac38b85b89ea3101c32c4f4f84c20d5a7a6c457091d3c5622380829d4b1d64751837b1d4a0b3c1688f149e9713c42d147bd915a1ef27a4c78b00c93a8e3ac86b304f209ec7514f478f8a200e45088029e8b0e3479a480590da20127a1c4f10aa91e0e3c187e49e831b1c3774f3f8e1e0dd2445c88b0d2d3cf636d87669e271d6438d82cf05a23c4c2dd48b38eb216d438d837c8efb1df44594f3b85921fca79cc6c909c2125279bc4531d4d3cd60bd8f2c9e671c1c38d853e90bf22fc42f4f318db61db2797c0ff028d3bee3ac82c91df53cb63ac82c9075e0dda795c4fb09fa00ba785c263056d06463ac81911e1515e639f813d066915ce2bc870d0ae53ca636e84bc9e4f1b7435a4f2588c6117c017465d8c421972791c6290dc2106439d866e9e431cdc3b34f1f84b2094c3234f1d8c5218b411e488786920f1a442c783110a1a5a3f6c697054e221c45a87ec9e371a5c45888bf1109219612a82b68eff1dfc4324f198b2a020a78bc0b905413c562338f1388ca00ba788c45d08b200ba787c0a107ae041c0174f0d8c5618b40174f0b89fe17e42dd4833912620ca784c6270d9a3b6a3f9c73f027a0cba3c0c7810fe53c1e453887e86a30d4434b4f05880e1972781c8811126214a780c6a90d4a0e8c1ba4eff8d2e218c77ec89311153bee1d783749df309b415f8368906313ac2a9447d8b4611f442f88bf10613bde42f88bf11611fc644987f09deb03dc092423b809a08ea3c5c8910f153bce1e6841c8cc30134330823c860300f412981eb043d0bde17b870706013bc6026825504753bbe0a980ed021e076c776c7a71dd722bc3e14ee989fe16d2773c0d703ad03ee07e80fb0e393b9616183749dc704fc39f81408abb0b0419745578aae157438e4ee1807605940414edd83d6087410d872105f538660f5821c9c233b74708842f1c3d382e7058e19084e3842705c42d0866382a25cc4b907a6106a76fc1f104f93b7621b84331c193b6e3ac82750d693b660b4844d009a095c0414ed78b621ad276ac04f0882020a769c6290eaa1cd438e46f58df21bd434b865b110e22d443e47d3915e1f4a768c253009a07ac11f4ecf809a09541204825915a2092766c4df01053b2e2f986169d93112c0414ec79d821d844588783100e22541b086930df93b06343868b0dfa0d8444c88a710153ace1d28ec0831f1d5c2f18eb28317062c0c7802e9d8b22fc4034ec382620752750cea10b753b063ac827507160de2757c61f0d7a3aba75fc13d0ae93af616182fe9d77217c27683e10f06211428c46458c4e191275cc1f705093ade09181b09d6b0fbc01745f58eae13fc2fa8eb388c216ca404c8b510113ac615e83609d5f080431c4ead84ea0de21a8c8b5110d0d3e1a8807d069d3aae3aa83ad0ed93aa615f83669d4f13b42e085a29d4b16e438d837a9d4716e4750c5050a0e00ba74fc7390edd) (ReplayFast.packedGroup 6 0x41ae370906a8d231a442d1509b8d82426a858c6a906fa068c1ba50af812200ba856c0db03c142ae35f8760a15315fc2aa50a78afe1462852c6bf2051428e0af813ea1430864323509f8e62427611488071eb33d64187509b870e1d8284cc6210e623e1a84bc2c306ed3a8636b8ea0a12b1c8c0918540a12709ec1bc50918f9e22c281fc4f1207e4032847c1630289423612b82409eab1bfc3838769032b1aa41ba4193832a064c1b98f54a1171c8c091853ea11314fc29e871f07f5421e16182faa0730e4c81c504389d6410a842c21921071b34326508184d60af41b3507f89d6146283ec27506e941ee22d85d10b7141e6161871ca0ef026c066507584ea3b92839c27920e309ec795500588b64012837c4d520db172c30c506b883212f2834c3891dc9419e1e883f8a0cb1cd436f8766a0c71b3c05c8494a0c3205441f505f9f4a18d282ec4030aa521061f086bb09d6146442488451f4a210431a85530ce2100c33350558baa1872336c6670cda1a6478f9054a0b7061c7525059830e0e34752505788b6172c0c385b8a0ab08ec0f58646a0a70f3420d50518d72218c3bf8fa5117618dc3b081f706fe0bda827c4f10afe3e22826c6df0e6a10fc825c44d0ccd412627b853aa08f096411d504587c6204c03250438afe154a820c8a509810fd636583f50c8940fe3bf88889f130f847c4503d8132031281dc57d0ea540e613a837aa06f0e441bd503589e215fc75390338aa62144430503184961e22817d0290b4d0d8e15e83629e0719cc74ec6bb1e0539fe3a7874b1cfd39e674e8e789f1316fc7c48f36a05b086417c502b8ba61872814cef70ec1409e3608760a04b175c30e5023871a0dd2810c3f70a75407e01380c4a03b1dcc3ce501b8132031a80cc6350a32405e4258878a02b1ae431a50138d961c7c1fb8644a0230384065500f8dc63c8274ec74d1d39403627885c32017114c2d150058b9616ca801c6e320093f8635387669f9322e43b04fb384b6088a7d6c4ed055b11542d142a9855a0aa40414f898a323d4642388609e7f03fc09f4f178bc213fc2d94f0387c218d277cc6b90ec13b7613683689d871b8c3b34839907221442a94ebf81be032a750c26910e912fe35384be917f0f3420f48b58a56165a457c35110f922b63058766914f00c47d948a58092400a166c2cd1fc122863108f02913f1d5c750489d807a3b7244dc72f1ea122563aa8f3e91271cfc75f48918eaa3f22447c0431f1122363aa8fac91171b3c78b487387423be2437c3a91d8518d630f8634821f00cc08746598c421962102c0350409081e01a8206840700d410143e5806e0f921f1c03707c50f9e01b83e6815b00c405640a9806202a2055c031015502be01880ae825b010c096412b808604aa097c043025d04a60218128822700cc08940bd808202f2116c045045908ae022822a846301141184115806604521f4c03707d108be022822e822300cc088440b808e102a206c0470819102602384088823011c208440f808e103a32dc6210cb5213645a88728f9f22fc3e743cb917e0f2a3c6c8bf0f19210645f884c8eef22443bb481f9122207a3ebc8910fad1e5e44887968f4322443d0482b91222102414c89110551dd64508774903b228440e47df91421f7a3dac8a10f691ea645087a8902b228441447eb902a1faa42ac86f10a9212e437884a906b21bc41a48759126222a0f4c89303d121b645388a48fef229c3fb4847914e211a411c8a710e9204e40988229087204c421482f902620ba3f0c86d0fc11f6643687d88ee722bc3b9481b915e206a3b8c8ad0ee11f6e45687da8dfb227c37e4889913a1bf240bc89b0df91f3e44a86fc8d2f223c34b47cd911a1a5a3c7c8890d2d0f2e40b83ca83d31f3c0f4478d8f9a07a2032c78f00c91e1e3c680648f0b1e1c032477b8f0a0192008c77b00211dde3bb80108ef31de400847758eea00423b9c773002140261f086bb08fe029415081f70c7118de30f86368c73187c31c44ab809e12aa7f6c0491fd93f963158fe49dd7012c7754e438eaa390a7d7c6291f5d3f8e26b8fe29fa31b1c7e84ead8eb23ab2798c7551e613cf63aa8f3c9e431d547904ee380963b8a330c2550cc1401e129823a9e030b247804f1f8c4e3c7a77ac03b1de93bce0278ef29e5f012c7974ee98eae3ba2772c7591dc912e602784b89c33094c70c423d809a08f211fc04d047d090e0268242883f013c20f4423809e108a20ec04f0839106e027841a8843013c210476b8eaa1daa3b4c7550ed11db63aa876c8ecf1d543b3476f8eaa1dba74fc7551d3d09060268240843b00f410e45b78eae16da2dac7570b690df63ac837c8b771d5c2dd45b38eae16ca2dcc7570b7107d631681f487b318ac1ec40c980920322066c049019919be314866e8283012c0a041438096050a0a3c04b028d051602581448197012406540c580920312063c049018d02ee01c80ba824b00ec092413f809604fa323c6270c8d192e313864a8cdb18a4336466b8c5219aa334c6290cd1199e3148666843700f410d4223807a088a10fc03d043d088601e822087f700fc1fd43f9807e0fe21ffc03f07fd0ff601f83fc880300fc20043758eb20dd21bbc75906ed0de63ac837886f71d641bd46498c4e1922326c6270c993d4e3ab8f529e3b013478e50058eaa40123b8c7710021)) (q (ReplayFast.packedGroup 6 0x46ba920c49f017d48fe03c80810176009c1fc523d8792195c205523b837e40f286dc16321b548e621383c908120f8c807c81b104d1806300900ea46f1b147d55235837a436a919c54d025512060728481012e02ea918c0ed05b2043a917c51310b7076442d8586a45b18f4180522b82c6157c0a05229805a00a41fe807f0249489e0a680f31f0604a27c9c1111f26161a912c56702060502775c0ff1dd5488e01280c4a443091c0f18206a25b052c075912ca43f01dc03d85968137026c0644eed83b23bb40884ec9887612ec829453781ce3b22242c443090a14dc1fc521d8a9a3112426c84d10f9486e04c8f0ca4331ab490c51ff8096013488b4c1ba3fe31ec65282db183530360698c0ca43348041505217982a055c6375215904a102a909c47501b202ba908c2d702aa043a907c14b241b03ac09451fba3f633bc2178cfea1eb0b6c87a4c2782b6054c613520b8f560442904c0dd01220312903c03d00720a82902c0d72407022405452018c4e18b488951ffa3fe307c16a8c16a3ff0b5c16c8c7ea1ff0d3c87f8354a3fb00dc01a8c82a3f710dc2198ce497f7035c06d8bfaa26b1e9c89a51f985e2472a8fbc0910191156e21f855aa3eb1edc09551f390ea20341b351f180f201dc1ab51ef80fe02041ab4ba78b3a31025d2cba70ce62e927ccc12b1f32161a8f6cae715da0f8457151eb81ae02248f4c0a923cf1e4c0ec51e58c4e18a4132868500fe0d5a8e5c6270c5a472a8f1ccad195211d45f751e18c66319a8efc14d0255477638587170c5218ac2bb8575096210728ecd1d923b71d2c3a68cb0a3b332ec3a78d04a3af113434250198d760f8480c51d598ce1454637455b8c5218ac2ad841ea3a712148e8c44307f5473e1858c2ea38f00ec8e351cd991630ac16c8cbaa397097410f4d0399ea340c2a68c42a393095411e51c781f2024c78651c5880e33da0c0c185030200ba8e1c6e30c0e3a7a850c721214147060508105032d1e2e3c5858690bb20a442e51bf8d9a19128dec1630ac6050a8ddc1630ac646e621f8596a36f0f341fe51b58ad215bc38e51b38f861e9c08751b184ae08fa77ac15f1de946be0f5821aa35b0b3c13c8374a08f19bc8238666a357193412f8644a3531b2c1f7864ca34f1b3c15051a581c6039c2494ea5830e174475251a38dd61b9c35a51a188b6172c2db4f138e363c4a44fc6b304f209ec44f519f89e216aa8cec3b11d3d45ee1f0917aa337097411150a5a01a170c8524fb18d8e3ec244dc6211135466638d85ad0b5e3a8c1be5197883243448ca857b0cde3bac12c802904753c4e2dd84671e25465620c873b0ae1464e2d78ea4a1ab1d6486a511b84e609dc88d51918bc23ba28c7c25b056d46362f0900481f70b1c07d82fea3170b241ba51898cf61b6437751878b22186a8c2c6db1e41460e3a58518a30321d440b517f8bde41928becfa510c545ee31a847b22f320d443c51778bca1d9a8bac25f044545ce2238400a2e3101c450516f8eaa1ce48b6c2c10e3945ae1358360a0e31c6c402907106f53d3626a8f4ca2d31c3c17c5167858e046417d50a18d9a42828b2c141076a050a89fd13f07f108ae151822aa2c70b6410151618286457e08181010e39457641787a28933058c2b181408923126434f84909f43036c7d084cc900b0b3c13c837a8f5b0cfc40287aca2b7009401683fb01761c7c10886cd0c8d45663d881288c7700c406c877a890f18ec24383faa2af1a843598494a2ab0bc409251538e421932262c82f0f7512fe25f84c4a2a31b7c3b7514f810201fc1aa514d888210828a5c6990d4e1252199c8130f5d0cae199870f065545260ab80eb0a9a04b28a3c5230a621c728a2c881102d450e16282cb06a5442606e9108a2830f341fc858920a544fe26a841aa27b18fc1fe513b820a1c7289cc1ef043d44de31e821ea26b043c00580a8a2670c8418a871ca2631f543ca80a8a25f03b4088512d911e44ae3d987a7022144a627083faa24f002c0555125840e448e11691218fb61f4288fc7d90f59447618581e30459446604391188f3b3ddc3ce50eb821e43ac095511b858e00ba88cc0bf0f3a3ddc05540c78122037406351178e321c2c198511584ea40e41c982c3059e0a84889c25b043d4446391812305f60bfc887c25d04393c5601f8f14a21b10d406d8f6ea21718fc2005109812202ea883c5d720c522ae42a88aaa20b0afc763510381e604a2880c16505da0d5a3dac08d017d133e3da81288997132c02e84cea1ff059417f50fd99e2326c32b8d04a1f7144c08850f98632051287bc4f109d62f1a45fc43b117d43d60f18202a1e70a5410e50f198560b6c64550ef81be0ada876c10f21d71e9c3d950e98fee0b7a873c2bb2131439616483a306ed438e1d3838d21c30ddc1bc870f0d521da286fc6bb217d4376229847ea1b703fc0a050d984ea0e4c1ba50d78e720ec43b450d585921c72869c2c907460dd2868c6e10e76106433350cf840218da866c2bb1f0d432e1c683c6a1930e0c758507d87460d041c483c687170e2c83e50c78e523e1a862c2cb0479430e06b80aea183080416e50b187620b2439c90b10ed1169627685a4a17f0f8431c50bd84320bfa85dc391212d12a622a86d7095142e679286b4a05b1c8481650b7877e0f1a85acffd06f542ce1d3838d032b1dac3b6870f0329) (ReplayFast.packedGroup 6 0x4dc626a84c29d6b1c8475a536f8e1a16ea9b6c6210e6208a497d536989da4da29b5cfa5106640229b4c4530b514d9e1e786b4a6cb1a649b1c6a7091d4d861e783fea6bf09841aa535d836e038c7f74eb58d96191475a8646a6b7084c0175343a67a4d0c1fc5359879e0fe29abc3bd06ed192e323864b08760f3436583f8a6ab059c0924417809e105c017457985921fcc2bc935384ae08f2825c5972372412a820c6a90d5a1acc820535182c605029a7ccb30f9d4d3627685a8a697012c02481d487af0f5c28448b391661acc2db534997b22f4c2ee8bbea68f1c6c1b685b8a68b165c0b1816906554d0e99e8081088e086c32353418922125401f8f10a67f009c2844f1389da225a44fc89f1e260df275ac2131d694cf632691ab04354cee16483af06f91fc613682bf04520c3c15387f10ffd45a637f9168a67305840a0533781ee050287cd0f9028a057c17d5335817206ca0c9c45b0d8e064a999c6b90c6d4cc62f3932d8b9a4cb2997c6c90bae138405c888b092a083c788532da64e0604995c5b50b6e141c994c467005d4c9e28284650b654c9687f82f8a64700bc02792dca64300b41ea92dca63f083c0fa49938c52264c786531d858640e2766c4e31d994c6e13686d523e54c6686b86a923153d661148f59262f19cc40353158882106a989c4d508ae441a8d3c5cd20b5463627f918ca227444c8d3502f88a6170c817531189ca3d728b5c2bd070245aa987c80d10163e943fb86370e9a0b7232ec6210cb942d63ac90b483271d640c952e582a64b9278cc4491e314b9e0ad922ea4a305949284eed82a63bb289fc43d227d44360ad910ca06b1cac81a4ffd8eb23ff27ffc04f1ffd11f6229847c84ef0e6c13b43e388720f8a93ac0d125cd464e0799274a28305340ec45ad8b5a464a73fc443228139e673f8e789ddf00cc777489d84a6227296ec6df25b94ba60aa92e8a4630554918529f81aa4a7a920c0d52481491e06a9246a47b10cc91e523382a248ca87ac24721e94c360a691eaa617054c088511981a244628b1c24d22c5461e2f69186a0df178c83743cb8c460f2a0f4c62503d11e36312878c916b111445a52fd82c64bf229cc25f0a71404625b9010a5db097c97644878896121a259c441096544de12f9136a4bb057c92e5249888e4922945c2592515486634d9218a2ab05948aa489b8da6226a8c4c6c5231143ce12d90f2a1f3058487c488f8296223a446c7371119224639c88908137037c04d51b7887646da8fbc0dd23ed470e1da91c2a2a31cd48a850858e424212829c43b20a512ae21e84aaa00f07ac8034ef388763bca70cc03d1c314b7639a9046a3170ec48c542c7858e4b728d4cf111ec205fc1bd4f9382ae3e4a1fac68107e909de3908219111646a413b8273005e0b1c08c82fea6131ce479e5307a4fe199a982c3a7112920464088366a6071cf43374f6584c23d92980c3fb004e02ea97fc25b04354bf62b28142a5f7225c3fd830ea51f11242cb4539888e4a3a294c5290a721c7297cc1b92079217642e8586a5ef020403d829521e6009405d5011838e404297ac1e30409400606f80c901364002979c0e1096e4bc60e0901aa5df1a7c261510b888e442a976c63f043d43ee076815721f50f8e128815d0f11002601b881d0f1200241f152eb81be40f2974c2d902294b9e23c9118a5cb145c77647c98fb21f22971c02107f54b8607080c8a5570394955453784c614da96fc0a1013e1ad232fc71f255912ce32f84b308393c7e78f823ca5bb0b140174485879a121296dc6dd08ae1b1c35a52d98d7e114c2e1847aa5af1cdc72150798eb241e296ad0391db64b4e0c1817f1e194b463638fe3259f037c452507f8b8a41fa966c45108f54b2e21e841ca593295452285dd14b54b1e3cd87b1017e002c09452c5875e42ea961c21103e94b06315862707f94afe27f85f70b6515761a0855ca57b1c1c19752bb8d8e098c3768f15091d4ae636c8666a41b03ac90652b7885e0f2424e925ea56b3b8c912871ca56715ac0a052b182c20c6409f52af87f249fc1e784bca55b1b1432352ab891202ea89dc10722754aa623b92a7810e03440555277893a49da952c037085e3d22951c01d002a059c2248082a54310fc041529f811a490294ed1e701554a6e21e84b508354a664178064a52f1f1c0ec5295811249f2949c4c508194a4639e8684a51f18fc342528d82d20d4a807c40d201e0f9a945c665047d46ce8d981d8a5131f040f05287888e0ff2942c441083d46fe10d91bf043d4a0e0b49281889a165a93fc3cd08760fe293ec0d908ea02aa93dc477015549e604480aaa4c7054c93152778852102293ac14d1f0604aa939c265010549c62e7926f89f216e2906c14b22564832936c7390ed149ae043926981a202fa933d15f0281499621f841aa4c703ac77652618372436a92fc5510811497607b81c502810c4e18d83130e39496e27c85b4a4b323ac473808285e7004c00d808285cb0bcc172871ca4af10a424e84cca49706f492551359eee44d292ac3cf07f5197644b887d0cb91ea641f883d0f523ddc893810ea4a709943425251824a0b9c17a871c9e33097c01f80e50912492488580211e31493e0a9912ea49b025404b86b4a497157c86d52498c7e0fea923c4a3017d491606d80d51ac544f6223913ca4870a8c05e51af84a6))) (q (q (ReplayFast.packedGroup 6 0xa2c14b86b48f071e0c143503b8ce240eaa5ac2f1036d52ce07c93548cd71b6433554b18c8e401ca0454af8c42451440354ad9102201aa55c2b32622461aa54c591294f04cc08e834d02d5461e2f691870c36163c7b144158cfa1cec36c84150ccd52962eb94a389c21862a50cef5039d4f0e30f83e12785527e2e69450a93b04740b5549b8166117424a54938d963c44a49802ea9331cec2ba549780ee5162a4ac15f028517f62e6817d0bce17f2a49c3ef091d521e13a82b6a6b71b14390935aa87709b47ab4f038e76521a426d317109a3c0a9b7c6dd25a117ee3e081da88c317ec230936f28753d5e1b08f570ec15246012935a843f049403e821ea91f1fdc16e548d84c23b829bfc6c326fd522e025804903994e1e33d86d90d8a411c9c38faea8131b1433d9408a70f401c9c350e9a1d222daa44c18728960de2a43c64524fe19b2a42c6ff1c850c3e114880b0ffa0c3aa04d4090cd5516609994448d231154a2c41dd916e22c47c3885f0d21076e0ed805903b9520e26b8f40a9031cb411488070e9a0c3a7bfc8731efe201a9bec26b08a24df2a3fc259048151f637186070ed93eee7dd8feaa7ff1cf49ff48778402433c43b82e08fe70ea43f9547b9f0e168e43085a29ea3146c7a885a2a8f30af41c0916b04024c3aa3bc3e123063a72a3ace19065551ce7628870a8e33bfc9ce501787c23a7480b907ea8df1b5c22888848a8b0e142a29026a7db11549f6546d8d8a19122fec1b30bfa47dc0e9546b87de0f62994d327265216ca9dcc621277151a633990cea83f0e34a0f5467872e51961a083c6a8c746b411e50e5871a4392a30cea11171517e15e945d84da0d9aa2dcef5035951662039034a8af06c40db8093032d4c6e310931aa8ab1ce41d58e42a8a71714763545182fa17e2a27c0d303b15136359846508ce481c0174ee98e6a4c1a2fbc5f7230917f623085fd0b6d17e62fc8ee88a8b3d5c2a24fe18b6a16dc3868fe0a6b750849ad54358b66068c2dd52bfa57e1a9ca1a4191830e0b0c81b93570d660642a25c6b30b71512601e803b05fd4cde0af9336a60f1b6498353f98e7642d23f6c6210daa08a43f653a790663e9430f86bb274e40229dac6cd27694c1e33d93070c89228e451880927f1511e39e8faea88b07540e8944381320322962c17b25895106382857aa87f06bca1ed1f7039d50ee2fd8ec28c0b18143b5543987224c62a1bc39f1c8550d62fb8f20a8671ce41da8e42a86302dc15b53f9a7f2225aa17c6c7272150b626b845709254f561cd82c304ea4b54445820f23513a7e1da86051d3d43b6075814b21d9105e20b9046a2a34f548a8542ba736125aa14c2c1023a0d1417d54278dbe199aa12c4450801508e1fc864c86d313b41b45421807e00f4326535ba6b64e4aa0fc17b06ed502e1d9940aa83b0ecc7564f8989da3e229a7c2bb269d4ea627593a8a15313ac854541b89c21b1c2e5845b092950660c383910365505e22d9106a82b074c77a91090359431e31090c69d733ae43235413814a06ca9dac21922a64ed485e5411908e187c74e83e11f0e503e3a385189ffb1cfc7fe540d82f60ef22c2c1611e9d160e2c185851ef9502e0bd90baa81349fc32254078b8a17045d85397a72e125aa02c6ab0e394fae15f93eaa343172c8d0540382fa17342f393d32803074c0e88ef523ee06ba9ffc6e10ccd4ff61cd902ca7f713ac9d753f98d261be41b053eb89d64faa9fbc5dd1f9d4fd601c803b035d4fce2e085a4a69b17049a65037858640da966c3e125994fc621b84cca79b0f849e653ef88a221d29f6c6d710e91f563ea879524054fae3998ec6a7d30134027866e8f931f2410353e78e5a44129f2c16d276d4e76276939ca7c70e4c8d353e183d608f29efc391234d4f7605f93db9f0a076294ec08901ae4a729ecc0ed021d43b68768128a36703b40a991b2a7af20fc40e83e4a75f18849d753d58bb63cda9e9c4610bc616da9e8cf07100d4f3e80b8638a79b147486e810b014a06b29e5c4ed0a390fd639083f4a7931af47d287e9278e0a1c1ed80a509214f1e35e8634a2f345e486e53c5868a047409a816aa78714644258888a78305f42f385b4a77f18843698874a77b227417b53bb89fe1c729dcc6d3110943762df90dca76f17b409e81d0a14f13ac85353b587b6042c28e4d3f9a7e11cc69d51a18bce4684993818aa767179c0be91a0a76307440e98ef5221206ba1b4c36926d14ebe3978f86a75b208c3c74f138c421ca478953358bae4cd23bcc7d90ef14c7e162931ea7571b7c39a8668a75315fc28d53a784ce21d29b8c6e326e14e9607c812486d321844338f871eb61a4c1b453a3888a0fe29b4c5bf26d14e8605881b2a73f0e6c08e9374a73b11542d4537f8b7e114c9bf531f84e64c7a9cdc69f0d660a829b8c45726e14e561e89394a6cf189c366908526ce4e5299fd33f032d4e660cb80f9036d4e4e8a993930c8d42a639590a8a72f137c1fe5395a10a42849c9c44707f14e4626a845709294e3e0158196a71b44ec0cb50bd8e4242f29c5c6f910e94e2673984751a81433639690cca70f49fc324538580fa01dc15b538381c602ea9c0c2f705f6096c390821ca6ff3bfc9b4537d8d8621d29bdc261056d4de610782a0a56303fc9585377879e11a29bac5d7017206da83ac38f20e94dce03c807706a9) (ReplayFast.packedGroup 6 0x3d5a230c2af06bd0da627684e3280e0d7c55d83a127ce0e141578a8886bf142c1ac830320de53cc1af85e508c2228a1afc369145641bc1ac836906060edc721870f0dfe3d7ca798a2906be1a261d089dc86d341bca7984e30e5a0afc2f990651e623cf41cf86ff0e1e2acc275835f17322ad4310822925f652ba1afc4eb0e5a0afc18185c127d60dfc3ae8383070a2ac422983690d0e0d7c54186211e2622248c087fb10fa212c36a8689153e4ed45314a8395de2a0c5ce821927fa0aac87f4ab189c61cb415f8ab116f61b54a57874d0fe12ace5c78b7717262acc27684530d7e188436a826d230141be271850b0e5a0afc5be897712f6171435f943f172a13ac2bf94f70d8a508c9f394e7073e2e6c51885cd02fa179c998906f2761508e39682bf07060e145788a8528462ae2a73c1dd0ec2177445b8b8327f6136ca48d189174150fea1f8b9b293e28c2a1fc4e316fa171439682bf09da1a1c5cf8ab907424f9c1c1838515e22a14a11d0a10ce219eca578ba08bff0eb42ff8f30a787173435385b288c317942e68ecb02fa52dc230816702c650fa998c5cd27824cc42f386170c321c1428282110892508a837c7210b9a4f0499885070a0a524282fc26b15212ade19d8af091470edc7984689956e52045ce46878c3e4f0c1f086bb20bd138e15f872d09c60e0c83794f3294a176c0ee85e50db63ec433894e706762944275857f13ce1d4c1d088a283bb13b42e081dd0ec21a1c3448f8710c23a9aa13c735284d539ea83906fa9ce5364a80830306b2539c1df82af0bae138430e94d70d8e526ca8584e30676142ca86845b231a41bc2478597019a414c0b48d771cbe397424f8a44aa1b0afc5618a9721925384406880b17ae22043fe918929022f62a85d4e709c60e0c27685c129b24f9aa73d50109c60e0c28582bf0bae4ecca8584e129ce529456183990bda0e848648a97179a202ca6093fb17ae46245ec550baa02138c1c1850b0e5a0afc27685c127ce0e84a818399294a299c2ed81dd204d540e2eb94e6aa0328c427182d306060d3c19d872d057e175c9d98b9b294a13b42e085ed0be232cc5ca8b8311121dfc9fb528789c21254248914b08b24a1c7d854dda2963ec297dc74d25f553661d089eaa70321844338f871eb61a4c1b34605888a165a271d3810c0a138c2e094d913f24f262f293c8a9b318144fd84e38c0a4e042de850b0b824ecc58084e315d54aee36392bb0ddd4f2679e870d200918169c0860529b216f439685c10ebe5374a7994a50bca0afc52884eb0db613841578fb113ce2744338826d1f8e52bc4068a592792462452b54dd8a160d641819501231a534627094d129ba1872a80c9af13561384a68861d29ae3d8aa6cc5bd06b20c0c2e08a311456116c2f295010b6518169c094d90b7a0e5c28594e689c7181427154e789c2539aa6cd3810b824ecca838b9aa7034e04a8184eb0a8e142c39685d729b2542c27194a5055e176c2f289f9057e0774a8489c0aa174e044f8950729b3175c9c095030a8e142c1ac830315e21384a52861d1546535c1d0859727d605a41bf94d9216d539626b84bca703540c2a3850b06b2175ca72950b072e4e02a85c72d2a0e52942f785e509c228ac27582bf144a4fdc43093fb1f0e28bc30f91891459541e2f994a4a9cb540c2a384eb2a160e5c2eb850b09c25294a729506aa17542c5cd93b31461542e27085d70a161cb415f94a50c3a176ca6b81dd0b2e4e7c5429509870a409aa81d5032a162bfc28585d72a12138c4fb550ba9e652942f689faaa07142c1ac85d72a0654241cb950b2703138ca5285e50db613841578fb10c3a1134941859702ce515c0d88029020a4e02a85c2bf055e2b0454883a104da1b041c28f56aa132e54a5285f31451540ea7994a52a0617b4a83c3970bae0d6418182af13d60efc4eb83a1070a3a02a82c5ed2949540ea7985d709c228c42f6861889c70eb476585f31d561864a5b86e309c6058ca2255018e1a0edc3b554e5a9ca1872325d0070c95417639a9065284e176c82e54ff89da13ac5e654fd80e600f401d807106aa0bdaa68c39729a153c633d8648827304e4a78473787422a8a302c737075a1812a7dc47b29f3131c30d4fc7857e3f1aa7bcb9f27862df2a7ac17d039d53ce2f59184a9e3046408450eb81d643aaa77c26d06c1530e39d94c2a9db1b7426050b98dba42e275bc5d51d6d3e660a88f988ef300d43bc9220a9d707ac97653ef8d7e4fbaa74c5e12975539e30c861d0bda5396a6b94d90b2d538e3538496a9c30afc19d820122d60e04a47880aa9bf136c2f88618a9bb535c2cb54db888a150aa6cc16902ce0f1c0e181b0a9af1b1c2709363889a11149b18fb0a9ab012c0999310a993164c30e54a9a95252aaa04c6d92811118e884938308c6130aa5dc5d52991178e26d85e2a4b717340be85e728a2496ca5d54d387b6150aa68c34d216d533e2ea84f70b12422aa66c67b246d532e2ba873b1de553262c486168bc717342f154c78bce496a82fc8170e96417aa62c5e90c31530e20c857aa983080435e930ea9071b74a4154bf8732179c2e6817d0b6e185c30c94b70902059c0d745e38bc61862a5dc5cd297552f6038811d26b952ee2f3817d296e185c0b381b0a97352dc0b4861680f301e403b8352a9631b6433d94b0a96f185c9478618852f)) (q (ReplayFast.packedGroup 6 0x42ec40286a904f60e7c7fd87ed17421cec09c84168deb3ba44bd89770c6e2d4439683031e722a1436085d70d8e1384a4d8fb51736115482f902d05762bc41c8906f173e46243908ba10da62ae413482290dea19c475a938526be459a837c63716a23ba479c8a850d820c0c4bb897b1f6a2e6c270902108aa175c3638ab904d21b5c1a8888510fa21c498b8ba10db21bbc3388263278e0adc1ed80e3092140b6270902108aa40b440b505f860618dc5a8897712f63ed45cd84e10bae13c42768b95171a162430e502d9d422ae2810c61f0c4252445cf4fb58bae3a9422d818727664d1c75183bd06f93e2e3968303069e2adc9a78af09e73175c4bd89770c6e2d441c98275111602e41818f8b042246a479c4f8b92f625dc05c86cf222a05fc1c982751116096c99791391f253ba631b8b5117063e2c2de8fb51736170c5be93131dd13f06091872305fd3ba65c18f8b0c6e2d4436e85bd1f6a2e6c2e18b7d1dd23ec27dac18727a53e2e5c1897b12ee18dc5a8830309b63e2c55b8af105763ed4542909b1f8222e45cf8881246e46243388ba1100e2ae27dac6dd0d923ed438c86ab25a93f0684d83870402523c45b4fb58eb209d43648f93059e0b4485c4f93a1b2503481c4f8b89b618dc5a8830307220b0c7c98f8b02461c8c75885d505fe09741aa85950c393e2e4bb897b0722469c5cd84db171a13b47da8f8b0ce23eac350903702f628c27dac57d0afe3ed45ca4f9392ee25ec31b8b510722469c5cd84db0e5a0c0c91b918917423f047588f9309da2e327e0d2370d061c84161839126e643fc10c937a9f271a0434186710e421b1431382c307221d644bd8977205a0be48439167150a084c31f811d1e4a42e4360808304ce469455c8b7d04521b54a5784530de93e2e5c686dd173e40645be8fb10bae3bf69898ee984c650c4a1741919d622e34161839105f20bec0fb810b217e4ea45cf8b950d8a19140c883db27962e6a758c39102461c8c8434e6189e217741564a6594ca1d4c21b843325b12996218843525b117262e494c6937f3e2c902478b9f32000c3c54637857e0d7c1ac872d06062e3431b834f156e2e3c2ea8e61173e1c7c4df8a85073a1b041358ca31caa29945ca8a3129be496c2748b8317363bf42e1867120262df2532c71f0baa29945be85c329d22e6a4dfc6371cc22e7c362835f171a1c7c5c78ab706060d3c1ac83b915720e844df8e4b174219ec14986469cc318dc57886b90c3e2e3c55b8303069e0d7c5c682bf06b21cb41dc8ab904da0e847588ee9101a202c5ca8fa50fee43342c482df01e239843a58f93086218d2754c5dd214918de1af8b8d0e4618dc54286c104d60e1455c83a11f8e26fc4068ba10fd23ae47548b9e9dfb3e1c44b87e710fa3ae444d8ba09d731b1433d8eb89d530d7c5c68637150a0e1413586c1299e2e542ea8123057e1cb430f8a3109d21f3c7c387e510163aa40b681af014a0a1a274c4e909e22ad45cd4ee9857e0d844058f8709d213c45cd8ab5146118de1af8b8d024625ec4bb8a8f07362e7c35c8ab91dd20cdc3a682f703ee18dc4388ec510e605b475b4ee986be2e344bb897b15720e84181835907722a3c5cf839b0baa0afc3968f5917423bf433f867d1dd2392c3af8e629dd30e6c2ea812306aa4dd42ca8ee921153c86376861c9dfb048c391839b1dfa4dcc9af807f0736048c39185d50b2a4e7c0db853f0a7a02c48ad8f2a9dfb0bdc17d90070e1e3eba774c53d09f60fea547c39b0246421454790bd07e2446a5ccc45310e92e4e542820115e12e3e1c18af096f71af4a344ab58b9a4f02559c3a5283d2ac6363942c952b1af48674a938bda52ea547c6cd0736048c8428219054242f41f880b1058d29ae35e90cf04023f02532c4f70b124082531d44501be07524dfc72d1f8e0c3c406874d29590c3e15f830f1f8d228e0b483548f1f09b477e8fc689c717ac7904461a1321e3a1b4c5f31e790d7e271850b06be0da423085cd0bca185c95f94b700e201dc0b38f31078222261578fee88c30da41af84e30db653cc75584611112279c1d088a2911311841b4872d057e077444485db073e3cc2451ca3914a217149f5488989da17049f3446186d253cc271850b0e5a0afc3af8383070a11844448a6514d62a1c54783a104da13ac3438a930d8a1c844518ee91529228e9fd86d504521fbc153488988c20e141c1875d0ebe0d7c1b486db1d56138c285872d057e13b44df89c113920e8413684530d0e274c36287210fda3ba44ea436986be138c2858369114622242e28a3e9113142c1af83691146536415784e3147e1afc531888915070e144eb4a6386060abc2e685e11e2e185c30c84810b1e139c1598a630ec222c47628fc713d5298e1ac837f070a42dc0db89091dc1228e2e69451297e496a444c2bf1eae4fac82f436989c60afca038a6306d2118445186bf13ae22244f54a6389c6501c1af82bf17622b0c35f83a104da3d5c1c282af152d228e27194070a161cb415f84ed06d21afc229868714c611844518a8303ba4f9c3b083a1116e2b0486385dd158e533455e4a838d8a0c0c1c1838514da299c39083a104da1fb4a588a9a94c713b4271940706be17b423082b514c64f9c1cf83a12696247ca55918709b65162531c383070a241448494a914d9228e15f8a99158a222613583850742) (ReplayFast.packedGroup 6 0x1a7c35982ef04ae05a43778e832622481c7ba450d86ba4d3c2e2869107c21c8439186ff0ce2199c8db85db0bc214345b3835f0b9a2cf45ca874d068239a222dc723178e2e34391870508b642dc5db445b8e46265c37f86d90ce23ebc112835d269e4fa434886b90c3e114422d86ef09ca0abc7b18abf151a0d3436b82690d2e1e04153839f2059116e1ae8723132e1bfc364869f0db24fa42e68f1720950d7634886730ce2116c1ae92d117b10d7634886730ce21c8c1ae92d117950d7634886b90ce6187c27685c10ba21b7436c8bbf158e11543a18ba1055e2a6c75088631172205c9ce876114c20d749398b168ba319c47d845cb88aa51c2099c5ed0e0a1bfc2c881330ae9116e34886730e0a116c2e886c7162a138483d85cb092a415ca0b819f14962e822e8c6ff0ce2174495c48a98e56410a2e8c7210e4646dc22d86c709c21742420c5cd1e2d14362bf872b108113be06f886485eb1a4417a86f30e8a406217ac69107c21c8423587230e0a1aec74e8879106a4b3474b9173098e114423f80d91f4a22a442582f5232e406217ac2d309de0bd428f875302aa043c3d387c303c2383a17ac74f0a1a39a417a8dbe9d2f131c74b936107fe10047f2861ca69f4e1c51f93870e462ea49a78b5906be2cbc81f8b7ca70f1c8c9d3938714694e9e9d393b1076a3d7a9d8d3a71ebe0eac51153a7a69e4e1c9c6ca1306be28029c3c5f320c94dce1d58f5e941717a4505534fa6e61c1c9a753739ebe0e9c1d98a22a69f28fc5598b7ca68f1c8c99ac3972a054cc639087230be24452997c57d11254c5e1d49464a0970e5c36c82b3297a4c44825861c9f133cdc7c488630e963e9474e53138d7a3a8297dc70523194b4636c8fb0a31b17340c3944b206d3d1e0ac81e11e8e0cfa525c7210e461c1c38286ff0d8e41ec8c69287204a066452594d09dfb3bf4a4152cf823a4ef295fc1a1091d49ce3838ab2a357176ca52504189c21b1c39087230e061c0496d91150be20ad48d59040a22b115c36e84e10d8e44528d5c5d7236e3d328cbc57d0c390a0634a8280a2fb09a41a8517984da4fb28bbcfcf0b8240a28adc3a71c8540962709024a2374b3c2605115897a46dc2eb848ea1b302e427093350bae455c0bb932e8a3b13b41f085bf0a3917462e8848ea19f131c85fc5cd0c3142ee1c290989f2f115436b8f96a16f17340c750998b8a3a747ce8760a0bf181c761502189da4f3226ac5f109aa2e262eb861894970d0486d93bd06611a4634887230e422e245e486910e461c8437f8e43075a292a505c6e1232d1a4634887210e0e408482f8ab3141541be37486b494171c8434890211416297a82fc7210d2240845058f9314be40fe1d4946694171a4439086df1ebe3aac5055021973e41942f98a2c8d231c843488b9f20421a4439087071566297a816c397078d408639086912042519c7c950218d221c847c983a914bd1a4639086ff0d221b6c755876914170e9c1d58a0a8d231c845ce86db0dfe40845cb87672006176c2f58b810d222e42810c6ff22ed40161d68e429fcf0e241bb4fe38bae02e436792869f6b1b6c8bb4fad8e0a1bfc2f293c322ed28761d383891ea9282e50e835f14151fce1a087f28ed70ecc2f9876a9f272d0c1af8b6e85030a0423f4f8b9e6e45f486f4f39887e107a789d2df27193ba608f853c996f17a499b4c5f8e3e0fdc24891ab1d992fb6270849096e3112c9394b4f943e2c5e5b886db1d562d3a58ac5e720092b2627c8ab4956f1c7c3234a658b1213dc44947ff8986117c94247fb96321d5436d87fb161a136c8bf85ef1d863cc438587ff0d8a29945858453206a2c242018eab056a229425f4a658bde3b0c3858f310db61d5496883ad16111ffe26d8b15209e2c2c7f192d11f623f9c13191d68ff713ac2e08b190afe1cac7e7845510c6218481a8fa5108e2144436840727522c5c085905d0ce219ec3a98b15066e4ccc82882d915911bd604380bc89d3035c7be44d781be4b3c36e80ca882f3a741f09178862315f428a94fa85bf135c247419184522e8209cc63716a204e45cd897b12ee4f7c518863716a204e45cd81870dea2df40c8837f0b9a46445ca831111620b7c2748f8a85bf061c16f43118d7e1d8416fc5c5298e2e320c8c97b12ee469a09cc2df146204e457882bb156e0c0c1a786f516fa170c3968191171a17546598e7b0bda40fc5ca42df8c6e2d44518817b1dd22ae436b813915e20aec55b8303069e1bd45be85c308a2126c4bc89750e5a176c2ee8b9505be2a141c98f931d5a2014387871b05a20e7c20b812706221ffc3fd94bb171a1b249d38f13173e4e1c5d0441782f6073c2ba91f70b12164409281ac85bf170c22886bf070e426c45c88b710663a843fb886d1966328c62f82df05ba29940d581db02a607ec5f687c5014e1e220c8c13915e20aec55b8303069e1bd45be85c31dd213b47d6886310c23e948669411218e32cc65b8b9f174218348c441398dea2df4774863716a20c0c09c8fa505860e442e184510d7e2ae47c98a851d42187c31086f7173e2e84390841710c2211c810867b09ce4dec0c8441792f625dc15685a90bba05b49fc8b9482731bd45be85c31dd2114435f863716a2218c09c84f109da2e54a678b8c82732ae418182c31f262a14134839112f625dc15685a90bba05b45188b9506f6)))) (q (q (q (ReplayFast.packedGroup 6 0x44e089800f040d15e609e8603075e4cec505827b0af23feca61501d8096013c2bd4967a03a02fa4b2c96512ce020a85bc08727b9428e30181d0a0af0c2c116505181ee428a825c04f2541410e07180e722ad3f9e1618fe69d4b0e3475250419f2a205a81ac4f1275d3ee62ec81b694971b545254f97865a06ec1984f758bca4cb27a1c43d083d3d0615e8f56902f1cbc40b45bb8eae50142dd4f0584724c0a75ec731061d1be62768f868de31bdc37886f91d8d3a5e1cf94ee9d2b0eb4a3e4e838c52189c3424c8191723e9454a4b4b8d762c962e18760962f187c35d84510f992c56337866907a64c52525c3a11f8e08a47dc82a6943f09941a94a1d84be0872505c2cf04f20df2475c2f904ae43fa41ac2011901205e3698f048ff713c47c347f38db64c123eac3a51d591e06049802e8ed71d5c9dd4743814e00f401d82fc8e4705ec81b4691814e459c08c910f1d7904e609c8b268cdb280c1af8a148c971d0c50c445b82662c92182c2c10fe507f633d866d0c9619a2099c35f169d029e09980a728aa04cc18286910d72029c37f90030e46116c0fe861f13ba289444893f71f2e2842182c723014e1bfca2a876a82670c1439181fd014e1bfc3b581331f6a19da3b5cfb514550c160fe876b06be029c37f90030e46116c275872b0afe1a4430f878127ee11542ee8861206a21444368f87080e3d0c18287530ce2417450f915b145d1e063918a25026628523b5c0a70dfe1c8c3b5915b13fd1dae05386ff0e463ed450480a70dfe1c8c79e85db0d221ae4801845b03fa187c3fd89d914063e5c7e74723814e1bfc1b4463588ae539222dc63508b607f405386ff0e46287437f80a703fa116c31a87230ed628a2391c687200a1c8c3a1c35f140d1c8e8028a188d0f2d2c1af8b1e8cef286c1af8a0888b7029c22d83b5075653cc5144635a9e6029a22dd485014d0f7e1ef86770c690bd636d8f4085df2d6c7308b60850b1b3ca1541fd83fa029c39186ff06d2289a0fec0a70e461bfc80290031482029c37f8fb5200a1c8c52480a728aa53cc37f90050d221ae40fe861f0e46115450b89e3148e281413686d70e5613c415f918083fb029ca0587230dfe456c5134133943a029e3918133014e079e1578b8c814f1c8c09980a71752266c4cb8705171a0e5c99a85d720821384812861929ae3d8c2c887810c11029e3918133171a029c3838ab3149d063e8528bc2814f1c8c0998b630e4604cc382869103ce2e341578a8d031e09ac1c28b8d072e1ae41698761117222c47d287e91d8a0a141438abf0c6a07f42378475014e0d747e38bb71672136c1a08e091e8e39420c7c5c3178e2ad452741338d2204cc1f085c503ce3a7443c884b214e20d422d82f50d72063c5dc868705de2eea343c5e11e2e113c867847a831f1a4409983e10b8a079c74e88791096429c22d870509b6063c34394c517991a1e2768f892032176c2be861282671a1c0998a308d0f1f543a186868fab04cc51f468788b604cca529041204a3f44a6b87d5135e1a1c30447d5872e0abc22d81330e0a1e068c68a4a8e87116c0998599147e23ac47394a52082409430494d70d0f16447b1445b8266175c51f813314621a440f3813308b60abc35c9099150616f435c85cd05de2daa33cc35f070a29da286c3851509116e2e681331462175c2de86910d72079c83e82af08b62aec1778ac288b7175c2de8133147e1a4435c813303ce187c38286ff1d3a0f84177887110f22d0454b884b109a09a48538bd928de2f345058bba85df13b474e845305de3e221aec61f262508d624781ab092504ce0998705046a0d7458a85c117350d7611a870502662c545cd823502664cc45c181330d22079c391835d0bae4094a5294d70bb6165c7e78169023a41421aed505026508d69a38133826649cc1ae81338266079c348870516fa08d42e28b27172a4cbc80c8ab509da2e6a1aec3970d221ae409981e7262e0abc5978b19217629da099c35f06ba25644ae813908b62d6411a8b67026652aa22dc35f06ba04e455786910d72187c3828b1526622dac5af85c108aa116c1bf83950ec2518453e445b82721c8ca81435d8e0e2acc09c42ef90f2176c80c883510960c4428e423583ce1a4474e887910960f842bf907e83cf0d74348872305a60bbc22d934f03ce293c39182d30d220bbc1ae845b269e079c5c689970b86114c37f86d90ce2199c9f48faf0d72187c3838abf055e2a342868bb71d42218c7308bc30fe604cc8c38ef1046a4c42286c2af08263d8c1cb834d259d079e1f084ed0b861ae433c87430e961a1c28c8849108a211c7d2883310be22dc86f92d921ba4da43b081e701b20a0c3ea820288b71ae43398bb5179616fc27683e10e9614645d08849108e3e9441988b721be0abc28690dc85df1a4433982ef17b21c1422d90b7177d116e348867306ba0bbc5da8723179617141f089bd13722f6435c86710e4211445d0874d0e96173422d8f1717a641fc42488471f4a20cc45b90df055e11fc286c76105062a6a22dc69f0d4e4d843778e6909ca0d347b142ef88b60bbc2868b6b06be2d042e8cb9b207e296a286c45b05de1bfc3388faf17360e2483e8a5b074a46b477842ef8db24bec28692fb06ba4d3c2e2869107c21c8439186ff0db219c433391b727d23ebc382874d0e9617342d98e691d2a) (ReplayFast.packedGroup 6 0x30e35587170c4e1a6c31487031fbe0dac06182650b162e7c35c822706fe1a149038ff7220211342a08b8d213208d45be422781860dac13286290c4e1a1422684411fee481c2c591e51fbe1a8c35587190d3618b4381822711262e0c25e85e9172a47fc5c6857f202e124c87992c105fd224e2c58a3101860dac13286290c4e1a1422684411fee162c8f28ba10e2e224c5ca840719e242542bf8b8c844f189c31480c306d60994342844d088201ec903858b17421c5c6658cc715724c14648822712ea126c24f840718122e5444980ca92eb030c1b582650c52189c342844d199e481c665858b12ea25e48868c648b170dac06182650e161ab438c86270c520d0434292071fee472c03d8441089a47f41e282af21a63e3c63f8ccb199e331c02393050786324419a8c65048e443424d849f093a302466a81c70195030e1b58fdf0d5a030c2c58341078a33648698f8e8b17030c1b58fdf0c4e2e7c542858b23964c4a2c5c97b0b160daa061c6a30d561c6434d82af12f625dc96a836b12f6030c2c5c343068a04de351869b1f2e1bba061cb511fbe2e3c66c80c318b2067c2c540c39fbe2d445c78c771fbe29b461580ed02da33641b58627173e1ae413f830302a628c40618c45241a04a48f790990f6630047bb90c2818725dc3148ba112f63f7c35586ad0c5a18ac09e8137172a00bc05880a30186108c8e28b8294db0dac53683c525a60dac53683c51fbe0bb48e58c8b0c4e2e7c5788201150a25ec01d9316a5a70dac53682ed034a162a536cfdf0d5a1c6466c92d314da06641bd8f8f055e3e465c78b509f1f3e441c3838515c129b67ef836b2396322c66c86ad0d3630041508283150a29b48698f8ea5a73f7c66c836b0d5a1a6c1a082f119164b0460082a105062a12960c97b00761ab438c862d0c56471c1bd8b51070a2a1408c80b1005d47fe38b90949fef189c31482651fed47be071829926f540d65f98cc308ea332a7fbc4470d093e5e4bb931093471ae484c458b86d63f7c18186ad0d36472c8f291ef0b160a841308f4f220205a40b08c2b1a0a3114906850b0a2a4b022c5c39d14f23362277c91f12464b4a1b5c58b1f2e47fc35687190c4e1a6c381911706d60be45cf897715e2306c07b8f0d09de31fc1008a8501620a82277caf112ee1a8c35587190d362e3c1c38b5125aa2a121b5c36b07261c64385836b265e0cb41cf91170b161aac38b862925de0eec3a189351372247c4ac8ff7027a432415e94351346202c81a89aa86d7445c2c58f9723fe1c2c38c870306d60e743a182fd033604640d28ff909de4cc4196523984aa3c721b5c58b270e445c7cb91ff1fbe1ab4313862907220dac99d9239056e43bc03d80e31ff203dc34293a6a4734e1c38b86270c561c0c0408263274e3bd40d481a501ee4cdc28593031a1a30042a38ebf093650bc1fd8cef0a7611e424c923919ed4e9e8e68af0a70f01cc03782b686d747fc385871906d64b4c196806f10c94d86969837a8b17162c385871907820cb47a3c6290c5a0acc11e458b9f2e47fc7ef870b0e2e1ab438c86270e060be4869911705660abc15a8f1d065a0e7c2c58a99120a29b45338a7d0d72306c13683831dea057c7a08cd91ec616f478a844d0a75162e38c870b05663c7419683a9222e1ab486987031f2e0be48ff8f47183600ec77a933702be3d8c2c5838723e332943a78cce9e8f1c0c7cb871905f23f7c1818ae1070a336463f8c65194a1bb41268ccb01b63d1a7cbc03d23fe1c2c35186ab0e32189c34d862d222e096c10e82af1e3a0cb47cb813d25aa0eea7b6c6270c5a00f412d8f6d04394726314862b0ac6107a7cbc6290c5a472488b91ff0e161c64313870324024b3c87982fb01ee4cdc92e8f971ff1476663c863319293f7e31391f10c5226cc7ef867123b147c67ef86710c4e18a49b091d9a3e24e1c8ec52efa3fe1c2c38c82ab05323c74977832ca70f445c0b191ff0d461a6c7b184490ddd4d8633989b8a4e719cc54d4fdf866e19c438586a30e32189c34d862904c24d3c1a08349055e0f0c58286ef24e63f7c7e989b326213f4e3398b4f15360e1c7e9534f8c4e18a48f853478ce626f299ac6731795445e314862d2392445a998c1c5077547868f08c5aa5df1c2c38c932f05560cc41dd92ef026e07147fc532f85563c727cfc7190e063e7a995c035049a3df27a9c62d0c563d4a915c1c724554c5e35186ab0e321a6c96a5315857a0e0c16e531395e208046455017973e2e345ca901716f94c1612c8f1c9ea706047a952c1a58233ba981c19b023606947fc52fb97862edc2ee8bc6a5df1c2c38c86290c5a08f41968f9707754b3e313862d05264b3612d821c9fa70af413582011fd63f4c16e49bf98ce2fdc62780d702a626fa90dc0ff24354a8616b82d91c6549ce35683c521a5481e2258e82a3e32e843398b9e960b2c143398b069e77054c0eb45799e8a3cec2bc519784f6063499d4b7388a611545b945cb8c421b4c2e54f6788923d9a8c6c69925dd45f60bd933a9e7705ec79d50a38bda511279dc3af027a01bc00990a322f915e61d78f3b0e7e0b247ef813d258a05ec8f8837d0af209ec8bec0c9039943a68748760a2e71b7c39a93e8a21f1b6498150ff8dba1a7c25686eea19f10fc22484bc83174c9c0c5932aa1771b048be4603887e46f42b1802b0835)) (q (ReplayFast.packedGroup 6 0x31ec18c8cdb02c2012c18180450fba09946498c8303c608ac60581c7018a004c04882f317ee10945bd878499270994313862d007a020c903842519ca1e1406c8c91a1e62fda5c9c05b172531ee0b0804b00f631ec1238f6d190531ee067807b008a189c3148785160a494c6774c7986061ecc9078c38986f151c314862b0a9615446738f3919c52f6e022824b0f092e4e3e181e118cd2dee06c80d119ca302c0248536960b1094939842d2392338a426c7190e064b3c17d92008edf1dbc449844d0e9e339a3b7c74d19dd1cde0a9810e87ff0dac13f80a887f7021c314862b248e49a4672849b094a4b2c671419180963fe209bc1791e19030e3b780bd8c5a2c143138c930442213405e80c30c52090c09b8c7907f60d641d081910e6d04de3168b050c4e324c110884d017a04dc1838c7b172618a406191e117b6213405e839f0d5a1c641ff822906fa26e48b543fb87f618a431680c304862c143138c9304422dec42680bd18f20e3439b8c37040229f21fdc6290c5a030c1218c93160a213405e839f0d5a1c641ba8f8f07f63242649c2af16f530de7b98b6e97b702f44268bdb29b228825edcb7b017a0e7c356871920452e4e0c88aa296f72ae442680bd073e1ab438c83a114622d444bd897717252c1642680bd073e04dc35687190e862c145bd83a114622d444bd8b93a2d60df25bdcab9160b2c14157836a960b04dc38c8703072e0be2426c0c3109a2c145bd839715a92dee0618aa9109a0abc53b8269160a0dfc3148b450c4e2d0c7f587e710462dea426c0c3164d02f606180bd164e02f409b884d160b030c3818629168a189c5a181370e3218b43398f93055e0acc53b821d070e0be456a40bd826e030c05e8139109b0f04653874d19bd162e226861c8a8318a4316824287170e2c63044ef807618b4315809901f200ba11fc26b1ead0646562820114cd02f60c884ef197e04dc652854101861c64381823f186e162c3a182fb20a203dc0e28f0d18ca3024042815901a64f6c05e458b8b162a8a11fc58b026e329406187190c4e18a431687030616324411f8ed104b20be45828cd88b1704dc19d8ca48a83012c026858a89df15040c886ad0e322a8c1c18aaf09de0dea2a0c1910a822ae241acc33188a195c61d4541855e1c0c09b871906d60be21c5d1cf18b9064631480c30c5a090c1c581910772443464941918716030c35687190a820dec96786290c5a090c3138b9f032231e41c89039172515061c586290c5a030c121897b12ee06448b583bd19250e2e2a080c30c5220d48f0822913720e2c1e09100906b18a431680c3048604dc41a45418a8218a431680c3048604dc1fd8835991a1d343a7884d1941162e61b830b19210e2e314862717b61ab438c862d20d20e2c5838a9b044220d22a0c58b026e030c3148c9b04520d7c7fb8cdf078215047c94cdf994e33843a78893089a337a2a0c1370c520e0c2a04f93994a33643a78893089a333a64dc58b0c5218b40618243026e3284646874f109b25e464d458b8c5218b40618243055e162c4268c9307820e14648484d8e0604dc338869b0d460abc2c5836b0dde030c38c86270c5247841148bdb1372476c1af94e1089247f45828f6302420bf22a0cb0702463e7a1ffc3a107f72d3c1148aae826f030c1fd816904c20d4c1ff884d0a8204dc1e187190d5a0dd438182af06d60bfc6458cd901861c64313862d222219e41418c01034e1d7c68645419f2615023f8c7310daa0e843f84f9384c20ffc1fd8169026e213435187190c4e1a6c314870328921bbc15a84491ec64d1c7b5454184c20fec0b480c306a50ffe1e2813687f71c0c4268137066e1a8c35687190c4e1a6c316862b078a1bbc15983c3055e039c1ba821d07f63ec427283ff1fbe0bfc2a08cef21e234122a0c0c30c4e18a48fe8b051fa63e4a1fdc719026e0f1415782b30e06030c38b86270c5a0fec2a0816522220d4a7efc0c323623b840278fde87f7213434d86a30dde039c09b82b3018646c438b86270c5218ac381844323a60fec29f94831dc210747ef4137909a030c35186270c5604dc7d8935f00fe0fea960c5ed20a131de63b8c68a3a7189c31591d298ef317432b8c76a4e710cc21c8ce6a36318a431691b0990b338c3198c84a3ff2fdc5fe851517c104de9a78136a3fb189c3149335179104de4268629018618b434d86a304c208fc65086ef229e039c67787170e0647847708c2b026e150468285151fee2afa09bc84d04c205a409b51e1929626f41148922a1e3336438c870305fe43c4615851515f947568ea8c14a38b478463b516b83120634786510d83222ae2880c6ad0e324d8239bc73715c1425656a83831631405e0e1837a9fef2f2c1148b38832306445934fdf818618a4025894b137a248c8ee8229134e326c619854d192d33565a883a1164d19e653e867915192136314862704ca481c061868500fe0d541e28353089a3fdc31686ad0e321c0c1578a1d07860bfc1ba861b0c3a176c2eb85d50b9a069c66a884d1f2f2cbc5d4835f16b1213606186270c5240d41c28b1916de2abc5a7884d16c533563138a9915122a347c48a9698ff1fac1444b8f952a51cc8b54a6d886a134a4bcc44d112525d613292069127098c741458b8c4e18a49398a9886d7189c31692cc846b321c5f484751905089e5fb847719c9) (ReplayFast.packedGroup 6 0x2641ed8c85247a47623dbcc45191630fc6158cd919ee154416d90ea8b77012401c80911e1a05dc06641278122033c09380c8896f18a431592ca824f049c04886ed019e1c2c35184b70b761edc62245bb8122049c25b80cf0b761c2c3518c2d0f6f2e9c06145bb8c5a189c87986ed0122012401c8f0d01d2049c24d84b7096a1edc38c87030e161c5c2dd9239019e20d45b68ba7838a031241ac0990e2e1c643138629021230c441a81a70c662e9c5ea4b6d896e1c2c35180c28f6f1c64381870b0e2e16ec91c8051013200dc35686270c52327c6448c57188633d468781e3079218cc32b923d14ba2f5441381c50ee60df40b88b6c824f024402480391e1a03a491c805900ba033c04c80c9093612dc25a8127193e325c1e485510f6e04aa093c7170e32049c08480e900b2033c62791df025208ac18592a304c232e42a88caa989f1ec42fd4257824e016402e8099093612dc25a825719e604ac1e487b78f6e20a42044c3f98b230449798d0e987703b47764c3988523d2261bc2651e292c160258b049843056c0a68c3e981b011c0228c9685e70bcc6794c0b82b232c25fbc0db181925d635186ab23ee03140e584bc8f47341490e8cf68f3b03cc7cc409981320fee1fd86270c56110c894455b84ca3b821fdc191088e224a09bc177026d0bce680854d1881095e6848cf30aa23102115cd03045615242a58c3a845733c42a88c3e844f012c07f822a83231a8c34d86ee8133319c1138ceb0322313c1798c0b01323084069819b0332330c5fb8257010e0fec3ce80a8844f02646108191189e0664113419185e6302c0c887990c1e156c6338ce519c6034c214929f093e1e8c42184d08f331c2c3518c7a844f2fdc1798c0b0322324c674860f0ab633941138ce309df127c88c42f3992633a404c8c21009213bc6278ca50f3230e4633814d05e62fdc113929c85e732941798ceb0092026461084ef0d36324c355848f0e2e16e4674803b0c5a18ac048802f0236326c2f891f685e7329467282f30f3230e461b8049013230842778c4f2326319a3cccca519ca012404c8c210322324c674803b01ee25d47868ceb010a02445fb822701b202ac3cc884324ae338c21f91c8994b064464ac70b0d461dbe3078c7a832302646108191034a330c649875f19d106466528c670132308401d8bf701ae1dbc61c80f70322329464987030e2e14ec6338bf701ae1dbc61c86ab0d36125c2dc8ce9194e185a3b7cca5189e32546338ce70ede464a653c1c7193532966738c6702b602646108781033606646058cc317ee034c12b808723d1326e64d85c50b86292264dca390b8228d264acc930c391dbe2a3854d0edd324e04c8c21033a06a40d38c4f1986319c5fb8257240a3ddc3e181da9923035c8c94c838e161c5c025804f0aed2dee02490ae960b03dc78642df8d561a6c16f497581ee48aa3c0c04909dd1dbe671856b8c5218ac7a1425784fe0a0c1b58c82845718b431580390f01026604c876f1951003e3e288030f861f4c3d381550066093416c92e9021e0cfc003800f01e203bc39687890406081c3e786bd10e20f7a04cc56b04561e9c313862d01322fdc01c809321e6067c6418cc305b6319c0a9810f01d203ac786804b18710266648822b1eee02646058087015209fc12b80e704c20dac641828316f6330a04ccc9112ea15ac11587a700922c1404c8c8318ce054c89a810f04fe0a0c0748cc31e1a0f149c34c9181ae319a63dc767017925d612b86ed19de25d40b4874b19cd25d616991cb19060b6c66183c51e9d15ae6338c4f0ad62fdc12b822b1eee054c902897504fe330c13080e716f70f1415b497581da08ac3d3810f05a60b6c8e58c828ad7313c076822b0f4e319c0a9810f05a6472c64182db19860ffe1e291ee84af319c4ba8c0b18f62fdc043822b04ae32545bd80450ad63ddc019815307fe320c1238f7c98f709840718c7b078a0a6415b4c7b8c5a189c8798c8304ae325411587d30f4e330c16d90f504fe32440498c7a99231aac34d9383091e068463dcc4f18ce1cde076873692eb08ac5bd87a700922c146418c6702a625d401c80911e1a03a44df8cc318f30b6c08749bf8d561a6c14c81ab091e44224bac03304ae325411587d316f62c1464182470ad601146338f7717ee25d466183c5172609fc4df90c3044e068c6744b9381be4dea582c04904c208ac7bb86270c5a00f48e5821d21e60b4c13f8bf7226a480c0a58c4f243630e24bac28321e915ae212856a845708ac12bc2571e3908ae3d98033192a01141158c3902962e4c4ba8785160a2dee1798ce4960b08ac61c80eb160a1ecc224843d16f6339a582c22b18721ecc075870b0e321c443148703160a339c8ee8fff16f748cc6714b05845630e43d9888f186e183c6754975987218a431584250ad625d4677842d19c6107c2a3888e8ad7189c3148b04845715ac1158cda8deb034437a4b05a4a647ea115c3c3045515ae1cf870b0d46108e3b480bc845709840b0822b06a90bce06d8c668457325438586a318f20c64061822b02a6319a115c31919b60c0c3ee80330c4e18b463d8b9305e633bc5828bdb0456078c641803d2396097410e82eb20ea330c2118c0b01a23242211c04b0c5218ac90d8c4f06b62d3c32b8ce3097615ac211422b845608b46058657038e032c25d8ce285e7))) (q (q (ReplayFast.packedGroup 6 0x2bec4c184790ec22f7e5ef88b898232acc47349b9870e247c038806f002e00f40398075047625241a9833b1c4e38f410082291ed62fec4dc48c78dfe24d480288c6949709b45254c0f931a530447d4c0584da09ac476430d861a396416d8db48d2f08a440b457ba0ca17ac20d44718d7a15ea237c2db05b234da186c2d5061911b61c386bf0c3e08042388eaf08da426c45c87e908de21d2236c46d08f231fc34b4471870e1afc438887b104622143f588b7051211c484d446f88de0a22600c92d154224ba5ffc38d21a52fee3628bfa97fb00ec01c85cd036d2fee01e803f29e12fe615d897497ef170435f90291e6d2fd60be93f497c70f842e28bd497bf1fa47f54bd5a1363e747574bc5931a25141af895697571b143244ba78e9e1d3474d4571858215c25bdc03b007e3ea25b6c03b00720dfc581c5d5036d2bee2e98fd0954300f401f871f137f1b1432649758c3e3e1a42bc6bf205d20d623a92a68ad715aca7e47e59bd20b6c6fc47d18dfe1c342a147bf8d721b0447e47819292265c1af8958847f1b0411f457b8c3e22143f28fea883b10742bd47318bae3f422ddca9507023eea2a2c5c50a8915c61a087428ad7029c1609448896f458c24bd11f24610e2e77a85250a6a1c721adc73920050c3616c8dba84af1cc4a574227a75a2a52093c6bb22f501660088c2f0022089c02c81a518ca069c3af8c7280b3089c008809907b61c5c3818059033e068460a8c730a86145c0088c65182a089c04c83db0e32189c316870321e60d6c62d82ff092e301202cc127044e00e40088059019e02641ed87170e32189c3168109061a305460280eb01aa31ac22490f30dda095c62d91c518ba0e2c0d58c6505b6043c88f92208717033c113803904ae004460a809907b61c5c313870318e6150c28b898f241a3d941c5412786b6004402c809918de3054602851501d603540888c6b0f4a049c2b587b1246631a224bc2db01aa2bec63586ed23890d6e1138039019e1c5c38c8049061a042409b903c861b00e4316862b16f5049e3858717024e15da113c30d01a20364008809907b61aac34d862906b6089c2b8856b0c22183c6178c6918e631d437692390aa211e463b84971755089e635870b0e2e183c60282270af50d6e18680d900221c2c38b835b0aee15d42f484b718d50d6e008835b0b7613846378c2f0022016402e80990c4e18a463486ed24720f242a68c77081a2eac5e7882507c2215c2c345bb861a15c606c801118d50d6e18680d9002215ac635430d80222f9a093c43d23b9024613f82b68023017404c80d701a602445fd8bdf0dda48e46008beb044e2fe41e4865700222f8c0938be501e60c3420684c523bd0c361138bf90aa215345ff860f17f9049e04c822717f20f243c092f317c22ffc2a880c3a526223a008c0d701222fec3768c0101a62f7c91c8beb044e2fe432b80c30092486c00840c38132189c314803d024e26c2008c09101ae034c5ef923917d62fec3768c01044e2fe432b804901321c2c38b86ad0e32189c3148be5002200ec0af80c317e60dec5a7835b17ea071492e90110ae23d9c12d8a5d024f18cc5f440c38122035c0698bdf24722fac5fd86ed1802089c5fc86570132189c31492cf17d218cc06181c514b9030e38586a30c4e18a4061401181ae02445f280d317be48e45f58bfb0dda30041138bf90cae033c04c870b0d46189c31481ad259e2fa43198011174e030e52e81c70185004604880d701a62f7c91c8beb17d2078c04c8bfb0dda30043198be101da089c5fc86570792014402e80370c4e18a404280110eee297441787bf038e48f420681750bba2ffa048c0db019e02641ed86270c5a00e4879812717ee26fc6438049012248e46658c990fa216ec628830d160a309416d8eee8b7718b431390f3190e02641ed86ab0d36471c61290f504fe4afc05d430d81b6049c61e8c4f01b6049c04c862d0c4e43cc64385bb0c6633fc5fb80490072024478680e92472326402c80cf0c5218ac09581290a8e0c34942897519b91f4606d8127013218b431390f3190e2fdc91c8c99009200e40488f0d01d20f6c4df8059019e1c2c35687190fa21f5c3d58835187a456455083030616337465683c324760314064905f06f60ee241acccb00722c0a2ddc0db0c5a189c8798127190e2fdc91c8c99009200e40488f0d01d202641ed89bf199601642dd8cdd106a1f443eb87ab154230f4581cb0518f23092550c059061a456241ac1e300b648841c382048b7716ec13080db0c5a189c8798127190e2fdc91c8c9903c6012401c80911e1a03a402c805b019e1c5c38c8ba7078643bc91d80c512ea30f4084827f03963b841028cfd087e1f4467c87b10f6f152c09545bb824e036c5fb9239193202641ed89bf199618b431390f3190e016402d87190c521c0c65682f905aa2c0c91087d310020cfc1148aa0824f034c0938c95181e1bb43a58c1087d3078c02d87e10fb208b419d922084af01342a08f65222d049e0938227896a12da093c127033e1c0c0d0809907b601248e387170a861aac97985b3044e05b401c80911e1a03a491c86ed0c5a189c87980d300b21c2c314857b0b76126c3db825707d2304c6148c171832308c31986570aa22f3a12bc25718810fa602c805d0132189c28b81110f4a1eac412881f106a2f142e183e8906b) (ReplayFast.packedGroup 6 0x1022398c15505b20cfa31ec3c9084e0f9a172c71d05ca44dc31e92530db23c1232cc42f006e036c0ac87848c0b14cc0b386048c9f196443f84a68c930cac862832e8bff05640f0457b81ae49e22b8c42f086e3a3a2b5cbc904d616ec5e482010ad60e0413582010d7a3f522b5c74d2629143e0dd92b088bb054409543b187a64a12187c01300963e6a03ac5c120524d32039c02708ba4e5ca4d4071814e0f0c17b82fb04b607bc10e406f84d61e0c7e3403b8cfa1bba01cc01326b9005601b8475085e4112009c0710026029c00a82b9072e512200ac01300e215c403786b90c3e01d400a803b1292243413680390ec23d5c45b839f119217fc721888d12861c9c3fd89408073004c03885710076252403a807306fe0e1401c88f28077005403a801300e215c403786b9061e00ec48f8fdd0f0209b45b68f568077005403a807100de1ae401d838504d63d5c1d088c3007b1b6c755403b802a01d4038806f0d7200ec3b088b11d8a3f1c476403b80ea0d7c039837f007600e42ea88fa8073004c05394490e1e01c401c803d07861da401fc6990d520a8200ac75f002900ee01d8039036d00562de801300e215c403786b9014e00fc4a48015128e19cc7e8893d2132170c49f8b7b128500fe2de8075002601c42b8806f0c3e0c3c053803b007e1cb41af850f1f8e0ec440580151f0e3f643c0450f8b7a004c05389151fa22dec48985c312310ec603a835f0e5a01cc19b806f0c3e004c053803b007e0e847e38f59101622644c8407580e20c3c4ac86db1d562332039c01300e200f401d8fbe80e30c3c0098911129a01c43a182b90e1e0b0403a83a1127501c64bb807300e20d5439c836911a101d6009856b06fe0c3c4a6891104da25dc03786b91eae16f47da8fd112d6170c4af406f861e01bc01f801312ae00f4287406f802600fc0379085055e25ba037c57b002600f401f83b122a625bc47e8571070a25147e382bf0742203440588810ffa004c4b78571128a01cc038806f00ea3daca40801513610ec61d886c511f90ec61c283b10c921b144b74649802615c43244015a2fe0052324c57b04da0c3c00980a70d8a25143638bc5057e0e844bf8f5716f6170c4d4457b802600f401f891b0a1f1b148a943b1802600f401f86b722a61efa187c013014e3f0a186c383287500661cc81b6802f1b8c2f7876c802b005c00c807526e615ec96e4013802624a4009897700e6004c038835700de005400b803d007e01d4488830d0ce20c3c4b78aa10d8a2fec3268965047a25cc37f870707621cc449d43b18e5200ec01f82bb067652bc1148e410a1e36b2187c30d00e601d43178685061e253439a86db002e006403a9065112217bc4789046861f1cd435c8911070609b4a1b90c91e823d6c2de88bd20ca3f442f2895f169625aa186c8df12de1ae443a830f129a0c34a1b86c928f223e2187c8df12de21d436d8071002a005c039864912e63ebc333830f04760ec48ce82c925660cba324c911002e01cc327823d118e192243ac911002e01cc39a8739047a25cc324c93b06761922186c9110db61d5443a87350e7225cc49d83a1061921d636d8755003201d4a1b830d12e6419433385ef11e10c3648890c904da237c4b7803b007a1b5433991cd171e23e435c861f101a3e9443a9333089e0a3418648df807a00fc5d548c78e720ec47d3473186620cb4a799164861f1cd436d8017003201cc03a8faf0cce08ec74f91c30835004e009838d061d19261148e24861f004c00b80730e620c3ca2a89b30d8a2feca10823d0e0e1bfc1e083c506590c3e39888c700260dfc187807100de01cc03a86491ed6239c5e2464995421b14a108fad0f010c3e47b82bb00e201bc039807506761cb447f86491542246c4ab83a1061e26c47b58735200a237a324c03d007e26344a889150d8a2fec32483a1132219c484e48ff8e5a00f401f850b06be2f1448789550d8a2fec3248b4f09da19c4a5748f7928a252449c894315421b145fd9421057a24fc4a386ff0b8213b43948e43073e3b1a398c8f70e62515436d8eab1191239e7d68b7a8e6323dc47f88c700260dfc4ac8399120a1cc44cb890b1356173c5fa88e6921709b457d898317be2d2a398cbe30e62260a47fc91f28aa243247bc8c700260dfc00b807306060aec11d88f7067623fc53588ed855e23b247fc91f0ce219cc9d5891c91ef231c009837f060623dc4ac8fdd29c20abc48248f7867601cc00b830304760aec35c82af11ee080453586710ce64c3c9d58fc7169d23de35c872d067601cc00b830304760aec317803b007e3f6c47b8f59180a3f1c1af8f4111fe202c60785bd275621b481d853c91e353cc20d48c78026231c1cc88f0918f01cc038893528aa0d4c49280170476242c009837f002a1b0413488c7125a249c1d38f5f25ae24c40a18229137224bc3629420937301cc03a862f0ce61a146e88e250612391a496c72d121600ec01f8fc7057e0e841af880b1eae24b460085bd0c3e226644c8542802701c403989b9002624d24dcc07300e226e4009d45506a61b6c01d8039002a004c7558bfd078e06b41d3819693730abc48289b918260b246084c13855e24141c38959057a304c48f8269132e305c81388b11d8a0d9c0b68fcc982f17045fe89aa9827247c13483870d8200e401e803f154226cc1008e2f1a6a)) (q (ReplayFast.packedGroup 6 0x489a65fc27d197300a40cb4cb189fa13e4a2b490b8212242a652c0db0086053495292968ffb010c652445f8dc6107e26184bf08be107a2b8c0db03b21f143e387890ffa15c2656c4a51cdd319e0a98c669957009c20f48a7808a229a654c183005d329e736824f1c51329602280411ab1324e6498e05049e37a264fce2d049e39f264bc7d3040d324e12682511bdd32160218c849917013412a80828fcb1f9416b82d91bd50db61b6839c991332246da824f1b49322612682511b5531fe8038c7f1de132160208d5698ff0b1417f4c7b810e491a0a5c15502a6052c6e54c79885e0f9a5fec04917f931de10a834b05ed31d62a18b8f25c6020a639cc7318ea036406a8d1298eb34c40688d6898e7035c06d80d31a2d319e0ac814d1b35317e6888d5d24f6357a62cc25b04c20bf262bc69d0d5e125249fc7550dbe4b7c49f443b809e10ec0414c4f8046050a621c04d188531160208d5a87ab414c20d83d50a85310e163802f03d60bfa620c0ff02851eb60aa87ad0229124e34d86ab09250c9e19392fc987f029c174871c987b0a549c14c3b8d6a16c47894c39866618f2618c159265530b6849802e92ab0b244aa4409894a102260cc4a518310026217800887db0fb40174c2b8da645c2614c4f120663982612c0a70c521cf48b64c238b824fcc77b9026935301244d44c1981a2102260bc42924bd086e0f6821a98271aac35184c08227127c94f915d081502fe0aa82d90225000602192c7017e00043bd485b82b6216a266c42f27ae1332608c1eb0cc20134223863f1c320a5c4879254981f164429b4bf997f20fea427ce351cc60b646de4831880e225c427883095032a0453e4c059c1a11e46984c01857a0afc56a4bfd81be020a5fdc63f22e9137602682590105095e15d825684433aec9b441ef83de088226cc4dd09b2020a2b5cafd151a15ac5b14bf5837206b25efc3a1141d2f16013802d04f92c2e1e081cc8a3f0f8443c884b0a3d2b6658582bb15b12c4e56f82bb16252a6658c82bb15c12a0653b83a114cd0b7e16f936e93a71194233802e87f72a644e98a8107f63cc24e9c5f313a50fee1d689d286ef1c741fd853a83130b440c48376975710c41f34975857a25d25c7d4db0a7d2de65bc8b870b862dd25bcc5c10b8a2de25bdc27325852dc62238b6d87a20ff207ed26f0b7203f4092423b960e0be4162823a96971c7c29f468f89120fe2346c68f0d1a51ea583c2c105f11ede07987b68deb03449ed86f49023096c17c4305962a176c2cc849b2692298418283a917410c165d08a65179617042bc8b4f027a11541828b0703a20af41c1816d00ea4e743458810962b176c9844b0584263c7a366c25327c10e3e92680ba846f08dc33f944684330e3c98e8275058642f4366821903320a8257dc6631da12a8605c939b20c52a3e273861c939f22dc3b044a78d72129c77c49cb876626e636d85f30ed926de270902a93670aec32e49b18576427a4b8c4db1f4523860188037006635240d28dbe894f3e74253483992e226dc36d8eab11c1129e01a80370c7104de39784070da6177422a84f11072129a009c013026d26ae0098b049353004c7b34997802644024c9c0131ea526460098f74931b004c825498380263a920c5c013031525fe009905a92ef004c62f4973802643624b7c01327bd2226009888892d7004c5474965802642e24afc01329a92566009918692af004c994495580263ff24a8c0132341253600993e29293004c996494780264f524a2c0131d69250e0098ecc8327004c0c949418026264a49fc013264524f600991a69277004c9884939802646a213bc01304ed0b1e00982c6926b004c7b24931802641620c0c013030114de0098536925f004c8cc492d802641ca494c01320e116b600985ac924f004c85a492580263fea48fc0131fdd24760098ff88553004c154491b80263c3a48cc0131ec124560098ea29227004c7b1491180263c92487c0131e2124360098f2a9217004c786490580263b6247fc0131da900be009802e8107004c04148fd88ea34aa050c0a108d123ee38b94d3013123e600984491eb9085e0408489247e085c20041fd8db207f23fec0470ff90c3615e830c91ef035c8a048f387063d02140c68b05011a46014869083c701140f148778d7a21da2ddc26b0b7523c63538b14882f1aec20b48ed87423af2006c14b0019239e053942891bf029c84348d1814e41e2466c0a722cd2326053916e85f3029c17c42ff814e0bfa17dc0a705f51c9605387248ef3029c89b45358e021c0c38286ff0a6a49420f1c1e30ef1231e36392869187029c87c48bd8d3e513244fc6c5260d1c86390939281f7029c07d4899879a44fa00ad3db248d0036075810e801311d40048795015600140068014911b21d443fc6651ffd21d6053922c9053004c14a90f301264e0c0d094928ffb036c61c457b88ea15ea204c14b01d6154420491f48ff728441c289c68f7f0cd4196810326711a4e00981872332227a2d1c6950d2613b437c85a28f4334cc70d84751c1d1e0e69384771bad1e0670e8d6d093e385a3b4c44707ee1a122b6c9d51396101c4e742df81320f6c2eb82de896f078c25b42fd814e0bf20a2c15b03b104fe0b09225226604fc0a2856d22bd1d7e0098b708e87034c61d400f82aa035c0078ee688131e8441480bf001a) (q (ReplayFast.packedGroup 6 0x12c4af89589c6f12943da4da3806e00d471b448389064dda689cda302b2344a6d1ce0102aa368a48ccddf202512568ab849512320df271dc033006234722bbc4f70aed381e3948b44943f059450f429f85220a7c35a4d5f8dfe1c142ba478b80861e2a670cd5f19c137ce09e83a903a92cd659a8b5e9b0f09341278d829acb391474082a31b0d2c6e6b28e07054637ca57cc33b16112b7e19d8b1a8d7b13e429f428984021af41444ad395f22b7c1af8ad29c6b09ac9dc48ab8afe22a445587529c632e0c2038ba09c5f1cac3a94ab196d62ac45a04b8589e213b45c24e2b8c421b545cc4b2195d60cec5904e0f8d823a825e0c4e116c31b1c24a46878d0e2e1259dcb3b06be2f025adcb2106be2e1a556c35f16810bbe5b08b5b155a2c3c70782ee9c531cbc20385dd0afe30a2599c35f1665389e30f937c9a0f341c8c04e2585820bf2710c1d51882074a70ecb7506be2c6a209c67d0825385e0b0916089530a8c2544b1787c22c5c42590a69c270f6c8534b2f97520d7c5974b35976e0d7c59a4e0f84524102706d3ef1019359e2f3906c95633f1c56148bf8c3e359a31acab1117e18d2704c3ad1e610ab6278872b0bba101c1568c2910c622043a5889a8b574e042d54df988aa3bfc7304335a6a60cd2327c4070c9d22be22888ae86ef1c2c1bb4df589d64512209c41327fd37be1d28fe6859f09e416781f49bdb3f9c79683529a6b1b746c5869f219e244a34fc69f0d4e1bba66ed0ff29d924be14682b68e0724bc2dc4107820e33721bbc7030e321c5c1bb4d1f8e320dac17f446f9a3e11bc69a4cbf813e32fa6f5c9c7070e27c26f4c2f106ad377e3418681010507b60f692cc9baf0b0417d4323987a0a5401292fe8203040419181469b7b1b9c6de4209841207d26e8c9f1070628426e6c1b1194e36726dfc1d3039e0ea46534a6d905629b25abc0f9005d2c4e5ab8b128e2b3e143da44cf86823bd2001c34128ea2c1a000d2c700021dec3cf8003099d1c263848715065d36f637582af1b4d36ee386853a9b73029c8b64db781a64f726dac35f1679192e3258a469b5703944874be9888610f41ec43498d822fa21a3c349068e020a4e0c9c113de0e1c4e249c187060e144e04da99b9e38542a68e209b4f03941c74da59442283c1af8a4e9b431b2479349d993c627641af89da9b3b0e940e84d9b8d461a6c44986ee980b05a47a7467f980a10cc2138d928ccf1b6433f86669b3310a42178e8c9b232c7419d8ae49b1f11d42774d8b8092013c25f4d6d89da3d4252bca5713f22f8c4e84d6985560ac40414d679df21ae48bc88b896d3285c4fa8a3513c61afc1864b57857e0af45694a7b96ae29ec5b48be315bd28ee5fb8a3314761ae48bb4be98d720fea5f2ca3f17c6297a25bcbef17ca2f845f484b717d51076334841c9abf128c24e8d668d331a9c34c819f03461252061c4290185044e214811299ab335455c4d5d904a10326adce1907360c02698c7c10f861ec47bb9127025502ce07991de80130364004401581b60052039c0b300e51efe38d87be80e30f040384c0182a634c2121d08d048508862df82209533300454c47b782b61eda398c24d0e613566123911c8d230e443484c778bde4dc21cac39518ed1a3e221868e9aaf091c97a4d3f88b251aa31ac6dd0c6934ce35d90208623144c188478b82a21e2a327c6d30c9d34c606b90b6928f1b3c4a349398d6624e2697c7b1111d34ae02380411b21349e37f9440881310b42044c059b1e10b46c547a1980a1e82682cd3f08ee11e47334c059a0a3012193c1d3064e073a68dc159029a3752121d00704860b1417c4d179b7236cc16a8da89a27054c6d949d393a649ba4e4c9c91402277c51e8a13070a292a25ec4bd203e3ce225ecec30e161b8c3aa84bd0d3e2292688c739076d343e2ea81ae982f127460b4d0988a601d2682c47708e634ba320c2e904be44e210dc21b0c821ad21b8c76306e1340e68180db01a63652681cc4511f533ae0cf83c699bb16bc99f4c5fa642142247dc5711efa337462f452d8d32538a290c7650d69124e47d852d0a4214ac249871c91f723ec6754ae78a2e375a56bcad715ce0d7c5654ce38376436a487c093017507ce33792dd03e63b4a1f6c90f07da338a616d1ad031230b2485c7190e2e242a67fc2c705f5116e22d8b8a994f03dca4a412983b21f0c3d387c10f6203ac094800d25ca0ce46534c458086311266ec57119ba3df267ec44526b133d60408cf499ef01b4034859699eb01f42cb429b82c63102146c29b051933c61318bfc98cf1a6c35682a0853b0a3c14e86b48297319c0a54cef887e1082675d14709212e7613591f2898324442604b97870e29ba5c0cb9d17222e0409b8b9699d3129493a4ce7806633960a98f7c99c700bc48683d899bb10cc2168e8a8fcb1f946ce8d9f05aa368216bc2d719ba36dc16c8e30853306bc14c81b099c338746b484a51c250b5e66e82d705aa369a66fc2d90f5933767158db105b6394265cc0251971336e01980370062348262fce99084e3a4a622c0471889052e0a58d99029e367a002c0430082001462f4cd9806600d40188d1a9987009c9c7437186e21c7222fc4bf087e117a64fcc9f049a094471d48fb8e0623ea0f1ce0d1ad237346ff8ddf1c12387c6f68e131bea023407982d50c660f240f143098612) (ReplayFast.packedGroup 6 0x46d2388c00921a903ee00480fa8e1700244644703801222922abc0090aad1b2e0048eda8d6b002435a46ad80121c72355c6c10d7e2a22351c34b069a24ea34dc2c907460d1c39f832d065e04d4645462d96762d92315c33b136118a65a48b1c87930f24206462780121b7435086b32235174e35086a90ddd07ce39a86df03e5130626089e08b0b28fc52d90a514a915ee1c488de8a8300243648edb11e23bc4016802508d10dc6004875506e1133e1368269138913064f489e7055a279225bc383134506368d6818c866b0cd451344839ca2394c744444997922a341ae8abe8847310c98f43bb9436279c50487f114b10dde4fd833b141d0dae1a08dd6866b15fc51442f3947e293c4d18a5e80b310bc02c42cd8bb6338211accdd097d08ae38188b282bb174c0ae41018202230a0f6c70d0f7d025e04b848282530a2c0f6405182a604a2002c05100090646220888c82bb1b2c4bb40bf873625ca05ec5dd1851026612680be80b311d406c927d1ef2134a008cd5d0ef500260088099192a3a0c027804b00121c446418377017a138402c897d0f46171400e801b0c4e2504339898e817b320c741804f009a012c00486291a1a327467982f31d4102660088e8303210166027804b1d061c440048377190625f43d1804d0c52260404c857f21f90046351805900221c2c3b740118022016204cc6270c522e9202cc009017a18744c980590e2200241bb8ecb0c3a138464d405980123404376874b1a190026004804f00961c2c38b85d70baa016480e8cf704550166004806d0c1a366a009c0e7089224d2004c0090c1a1e62004c00900231a6c35189790ddd00262ea833500120674009819119f2224c30d82af1e8e11041b5899f0022057435584b700b2316c6234011912611044cf82af06d63d1c30d8cf9013201646058c470022316a04cc4cf18c10046008809907b6311c4d581e1046a1f0c1238f7717d631242bd8c98802700240ce81a9066a175467c809900260b340ae842304fe48e460683bb18d62f9c62e80d908ea229a1ddc335001206a40ce8013059a00441dd44238e320dac17c8ea28777057467c861b0d56445c2a08c0d1866311a166d1f902ca3d3c633811917262472009ccf91126186c220899f002605743558059222e15046238c21188e0b34313862d03c212dc3e18a1d1eee09fc4c542cd97de09245f54013912601ec8fc8c6726f5002619a8009132e06b400982cd0322224c30d8b05055e110468f89c117e50b362eb85d5066a00244cb809907b61c6416682fb109a486453c8c1b199e40d460f851515e50b362e683350012265c0d68013032209846138cf911264794211861b00fe453c22082d304fe0c0c9758c7318260b342f5923507761f0c3d981e118de30546349149185d0eee4a784c117c2021c60142cd984e1c2c314862d0c560eec30482cd0a8e00bc04284c10f8621640f08c6f1d4a161a260cf77129e02a45f044238e32189c3168a1d05fe4792004c3350d461a6c9678423078a1bbc6138cf90132224c2208f47133e12dc6358be71d4a316c00444b781320f6c00889ab046a30c48f1442383460cd46138cf90d461a6c21186ef259e224c131807b056e224c220899f013200dc385827f265e12dc05e83690d5a31cc4c587951eee1e243e181d918b5108e351869b0dde098444991e500f63ef219ac5d50bae17340d581a70342265c38c86270c5a186c2c290f301c60bfc48593832212008c19a84c108460f1c0e489c088471c2c35183c30845130604c8c65199e307c6268c090a2a1d0a19ac71905fe186c2ed86a30c4e1a6c316833502d6306c88b86ef056623fc2608ad3017a3aac4e08a3b13e90cd6351869b066a1bba485c2af0b0b265c38c86270c5a43cc17f858518a229e47a791f08b0b1c64313862d21e60bfc04c80b11216161460d91ec98a301fc6cd49ab9356316c0f087c71056134c64349ab813200dc0328f7d1086134c6354335912601fc13186290e161c6431691e506a60f0c19a46ad8e16400c75f46ab8d561ab44d580a301be071c65b80ca847f0e1411f422b845625f2606cc0d04a2092c6464c0d99760924650499fa47230324c5c0992406484c628497d8132189c4be898b07c2267a5f9c09907b640d46658bf3181213bc6634eaf833a1872751c6ad0e320dec77a8a7918163a8a623c099006e1e147be8f7718d6311c94a8be69d4702641ed8c65206a2fcc94e8c4c98c34b046534c5b98b6091c62e494f8f4e02641ed913523fe0452495c94f070624aa610cc5d04923182605cc211d4505760ae8c0b18dd33e604c842f086233e2613cc27242d3a9604c83db23a905760ae815b18c13a8e6378151185d30ce02280431865321e64c8247190d0a5614a918e9d43195c4d0455d80060d04362855c960b0704975455d814e000c583855d06561cf45824e9f86822c1a741c06d00d63a0a66cccd9193e1e225a4c35f16913a4e372906e9d170ad435486a11226377c377844328d93a06486853e8d1327fc3448a109cdf1d5c76b45218eb20dcc2904e6d93e20cec4ff4e678e5a283a19ac335065d3966214840b20c21342729ce510e9e3962728c74d0e96394a723c07f01020d4a722c58d02d530b639f8330831b30b40c6802e9c0f2ab45b54ae38e5a381a56fcadf15c5390680b83749c7b122493f495f8566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f364d88385161104062e6809b29e60bbc30d85f302021cb640b8a2a8d971b24365469185860e443488509005a0d769c292cd26be0be2080c09b0c3617cc2ed813305de53cc2e685d50bae16f41cb82af06ba1f34721915b02021cb426047cd855e17cc2ed86db29e617342ea85d70b7a1c3c3b1902d069a0ad41bc880709830d243e684c0900f0e5c8719069033a04a417f47cda71a192c26784531e6e1dfc3e6904f14b90d7604d861b05de0d72396c6db0d8a1bbc1e18681293a244a1aec2af0be653cc2e685d70b7a0d721bcc6c51bbe1bba1aeca87098229645218a3914a228244e886d704d21a5c31088ae826704cc04d42ef89b6262a099c3790baa04cc2de85d7100e0bbc2ea8a26826716f42eb85d506f2201c17794f30266419430d84db102d04cea7985d70bb618342f7835d102e3d7c8c4813286bb17bc30685db0db653cc2e685d70b7a263c40b87352312150451d8a2309da114c805886310c20d7439689e286bb0d7453449e3870e2fe24c7c3b71c861c9c6e881dd17ee0afc56c42efa9e617cc1b4897120ca3cc4393839f0766263c1778b29166e2cc450e8ea885df263c17782bf13c62e1476349e3970a27ca4c7c4ed13c628745388ec7057a263c5678ea915a129c65798b11161a17745fb4a1d95ae0e0c58449e389da27cc4f18a1d215622e44409105169e2b7454e869715b528764c78af293e72b5c15d838315562be49b68b4e93c713b415d8ec715e62d3c85590e7116d201e2ea85cd06f228ac2f98f3107662d321bcc5d50db6175c2de8eab06f21fcc40390b313c5201e36d8eab0baa53cc2eb85db055e28d452389f5139a0e1c85247f38baa173436d8eab14910de636d8eab29e617342ea85d70b7a0de43f9860d09b642cc403866d8c9617743364807a71a2fdc15789c08fe71b6c75594f30c360abc2ed85ef04ae1fcc4e08a3a84af1b6c36291890dde19c412b8806936329d453882ad14e5201e50089ed143a270a12bc6c509da130440389f304ae28f2403cf3717ee218c430837f1382220442383a7235a201c7aa933d1c26294a1bcc6db1d5617342eb85bd06f21834859867686f31b6c75594f30c360abc2f7837913611fce36d83a7071a1fcc7af83c70d420acc7238a578d0a1bba4d8ca5714710de636d86c523121bbc3388a09098229444fc8a5909d6095a099ca010b7a114c79b8bf710c60edc7d2883315960dfc5cb86c904ea4024591409b827217540998a4f0baa04cc59c85d70b7a026c5b182bf12fa0e8411f8311855e2a32099c133141e175c0998a3f055e0de42ea81331b4a0c4454c861b0bb63cdc3bf8f890d7e114c4d84ac7958a462456349b193ae27ac52f8269231226c254cc4e50d4615ec45fc11d12250c461c685bd055e0c444eb89fb148a0e1c26d8f8117ed0c4639689d70d7e114c27689eb13f60ddc36b826905760e1c84d90e9230245dc45c8ccd0bb60c42099c3790baa175c2de809b12e23e5c59a84530d7e04cc58c8a99014e0abc4be8a7704da0e14a8488bf11722d0c3f493bf1d722d1254ccb191f2e1afc4b88b3515aa42548bb8ea90bb62cf430d84e512fa0c341cf9497122504ce1af85d70baa026c7cb86bf06f2114c4b88b350b7a25f436b8a9905a60abc53e826916aa04cc5ae839f16ce40b43518958826716f42eb85d506f2026c4be8a9905a625c459a86d706be3e5c35f845304d22d543f6813316ba2d9ca53841512252d762ee857f1bf235b46368eef18a52d564be8269072e029c36b8f970b7a05b40ce937f0b9631fc30f813315db50245b74a9992e2026c59a86d706be3e5c35f845309da2a645708aed169e439c23088b704d20abc33c90aa95db0abc57086bf14fa3e3c5f191771d522dbc2ed8b670d8a19ec781895f1abd0de62e685d70baa0de452d4965a46e1a044894379978e381c09c809b871a1d644b8817b074a2c745598379078e17b4383870f013625940e64a9fa8b607421aecae5153e0d745764a878d821afc5434b5384d211b25a6cb5b16992a96555835f15491186310846096772dac5568bc6959b17542ed85ed207e2d8c57e8acd17852c760bd8d9d071a0e947598def28292c165fb9177174525de5998b5c902f28bc4bb8a251452205c7ca93f695e72d545a98e29169d2b4e1af89ec85df0bbc5a74acd870642924f1ca17140a2da41d089e2955305fc65445038dc241ac8ca84191e0a140c4884a1d870e2fda4e2c4531e6e1dfc4f589b18f9a29824d5c4530fd9267e04e86b4932f38745a349938bb653e24c7c35f1599262e2f7861a9303136c50a47cd8c421b543e6497d957e2abc1af8aa892f328ac5128a291d52288a4bbca2f13fe08a44ee431190660c42070c0e120350dd61e183c506e900260048e6e8a430024290497380123a4a14fc009053d25960048e16925f0024497494f801230fa4a0c0091b790a76004829c927f00246d3491d80123682485c0091b7123460049266851b0024146421b8012086a464c009127d230e0048c3a91670024608438f80120e3a09fc009027d0a5e004829685cb002417248a7801244ca1c5c00907151dae004876a89af002426b48a580123c4a449c00912c9223600492de8a530024294484d801240023dfc00925b51e8e00488d08f33002489d431380120c4a3b7c00924a11c7600492b48e3300248d147178012) (ReplayFast.packedGroup 6 0x1b048529177140228144db94d70b2a244a2fbc5e50c4e0f041d683ab0bee19e633680c50c32039c27084e5055e244c0b3891e854f0eb41d583a7054e27f220dc4db0bde1862153c3a70cf22d3c83282af07860f041d683ab13b6133ca79917f0bca286450a8a1b0dae13c420d822504760a9c4f789c10fde0cec65190cc88371cd436d8755275619bc478867d08362f144b94679874e0eb41e083c3055e19e43b189db099e08a436a82a70fde400ca798f07142a1a5c50c4679855e189c1e183c1075a0eac1d3918513b6133c50c82290daa0a9c3f782411e0e186434b89808cdb026c30b423b84aa08ea25cc2b3056a0abc36f90650eaa32e46618cbf25ba3bc49d5867b0dd225cc33e88ff1186232425c872502363912313c3ad074e233c1e183c10756189c3368385055e23d2336d173070a19b4157826d12021fc411486d5054e1fbc3a693d08cdb0abc4774627875a19b431388c48cdb0eac1d688ca8c4f45cc52588e28c2b03ac28b81108b3f026c30a458589463002153c3c7073e0a9a2bdc04b1fd115d62e286bf057a0e0c37c89ce8a7f11542e08d6c8a1b1b5c3c744a98e5e12a2260c6d30c421154360826b173a38d48c088b10b3e542201ec03d146d12f625e8a36882b10542ea8b1c897b2eb401ec03d16ed033683b899f019912a6203862109e2115444b865d230220dc2548ec088bf18843978df5113508ee803823a882b3d141c6817b1b990dae38087130a7d05460a880eb111e144c895413384ae117c39f85bd05660abc15a84130bae04cc30684e512760dac1a3869b026a15d438d832f073e12f2099c257082617342ea85d7055e117c30d86910bb604cc2f4841506d6296c3138686897b288435587a288bf04e412b809b082716442c7891286ef19dc524435b870a19e212bc25706ee42c42e685d50bae0d6c39c8755018a16f436d88ad12f228445128a27145627745148dd10ff61d741c1845504da1b5c05386c9114a2d721d8c50d16a10dde0628a30858b113434f90ce81f7058c8dd85971e52113434f40c584ae51542e68257018a03ec30684db09ce139496483470dda39e207dc0c50b9a095c30d81330c12104c1b582c501f50dae1cb88e7122503ee2e680fb14b506a61cb836a81f7031430d82af0bb6175c07d8686818b17342ea85d704ae182c308921f018a06740d181a1207a0dac157845f1972330c4e093a30fe64b2425f83b11e721abc8e0891b23121cf439286ac818b1754308921f0c1617342eb85bd21ca03140d48167034e22d42cb82af089a34d496480cb0fe627040538e9f28da3864a238376818b439406243b18dba130a062c0c507624b2425e836b055e27042c244bd86fe16121d8c6dd097e463426182af08c61bbc1d881ad0ce246241bf82f2818b487c06580c52412009c04e81ad1e520dfc79c8a3f23121afc3b088b9116e3e944238a4f14be53fca3b445f87462ffc78083c70d424a0c3774377948a295453082ad14b5095e04d82410baa095c2e6860b20ca487c30884bd08be1cb451342578272090604d85cd04ae175467a860b216618442de8a4f13d6296ca7f85d7071a28fc35f82af13ae09a41bb8597098211341208d3523124b243e643779cce283c0b381690af627ec1bb83870576426c65190908983296c52791b90b2e113469a866b2592271212bc5d50b7a095c4ec8a17140a0abc1d082bf047e273212bc5bd0136182c30885cd243e369433b86db1e7a41943b682af0e1e12f41e183c108be19b42eb84c106f2095c0b382fa897b12f4065480793d62f7c51047f39b12351c7438e850e3b021c02c441f8dba107a2a0c407017904ce04d81330a821a1e2ea8a4e8a8317342ea85d71e8a2f1c5668ba8826718342ed809b0b9a17542eb81330bda1cfc3488541014e0b041a093c5072e0abc15a8b07119a1b34198871d0d3a1a9437783790ce21a1c3e6ca3f1f12297a343cb6b17622a5c5eb8385134515062ea809b0c1a04cc2eb85ed0bd21a442ed86870a811e8e4f5830d13f51a465ff838d07461aa44aa88870e4a0ad41bc41338bb6026c2e685d7026640fc83e83970c120abc473896514b61a4454185848d232d645b7904f16cd04ce2eb85cd013618342ed81330d22182415780fb058b0e8c162469192e23d14343c2af0c4f1aac7c78b048267175c2e6809b026615062e68a5a858b1d645ff838d0d42189c4438fab05660ad447f413392e20abc5e68f4516d613ac543872b158609b45d88b0117b22eec22882bd0c420406369918081f727045fb8a3e813704cc04d82ef29e617342ea85d702021cd47af836901f60edc3d18735014e227c36d85410d2107ce053932481f73d7c39a85d50bae029c44f82ef29e61d542e68397055e0e9c07d8c5f1da607cc1628ef1275623c433e841b004e09f44b940fb80524b3407d41018266026c17794f30b9a17542de8101098e183479e8f310e1e1fcc3e68687100e2e1a343c3b3170e1a1c5c582ad16fd1f362e685d50bae16f439683b3169a1f3434385dd0c511f365a687cd07361a1c5a687cd09da2dcc4cb8ea710c62184419884725b24ed41f0857f17011f363438b73132e2a947538bf710c61f344408b490d2e116a3f9c4e5072e1a8c45f82fa8203026c2ea861b0be60404513809b0c3604043f985f305de53cc2ea88078b7a290452682ad148d)) (q (ReplayFast.packedGroup 6 0x53cc36d806f09c2136c00e801b004211a40258196807b53cc36d806f09c2136c00d8021007a0134234804b8d96012a026c5cd106d00f600f803d102e3cf201ed4f30db601bc27084db003e1d5400d80210bb618342f28ff5009a0dfc0368683133a00f44c3891712a6188435f88c280db25b4027c9611d52258a026c06f09c2006c0d9829d051d007e03784db055e007a025d17311ae238c46e88c51182235446d86d30c4209a436185c31bf1007e36d8eab28aa01bc27091730eaa01a4033801b003e008403586eb022e3cc430685e51fea1ad4133827d21c60dbc0b6891f078e0d4c17881230e420d2464d88d711c623742e588d8809301bc27080490bb6012c4cd806900ce01ac03689850b8a013c92c85f10bce262402689ae809f0124034806700d601b423e89a68093012c4cd806900ce0124035806d12f6013c4d392590dc237cc449404f8096266c03784db09c226244c285c5009e26bc2ee804d9f120ab44da804d1379013e034806700d601b431a925880971754037806900ce01ac036804b2976269c270897b0e56261435f84db1312114492c8635269610544d78923075225742e184f10bba1b5c136894b057e341a025c04b0baa01bc034806700d601b4270813724b10136027804d114104de30784c7009e013401085f10bce17b44c489af134e04dc2c0404b8afa1d2c3a285d500de131c027804d0042185c26d84e10bb626244c28451009626bca7489a70c9e16064de866b0db219ec33791d10ec9012e2be85d512f6185c3a5874500d2019c035806d009611f62f69258809701bc27089850b86166435f84db131211442ed857d098e013c02589a70c121604754900d0c9e13c46d486e110ce26f423e895d1eb6181c1c28923129647ac43948a18cf619aa037c8a100de22b496b8f310bde232446b48ad914226246c5806900ce01ac03688ae914301bc45088ad093601a4033804b00d601b48519258915b22844bd88a1055e126c0348067009601ac0368923134e242492c872b0dae09a436088ad0dc25114a4589af12ba176c0b6845509e20e148cf886327164e02450d2d71e62233c8b988d305ea19c446585db1192238c46e86d3080e13c4450857d2049234e4658f3125ae45cc46788c911aa238c46e85c30559233e2f988da91971794798406f80de53cc464811711a52326034806d0be6186430d85d50b2d230e8bc88d511b6218c806406f92f60abc034806700d601b4037899b1192252c1af88c312b92326034806700d601b4464406f921201a4033806b00da175430c806f11930ea492c406f878201a4033806b00da01bc461c6e124b101be4a586c1124625741df83850386504c03748bf84d238aa457c5f124b122b60be948a913f029c1898b06912725741af894a8dc7397424f8d768dc30e940bd948a8d0745cc2f589a08c6b012402594f48c0f013c026910e8af706cca5981b68a071cec3708f2321a24fa412c844d0b22020c06f8fca89b3434479182590af604d426c85028c0319ec9d542efa21206fc0d6428f81ca02ea145d3952109042674a860723861d54832905f1e62180437f870f0e1a537c2ea81090c02181c8328e950dc60bbc26d921f19ea0b1434282b70d923eaa084c4db1b161b1491b86830d0251fc20f866d037e071467890ef02ce2dec084889312220a3c1458f290c6a49fc4df42c7814e0b1c356488b95d20cec58f48378bca3f82283cdd10b9a0dfc2f38ab502fa17240d8850726aa185a40bcd111e611fce43a86ac8fdf162c6e844a984da12a2296c39926ea047c15484df0a591f362ca8ee88f4715cc6af84f7299641223c7c6bf1a11000602180d500010ba631f82e9129e14a45b8469781ee050c97e86968ecb1bfc6dd475d98720442396c6e7125d1c5634f8f288e27011481846f982ce4cdc82880f71dea3b8c2ac890a898b131405946df86161a6e0a691028d2f15643b74691973617745ca468781a61c54a27444b88961372258c4b120a519e697e86788a6b414407b933706420c5429a86798ab21ab2313c38f0d8a4c02132c26511fd14b62ea94c90551128e2518d811cea127c73844a3894635ec24e8d7c8947128c65642118a5a09d41c9888b042202e42eb862726ea48a45f643f387e61242313c5d7072609d4445825b01724dd408f8943092214cc30e452d872602e413a9113072624e478480b90bae14b40d983ef1551162e578858b0be650cc79883b315ad162e57885f315922bac2ea90651d9652ec30c8aef0afa2ba4263813729be2b9220dce430e723cc420d84b98c16026a20dc41b0dda162a20dc3c7056a24d479043ab8b8a42aa153cf3710c2211c7c582db0a390a5607182948483010406b80311ef9045e15782a7075a19e41d383ab13b209b4a79841b0c4e0e7c08b921f0db6090425c8167251e165ca5b8379209a535c2f283490cfa27244d583768973189ca798679022e487c1d583ad074e0f0412086db211e276420d82a7078622240d894a51f6205b43b185e50ce212e47bf867c822f0e9c1d583ad0c4e0f043aa866d01361d942f2861d01ce0acc49d86eb09c20e3c44481b3022e22340cb467d86be293233cc3c10c4e0acc15a83ab0bee026c4db861d1276047c44445f78b2a164c489441b8bee0a9c31383c1075a0eac15794f30482106c33c85db1412281c50189c3070a) (ReplayFast.packedGroup 6 0x170c0f7854f0b5222e41e5816f02e220cc3ba847b08fe1e5406c920283cb022c08680f102aa13b42df863303ca146442388b703dd07a63ca88150eea0f2c24e8655081d0796045810d01e218c4319815510be3cdc2df845303ca11ec41988b903dd07962be899282ab0af430f8ba909da1f3c31986310b32501c1c18761116e211ca0740f183ca09b455d81e910be079413782710d2a1a2c04582bd021a07fc4cc89950b860e0c0f788b9116e3e943fb863905c20b741ee8155040603c407685a884071ddc90541ff8c3e13b41f085bf0f9e1d1c2d341e58116079427688cf03fe22c40f741ff83ca13b446786bb08a626544cc84f509e6022c15e810d0c3e3b1444285c3070623cc3b08367116e05c43fb931505c209440aa81110f4a1f6c3b8878d0ca60c1c152822e83cb022c15e861f03d207943e741e9811622c40f481ef8b860e0c85541e997520af41c187f483cb022c08681e50e4e043430f84530d76221432886bb0c3e114c44286d10116217c15e810d0ce2170c1c190ab0b52129c45c88b702de05c47d287f721be18e417082dd13322f2c1ee8155022219a43d2822503d21dc20f2c2bd0b322ea435c940707061d8445b87f703dd055e086808b0c5e07942b5815715122d641c0826b1fd60e0415e820109da1f9c3fb897503df1d2416e41578c5e07942b5808b17c618bc0f2856b0b7e0f8435d8453021a022c48189071f1e055a0f2c1ff03ca0e3404581ef151a080c15385db163a275a101c5bf0d761d843c788b9116e05b441988471a6507be0458387011608040ff81e5071a18bc2e181ef02663ecc71941ef871a07ba0ffc08b0c5e2ea4544820116fa0e342e08387147e07be79a8ab3163a07bc25c8e3283cb2e340458be31509055e3b0878f117222dc7d28833108e437c23f92d902ae07fc044843701b23e320b9c7d5147d0436045810d119e2e342e1812706210436086808b0b82049c54482af16f9049e640909a821b022c74e85bf104622dc84d8e9d10f2212c28e810d082e21c442f9369011216fc229812701b2480c3c887bd096e05ca045c61f15ea2bf422985bf0d7613b4101808b082e3a7480c812701b221c443c843510be212c9b4851d02ae022407693d90f4a1eac3de882b0f2e02a426884a102e609ac442408b95ea2bf4045884907c213b42df918281172bf435d85bf07c2114c7d2883321be11ec86e824f01b210dc141808b050244c40f2428395fa0f8435d883321ba114c2df847b01b23e9486f8203126624dc30f8b99094213447b7883d1eee055c422884710be22dc9a687610506480a0abc4ed0b7e0f8428e81570a31080e7c48afc83cb07941408202846708cc0fa48ef89fa0b4435648e39556238c4ed85f3155d238e4ed8e09155d23762f6866c841308cc104483189d61884397883091b71bfc95e48d984e64de22d3d3cf0a310c5e18b8b068b4b16942d38453119d235e9cc81b28e230b24388833103d601aa46ac343042a2c1a469c73f12150316062861c919f2ea45ba86db1d5628d2465c5ef09b61c5201dc0670db2139401d48c98dae3832462c117205923065e388c11491230e2f9866c91831b6c7558b8689b30ebc7564419883217a428184d90ae5140e2f48502825f05347c1812e8a07106428143f182c61d12163c3f1005d006e00d82c68a5b006c29645f7803617da25cc01b0971167e00d859e8cdb006c336421180360842099c01b0265031600d80c486f3006c1bc48bd80362592351c01b0d45104e00d84128137006c04d48af80362a6212bc01b04ad063600d818c8027006c00948ad80363a2a450c01b1d01125600d84949127006c48c48738036377a115c01b0455219e00d948c868f006c1a34829803635a240bc01b13a5201600d93408f33006c67f43ed80360fb23b2c01b181d1d7e00d8c368d27006c3494745803623e2396c01b10511c8600d875e8ab7006c2ad46e180362642341c01b1305062e00d818a8cdf006c4bf415d8036057205fc01b017d193e00d896e8c6b006c4b5460780364aea300c01b12b116b600d935a8b03006c45e45398036255a29bc01b12a9131e00d895088fb006c4a6446980362522210c01b1289106e00d8942882b006c49e43f5803624ea13bc01b04ed0dbe00d89348553006c498418180360602109c01b0a6d065e00d892c8327006c4944137803616b204fc01b1e29020e00d892680df006c492406d80360aa2035c01b123501a600d891480cf006c489404f80362442024c01b121900f600d8ee0805f006c01740218036020a00fc39129e6006c00f811705861b6c86b86c70042201498e837b1de24e141ae86b326be180417c825b056e250c8d285390ddd008600d801f0586029c36386db0eaa0dcc44681930f7e1ad422c80210e6a3b4c47887990a12048c621402180361d5436d86c706e61ad422c888d022e0b0c86b894700361b1c9c2935f05f60be407c825b005e0adc4a1821300f6295a00fc01b05861b6c86b8f311c8641d47af90e1112a46b4386809f0bde3ec420d801b06ba4e141fa935f08420bec69f8b56803b1b6c35a401b8092007c3aa806f00d2019c00d802100d6136c27086db29e60074a1989cb06d217cc31a835508d200f4396829722d224ac4b6804f12d100f6035801f00ce0ada00ec01f007a00742f2804b9f6a061c40b401d807a))) (q (q (ReplayFast.packedGroup 6 0x1c140818115018e3314220887e822b045466480db18c50456067844b18c604c406b80d301c32fc49048c06818f001c666842b008e018418e8ca300be2f74312861f018e33044598b0718fa3bd401a8c1d0f0a0b6464b40c7800e3334215804700be188c310861f006e01944178813081a15fc1f3406184b20c746518329064a2f7402d806302e609340818c7d03d622cc3308cc101c206440638cc5113a08740af868100c103863828bdd0c4618842a385670e2e04d46698cc5042610346648825093a20ec26840c7852e16041eb40618c46187c1098cf10042332460380e3093e2fc423a84cc800f058c0038061018e323c18e8ca302e609442ac928119ad031e030800717ba0924123824b018e328c63e8cd70e7e15642b18315089a0b92063c2490496328c9418cd680c3018463183030c4a188408a8c8f045a1f6c3e0800702c6017c856817080c30c0c3128621022a323c11687e3105e018431185470abe04f42b18cd3198a49dc2088cc90936129460380c701c206b208ac11518c505be2b18cc5008e017c0ab842d25310456030831d1bae328c0038c1d02c60c0c0c68115198211140c48f3b0f821f1441288030e6231f40ab816e8313058c2cb411582c604540038061183a00cc28b8cd10312079402391bb198907960c6805f25023df42198cd6831b036c66482550e8906260308c1d0066017c2b18cc5008e109c7be80db03c9045618e8ca300c2375c1948325000e30740b1830317ba187c0f387ad05b231f408a86ad10ea190c8dd8cd719823314023863d1032206c412865902ae05c69478cc8822b094c0f581630e0a040c2ac88d1250246fc22283d120ce131c284400780c230741818bdd0c4a18842858c63000e14c429188a71946375c0b987ad05b231f408a822d02e2323c0b7d4eb19ad04563ed85fa800f318c2858061183a058c18186250c42187c6608007063a06346478189045a1f743d3881b261618f407484991989001e6608007022a318c2858061183a0c0c31286210c3e328c0b9816f0dfe1c1c38f81e7191e0cb411687dd0f4e206c927863d189633142b18ce283cf0c0c1808cdf18f905be660800702e6142c030830317ba1894310854302de188c30f87dd103631e40f2c611199105ce5ee824904a209346478cd718fa0c9419487f2800f318c285816300be188c30f81730ab2040c9a88c630a16018460e803302c6017c311861f03ca0f9c40d88130f5e493c9858c4b000e06e43c280d3180d0796217843303b733241098cd6831b318c2858061183a058c18186250c46188430f8319063a32f46478189045a1f743ef87a710361e7c927930b07ce312c005805d0372490c603418980be188c30f8173848a018c1f3881b0e8a1f0c0a641158a16018460e830300be189431186210c3e0b4c6eb831d191e04543d287ab0fb6207c116806307cd05c61818bdd0c4a18842988523114e328c128816f845a323c19283290d5905668978c4a82af188c31085470ac63314216840c80c301840ab8c6280c30184651816317ba09141248251049a323c66b8c7d0e8a0c94194815905d211344a78cc9198200845fe855901c6301c0c88bf11b1e33120abc30300be2f7431286230c42187c0ab8ef50a1614cc6608159191e08b43ee87db10361f041f3805d03ad056619283290715055e0308ca30606017c169833f10061f140ed414da15a3322030c16300be2f7429a8315063a0c8409e838b191e18141a182f10246011490f8cc1131a31f4941928f006e091c664857118c5017e5ee86250c42017c631815302b605640a68c1d199a328c61a806106060c5418e83210716323c891815680c3318c0a68c3502a6307407b81591946056c666806102922f7431186210c3e329c34b91bd0a8e142c2998cc5201e33020abc6250c3e0b4c178820718f905563c990ac821b06240c6408b8c5e022c36384e10bae043422b93911e9a44548db85f1241253b2086c08b0bae18bc2cc810d118e175c270861d29ae47dca5180670826058c3049503033e2c2a086c157011605bc08684e10bae1b1c24780b71e161a7a086c157021a0f6c2e0815482df022c2eb862f118d05560aa8af082af022c3178fe282ab2f54542410d821a18bc0f3856a821b2bf4045810d149e055459c8f45171905560bd8a8d070e080431782bb02aa19c4a418bb708aa11243fc88b905c2426c5c6810b0b7a0e340d8415585760e1c19d8a6a821b0844045c0f101162d8c0ab8b8d0faa293a078c157021a03c42df84ed07c205bc28c857d08a609d41c981551e6e176c9b4816d20720b24336415582aa218a0b7c39304ea16fc229884902ab1b249b5410d82ae022c1578b5081e3022c5ac815702e62df2045c10d01161664078863102aa22c40b78ba9280e0e0c3b0416f82aa22c40f7808a82ab04340788633011607e4318803502ae09fc42f815508a607944cc81e90b860e0c0f78857201622e40b7817109e608ba0f4c1e51332022c086815701e20554762863303f218c401a82bd04fe187c0ff81e90f9e13cc27a85a10b36114c15e838303de0d9c45c8271045f20cc3ba847b08fe1e5406c80a883d32664229885f0de6170c0f785a9117205bc0b8883308f611fc21b80d903d2480a0ffc1e51332022c086815701e20554229885f0c6607e43188035057a09fc30f84f10f9e) (ReplayFast.packedGroup 6 0x50c07480290056038400a8cc1006e017c08a8cc50c0610fc24d8687180e4a6c0608cc9004210bc06d82451efa01147788c8e822b017c31186210c3e109c3ae851719a2184466490ad093a48543e0411382c603846318015198218842a3855f0aca158c6698cc5084e0f2440a879f10d603fc6258113180e07142ef8c4b198a188424e8cc91352390c333861119a217e42ce8bd88227034c71b40ff802a330421386210792205443580e10372301c25285de81c3318c00a8cc1000e017c310905101c23334775908f0ac6151c6628427079220940d887c10c220532070c00720a2307400a8cc100be10c428a80c71036204c42c87af0b0e493c2a38f2f18950046311862108560042056c3cd0966121c945866503e212ac35a4015802a044c6518007015a329c60e80ff199a0fc414d824504b6312c0708c7c81ff0054089874f194502b600a81131946110c05680ff199902b6073816307e2084c645824504b6335c64780ad18f9044e130811481ff00543a886ed19ad027e073815f10ce084c0108c8b1946335c122825b191e31f405687511999005604f80150a8e318c6648ccd086a036c00380ff18c2167a07fcccd18c6001c02f8c1d245e033e04d8cd0802b318c66480db000e017c3128623194e307401980cf180e010400a80e901fe312c0468112802b033c6038041000e329c60e803318c6332404f8ccd086a036c00a8ca300be3dec02f8bdd07c61e2466b824d049231f44598c8e819f001c6538c1d18c6332404f8ccd086a036c00a8ca302ae033c0a341578066001c0148ef1191e01141248ce4827f1894311814301d2044e3b89288813f318c00a8ca31992001c02f86250c46058c222811319ae098c678809f180e038c0208bf10062021c09f8143194e03a460e82030a16165a09fc6230a8e157c2b18cd3198a31ec8ae92768227058c06d800700be18943118251086e044c63e825b00422ff40718c0717e20104018863b010e05bc3b880e90285044e1288007006a05bc14d8ca718963074070c497027902b601a86210c3e055c0b783e9105900560b08261002a1d7c187843b19ae11146628c63199a098418784251992001c31286230c42187c06d80ad183a329c2a38061081a0b4c178882718fa1f4c1278206815b332406d86230c4202b45f880e1180e127c72c40e1a412001c067c1c70b3d02b60858cc9014a02b46038bf502c2001c79f81ac815b127c60040159992017c06f80e318c6301c5f88015199a10d40568240802b05840038bdd002a30742998696802b00c4043804100be18943118621002a334c9258c4b01da044c1018cc50a1646ea056c06301c62fc406f8c07010e318c067826102c2332400380ad183a1614669835317ba0b4c053813f037a46cc62540ad800e2f743118621194e151c03080a705ce1c5c662840d22ba4902030cef50a16216a003c05f00c2323c0568161063232f40708cc1000e09141258cd7013e037c0718c63180e2fc415186f4822b110c073830e800f02b40b08007199a045421a843903b5045618186250c420184647822d015a04543f08c1d006603846608161008a001c666805f0f0e033c3af81418e96335a08ac0e1198202b4190831500c2323c1818bdd0c4a188430f80f70a523bd48aa82d318fa091c89240e1815a0c6465e816100c2323c0038ccd0606189431186210c3e10c408a8c1d01ee0384123824b18fa335c8aa850b07ce208440c87e1104a08c41518c0719e21104662840d0a92151c66981c7028104560038ccd086202b418c8cbd00c2323c181805f0c4a188428a80c71042204c3f087af04620a8c60380df25f20562056c061191e001c66683030c4a18846518249045a1f7440d8115183a02b466081118862031a056cca300c2323c12483030c4a188411687dd0fa6045460e813d18fa375c0038ccd0ea2335c3d38f7700be111c5fd863f25da09fc01683fd2492142c23580b902222fc400580ac827b189430f82d9040d04560038ccd19460c0c312862100c2323c124822d0ea2335c3ed87c102be03846608c6300be07840678263013d040e2238b0705d2097c31f929081c30c0c312862100c2323c11687dd10361f6c0228007199a017c311861f006e10c43bd83e70a2233440d3809998c6024e06b8bf080c3001c6668bdd0c46188430f831d064a0ca465180610a16024c0af8529198210c41f38819103620943e1875119ae026443a86ad09ee23440c88cc5081a152466981c718c6301c06981448133001c666831d19460184285861f0c460c941948bdd012614a4660843107ce1d4466b881b0f86057c02f8c7d049a318c04c80cf03ad026612c88ff0896331466480470cb1024e030831d19460ca41928007199a0c0c60e8dd70126200404c8cc10ea2335ca75873118f90266003806107b63eda049cc1d0a16328c6668bdd0c46187c3d387d31036026463e81eb06021c7c356804901262eac6604093983a33342938cd121f6312c04981b680c30c746518007199a018406cc75119ad031e311861f0a2a0f9a030c103027604f409a8213199201842b48cc5018e035406c80e080c3040c030831d19460ca4192830317ba189430f88d3022a1ab2081c061063a328c194832506062f74312861f02061ab4485811590ea3bd463e8c1d05b2081c3e988010e61040e194832517ba)) (q (ReplayFast.packedGroup 6 0xd40038c350332312c0298c62806b151c01a4053a32601743ce403d88562174020403580ca00dc6608007018630d2018c065006e33040038c35006600d4018805500ae014c60e8c7d17e20214666803d0a161e2c2a380c38a96153466984b1198900f601b8cc100ca00cc60e803518fa00c45f88085199a03942448443042e442c01e8cd70ea2328a042c0e50886059c29982170041019601b8cc1000e30d46648085199a111463180db00ca00cc0188c1d17e2059c29981991896464c2a38596811b1cec2cb40659992318c06d8085199a00dc6608007186a017c31180c319a6023460e80eb1dda076428587c10f861f1c41287b10fa620ac60b91df198a151c032408d818602340ce86188187030c5f88cc918c6036c01b8cc1010a33342228007186a017c3058cd108ee42b469881b70a8e059c299859681873324631808d006e33040618085199a066460e8007186a03ac06d805f215a3bb43e087c30f8e142c3d887d31056477c2a380d5198a01961e6905324fe126c2358fa127e2018c66b913d25060192061c08d180e030c60e8007186a03ac6318c071992036c01b8cc100be42b477687c10f8e142c41287b11056477c2a380c7198a414c93f849b08d6132a063c429018d030e6318cc900be06640ce8bf119a20554954408d9992001c61a8c4b01e6030c603808d019d030e6318007186a312c66480db006e3304070808917e2030c2de91930a8e03546628ec90c3103566648c6300be42b43e088250c46188421480d50815030e0038c35199200dc6608085199a3344295848d034e49fc60e8cc5018615443058cd281c3001c61a80f30086189431187730f86318c664805f21590376003912d1869035624d91f68187188c31080c2810b021463140cf81aa00dc6608007186a010c02f86250c461dcc04987b30936127c0958cc50a8e414a049c6250c46259a042ccc9086a001c61a80db010a30740498cd30a96033a049c0371982001c61a809317e2033c2a68cc501ba142c289927f091a334206ec00724c630d2067c007186a03ac7cc92e7111e142c66880c10f75024e0038c3501d600cc021805f0c4a188c0ec87c10f621dc444780870126301a060c0371982001c61a882f008233142eb927e812700dc6608007186a151c2a68ec91989021666480db0afa001c61a808519a6167c2a58303025d021606d8435006e33040038c350126142c42d85470a9a33147649053180e126c042879b0f820512042c7b524d60212049c0db086a00dc6608007186a017c0ec87c1104a0104662927f08d63e8424d90530a8e464c6988085810a312a020c6230c4215342064037806e333430f8623008210c41f3851119a2044460e8007186a06746258c6301360c0c0d38093244d00de01b8c6280cb328c09e8c7c806f00dc6648007186a019460e80eb0082188c30f861119a2145c972805d07cd00de0328c1d006e328c63180db0c46187c020842f07ca11d45f88c790a2e33440038c350342312c8d992270672329201bcc630c46187c020842f07ca11d45f88065183a31e428b8cd1006e036c0b48007186a010c02f81a1189603043d3873705a607643e087c50f621e2434d824506060d4a060c7c31e75019602086230c3e019466b843307ca033c65180130181033e032874d19ad01960b380650426332204fc19d1895019630f86230082019404f83e48183332404fc47508e62fc40d38cd080cb10bc6648167042501860038c350c4a18840b3855b09ba328c82b8c8e808301042198cd7085e33242188ccd10261ebc0038c3500be084c0b38c1d0c2a1844668404198c620643d88007186a018466680c1183a059c02080db031a027c6648c8f1896004c36f8ca28083001c61a804300be204c01b8065048a018466680c1183a059c63188190f62209440d86230c421d146648041180e037c5fe898d089a331466b92b708162f6c1278cd30936323c63e92f1200e312c181869a8083018466680c1183a059c40e87951032209401b80c7198a0104071883517e1031e3118621019d03066318061199a206c3e180c70181033e24f840a818f318c40987af10421f640038c3500be016c06b80db17e23324009800d0c2a328c1698cd1027a122c1918c7c8183001c8a08c3480c3318c40987af000e30d40308c1d01d61454985409f81ae02160cc8bf080c300dc40c8c6300c2312c631881b0f86017c0cc8ee717e101863d88007186a010c3128623016603cc3db854d0ee2334c6628085011a02246038bf1097603740644041902620840038c350086017c310861f087e2634122806519160dbc12d8c8f19460fa463e4015991e328c6ac8c7c800f0384003809f189606f46698015183a329c030854701fe331200ac0e1013e312c0dc8c07002a33040208ccd0862318c02f80c710361f0ca27409f802a33040208ccd0862318c04f8c1d0a2a031c199924e813f00546608041199a10c400386230c42187c653854700c233141e4882710360f9c28880ce80c3001c6538c6300c2036c664843d013d01860038ca70ad215bc2a3801519820104666843118c6017c5ee86250c3e018416980a7129e1c5c63e82e7194609343e481de808303846318015198200dc003805f02c6044c6208c4b0182334c0e38c070082034c046813e8183058c00381131882312c6318ca7183a) (ReplayFast.packedGroup 6 0x17042e188ce81bb05ec0d940d996020cec5a040d7875e401a04ccd830e9e365a02cc2f705fe0b0445140038d8e4d8a000c001033a000c209860b1b7d0006001816700ce113422282b30e8a0ad44c6857d02160abc34f823500aa17dc30c85db0bce17cc02c800102da066c9d281c302f61574053946d1f2e005459a84511676169429f844910c501660e48ef528ce3182000c5f700060acc0b387450c3217cc2f382b500ce1114226869f00aa263421282af039a0f041e183a5075206cc05d802500463bc4092866b014e51b49668f97000200546d18c9f00b2388c6fb86571c29000641c8015193e016470081e31bee38546b5849f1b9e053c185800080b3346c6814055a6ca181a001c41304ae104c99b82b302ce1d1415a898d00ce113411a85d30bee11142be82af0c32535c02c819b274a029ca3680d9078e3b94001833701ba17947218f5f19721c9c11e805513b202646b240559ebe276432580550132035c1bb40dd9dca369206cc0a728da0abc15a890f02da186411a839f022e18243ab94190b5e0efc6128a2101ba036452f867305e5037652689d50a8a28f206cca5f0ce603641c2856c81b3353c6c98e990e3a3a3a02cc16700ce535c20982b30e8a0ad44c6844d046a174c2fb84450afa0abc02c81a5017600940118125014e40dca3692cd1d3e3bc433580d9078e23141df40d98c320abc19b83c313b2192c6d285e51c8602641bb87271aca015406bc0d50fe2150450a40d58cfa2d3a02cc16700ce535c159874508260ad44c6844d046a1a7c2fb844501aa01641e281b281ab0f040d940598c32176c0b383c706fe0e5c1c680fd0c12326c3aa94550db623841bb864b06f2429402c401d8eaa0072068c1171e61033e5158bf7144502be0c386091c8614847f8837081571b2415040898b8a288a02ccc73015e0344067808900b202ac6e18e1b1eee1be43e191411bb5022604480871aaa066c6b040d181a23522057cc73019e02bc068ce911d1a13bc6c640cf9a9a34646a8849f146502be0578e1b1b2a054c8f392a6815f34ac02c8d99010e134c6b5883f107a210c0a98f770f961e243d480af0bfe07ec169827f1afe466c6b940c784ae1862061c4b90bae18342ea85bd0bb6031c06780c317062e345be8f89173e46245d082ad172a17b451840cf8972031c2e68b9a818f50cca7982568187182c2f4897104ad030641187f7152a1d3486040b397ca275a056c0cb0dba1c0a04fc50507b102662f28c9a8127147c86f408d8a1603c2042c72b115500f62b0803c80231a8400840658d265222030c2730411016e3ac88ee80a3016c028405f874a37b202ec21b0445015e363848e80ab27f41c289c280a72a8c1c38a66808702e45508285088601b2020c5890f4500f621f808d1e7100de33686170b9a4c2496440358886474432f83f880630d2c40840158b86171446040118d520a441c74007802a33340038c35006a004460e80eb08ba1ec43e087bb00be05448968c6319a2142c0ec805d018100560088c1d00ca318c00a8bf101ae00c46628007186a017c30781d919a61f042a88d2e8063010401b8cc1079a00545f88065006249942a38e7f08d600f2020c015013100f60038c3500be34c402a4031800e30d40088c1d01d600c40328043093612d460380d1010e024a00ac03d006e330400a850b00ca12240088c1d000e30d43078c6319a615449318cc501a639fc25a8c06807b0054285801101ba307200ac011183a001c61a8015105e1eec4478065006e330471e8cc5000e00f461a4015806e33040328e3d198a1a3c013801519ae10b40038c350c461884206803d8aa2014a00ac065006e3304955827f01ca004460e8007186a3c6463e80150fae1eac00682d9194605a4390401580223074312861f1aae458c64789051945004601b8cc100ca110c312861f0022059c299803d002a2fc424480e5010a1a3c200802118fa00ac91f935504fe4284102912100c1005601b8cc1002214cc0b380650886001c61a805f0c3e010400980e704261d14645825b002a328c66b8c8f18fa1f743f0842d06161f4c3dc8cc5244222641698547024a03a4096405591ee318a020c0410fb60052029c60f19a500560088167006e33040328443000e30d4310801301ce1d14645825b0029010601e8031000e30d4021805f0ef6035c631403d8022059c03282450e89004603280371982001c61a8ccd006a00f45f8801119a21214662842b008220bc63187bb0166027a01ec03d006a019401b8cc1000e30d471e8199198a318c625842b098a0102008c5bd007a02940088c7d00a600f42de80a5002231f402a80371982001c61a8bdd0c4a188465180570ea2335c89e863f005a0f441e68641043e1de466286ad020610ac0208afb105a323c3f0905680af00f401b8cc1005644f406c4055806e33045ee8053194609441248cd7191e44f401588b280a7455407c81b2802300dc6608065088600441268ca301ce219a008c14100a6328c63180350062019401b8cc1000e30d4021805f17ba035c008812f198a0c0c18580ad191d014e0328165042500f601a8065006e33040038c3500be2f7431286210c3e142c0298bf118c6035c01e885b025e0764662806308720c0c3e087c31a620f3466b80ad0fb61f4c2359249191e31f46ac820719460b4c50f40538a16)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c00e80cd0206390477280eb0eb2029c2ab860502ce25cca3681110042263402a8fe50b2653b404f870d0c1250e405786c9003d044606682b1243e0d7410e8525113d040e1618759014e155ca438123243d03fe07382c3019a0deca4380e3036501de073807681fb0b0c06690ee81cf01bc08e80e7078e01bc83e82c305f20ad400e80a700f60dec91d800101e7026c30e40e7856a01bc00e82c310ce0dd41e185d3212e1134757406f8586029c17d82ff00de0dd41a6807b915a04a2037c2c305f6033400e80a700f61b6c44880e706aa453c9c282190d9201bc3778ed30d09039e16182fb019a4c749c2835480f70b0c17f807b052a06b203dc2c305fe0bec066801d014e039c83a8ee5270a0adc2e9812900f6462431f83550d9a14dc0189345032e3f12073c2c305f60dcc066807702d20d5477d8a3080fb0c4c4514077803a00c630e80c30c35007616180f30062007445780fd0dce1bac07380cd00fa0dec07f82fb09ca012c336800900ed03fe08e83f481fb22bc03e92c501e60b0c720866c819f0d341a5802080ef136c304401d803a0e9c35183c6803b007439c80f30cda1d8c03e8ee4803b0b0c3ac80a70d5a00740c9819723161b6c03780770246007203bc08905fd00763ac80a705861ab400e81371e790076375801c803f08740f9401d8062029c00f875905861ab403b86db09b63cf47218ff10a420074365827b019d01de0618f3c806353cc018406f8586029c365806b041e23ac98f4031806203fc08182c301fa0dec03b875911a604441fa820b00dd04463ac88d305860dec772831703ea01be0c1806e820703f41de8ee481ff0b0c07e80f31c8215e43364031858600c403b83f481fb01dc16180a70d6609ec13a827900de039c066807d115a008410e8be905f20bfc01783c301f2425a06bc03107e901f616180e7019a521a03bc07d04ea01dc07f834d26f501f603b807d00fe0b0c05387591dca0dec08180fd01ae0444025873f062e1c4438c4111a00e0ef41a682f881af0b0c053857901ae0e9499240fd8e46040c07e8ee482070b0c1bd8ee50a1e057c46f40fd80ee01fc16180fd115e0ef207fc11d11bd03ce16180f305f60bfc0b4825d07e903ce161816701e503f60258c2c81e703343a240cf851e06ca066c26110210226073918e80970d0c1a280208037006c0258a2b011203cc04485d5019e006c51880cd144a53cc514804b14560ab451780fd0a7a047c091834f046e0d5a07ec089003628c40668a2529e628a40258a2b1cc2218c7d282ad145e0f6c82994270ce219ec80a8a2c819f022400d804b1456033c079c5c3136e288a067c0890baa006c518804b145653cc51484f1019a289473082ad10c228bc42880cf0e5641745d380f18e9639f2067c0890036175479040cd89b617bc2ea8612803715f40258a2b011216242ca8593145228c400d80cf144603342ed85dd144a136c06340cd8e56012c51584f1201a4294430885110da154c20180f1019a232c51240f18e5619c43a98337105202246f58eb10ff5033e36d804b145602247d8882919e2098c4e389dd056e31dc360826901c628940ae86d7145a187c6fc401b8db61d5404485930b2a012c51585bd0b86288c36384e11f6220a4a4d8263056e410c05b86b50922116429985310ed2148c7dc81af0e6a1ab400d836c809728c42f28a310112033c27c804b0b69033e2e78088819b100c2039427145d02265188089145a03c43398a2f144e033451183e1019d03c60448a2d144e033451183e11d3a28c443c94f3109628a419a907e819f03c48324089819e28440448a2b144e0d7c4ff8a310e723ed2067c0cf0112193c51540cf946227740448a2b0bca1b6c51384e30ece1db45148739073e13ac0814089819a288c35f8a27011213b42298a31019e277407983ab06fe03f42718a2901fe27c46e882751e124c6444a89ff073e0aec39981030bb617bc06187631e6e1a342d1886108c2211c51788f1069e401c07293a8820727c44ff82bb20ca28bc736936c81ff03f406680cf14620864842828b07b61c2c07883b70ed903f636d8a3081e728c436d89dd019e28c43aa80cd01e627c410c828b26ce1c2c13383b701f903ce0668a23144e22c442f8f370bb622dc27690650ece28bc39c90e713fd033e4e380cf04d22772067ca31019a288c35f8a27011203cc1cf89dd019e03f41d5837f1ebe06548708a2f0bde05b42e58a2481fb033451186bf144e22e44588e2b10be454451740cf8b32033451387fb0d122c5406740f3946203f40668a2308a61afc4ee80f31bd6029ca1c89ff01fe1fb451740ff8e6a07f2079c599019a288c35f8a27019e0eac2ed88b91c5603ca07ec9c70b320334513808914221fec11f80cf057e2c544ff40cd944e28c407e8a25019a176c06185e501e228ac1ed85c11f9e1dfc45d80ff1422542408189c680e701cc46b410381722fb207fc0fd144a289c06685db146217945158fcf10c221b42f58a2909c2007c17a8891066a39b43388e2e819b03f45188a27019a4c244ff40cd819a0d7c50840cda0ca0c0c51287550d8e138400f86db29e60bd4736834f019a453425140fd94621d542f782de81e7419451740f1944e17942f785eb1456289451485c1170a4fdc4308847066a1462075cf6921de1b2426b40e5a54238b416d8e5481c3) (ReplayFast.packedGroup 6 0x1a20c7ca450006045c51241718bda0742050c4ad0b620f3c050416f8baa0fdc5f687cd016e224a0aac5d502461654581908b01620522039c2770d9e02e40394149824613ec27e8423009104ae26d800b078217c4300861b29be17dc0d180fb03a1044e19e81fb1fad035670f874d1bfd002e15984db0016033e15a86dd0be2186c162836f078d002e26d82b50dba126c1d483c301e617c430094a50bee0b1423192af004205240b382ef035a12fc8c684c3083e31cc0bc8fab07a619ec3cc9175029a1f9416b81d70f821f0c3e3879b0f4e20ac268842f02aa36dc935800b1a7611bc9088d20806b00b401a40af8bce537c0b78619296e0094970886e803f136c00f4079822e000a00bc3850981000e4dc8f5f25ae005c03c86db1e6249b42ed85e5000602bc0678a0d1406282450389ed01aa27f2067c01725ae3d7c03c86db24da3cc42f28003015e04ac0678a5313ee044c50c412b87760cec4fc40d58daa063a067c4f11e62390c39385db0db649b47af801700360abc4e090a501aa292c0678a1481ab03540b88a3c819f1b5c5258229080e26cc4f740af93ca27a44f389e113b20ab42e1801b02e2277a001c01b0db649b4798812b002e3afc15782b3056a02bc81686a3019e03cc00180010071063e1c182bd095101e6721807907660e9c00d41859e16174a03cc9cb030a1ce479884b9003606341c68078830b272c865801a80f3098494680791c8e03cc27081888207040c5ac4175830a205a081ca130be638245a340fd81fa040a036c39901724dd408f806d09be0fca047c67117362dac0c780d916020abc54b86c104d616ec5eb867b011e2f6207ac4db0bee1872047c6d30e5218842e88b01057a0e0c561808f1182117c0928bcd2a0a2ec2047c6d30c42174458082bd0706142c5328bcd113621f4404877d06a2225ca2e8761011e114407a85c702ea1ef443440d996d6063c58083830ce22d0470380d911821754a6f8bbb03222a5c2dd8bd70cf62f644768ac283232dac5cd83990a5a001c5618ab1176209b4464418f96d619c45cd85d1072e2d0459d82bf0baa3adc56194df02da3dfc1d08edd17762f6440686d70cf605c41578bd71762389c54b418d872200720c5cddb11fa3762073c50b01cd03860708b13118218b40738a7a8313219c4444183889a05a4010407785d652d201ec757283200f417680770b5e06ba0b7c5e7031501a60348a0b04560df4232846705a200ba059ca4f016627ea030c2cb00c1039e0c1814d01ce05bc09c8da5072e496a0b7c0e70bca13ac3958183029a41941af818d06fe0e14121816f263e1b82073c35f0afe039c0c48b5b0b8227fc2f9810920ca18a4094845a8313039c1af857f0e5606240c840e7830605341af872b02722ab40738189870a0abc0b740e78b8213ac2a381dd1d8e176c2ee839f1b4a2cd44b884db0dba487c16280e683071cac27583830312063c09c8aad0b82077476385db294a0e7c1578b2f0d56060c3c7418f83120e0c1af857f0e5613ac0c7819181a2176c2f781dd166620c459f81171ebd063e5ad85c103ba1b6c76385db073e1db20c4c35f0e5613ac0c48383031b17948328fb527923cc4386839f1d8e3b042de85c5106e16cc5538b2d02da113c98d418987061cac27581891d8e17147cb93b31b490626169839f280636920c1c35f02da0af41c1854703062ab40ee85db0bba369459a81d10cda136c07d41839ebe060c9fd88b707561d842e08b2b2a0e19da0c1cb3f03ba176c798414d831a05340c186db031106360c186db13de06267558ad683072b8456a835f15f903960728d16820f185c3a2861881ab0354506403d836606dc083803c82e70e2400e41718bee40920b7ca7714de1b6c75589c2809b05f4026415f8dee4fb205ec49f017905766da8b6682b31b0c45f41579b0e35ba0aacd791ae20b546c241518c8e19343409358829f38c45ca414d95a627d20a3c167251d051626d8fab0ffe3f2a0a0c58b003504063108729020104fe0458b9e8277119c3598707020616441fa82370956349c09d8233005d04f668293891cd104168c48b4e81fb46442f0810501f904de355812f960a063c467412d84d20492095c0c328aa12e2094c72f0a8104962288f1b0755017e1d2838d02f60f1c130805e822b50cc461411386761fc2082c71b0596041429c41038bc21734a4f9191020617342f08469217e13942738f170bc24c9c2fa84ff022616441fa86a70d661d94645825b083a1c3c0fa41138bc24c9c2fa84ff293215cc9658612822318a45bf41039dd619b207fc1b103663bd4a1e40fd8e7e1daa07cc179274103de9cf86cf0172106c46c880481d7233421040e7819e40b2057c39b072e0ada041c0f70cf2329a03bc0a705c61ab2037c1531f06483a035c26908e1013e0528288807b03e43b7401f8bd21064281859e803b039c03782c3019a029c3ac8077003a0674297931d06f603f4a43921f29e6020c2ab85370aca073c9ab401d81fe060c16180770eb2029c00e86190aae01bc07f80f901ce007c016803d0a4a04dc284403d80de01dc1618759014e007430c855701ce03fc00f802d019a040c7208ee501d6059c3568371009e048c01e866f29da1822027c1670d3e048c940401f858603340818e411dca1d64053855701f200bc00f846500d6013c1b88608803f)) (q (ReplayFast.packedGroup 6 0x104c0b6800b00060dfc01a82af0012003c015812b02fa0142004c0050dda068c30c85db072e0e340cd8047089a1ba437283c505660034209816d0016000c1bf8035055e1c2419588db111a46bc76f86b50012113c0a886850cc60cbc45282b90256017408188cf097a13ac39585ab1761017630c85db00a3215c0478bba800b0f140cd82b303460e5c1c68047001a104c0b6800b00060dfc01a82af000a1114a128cfd07f2009c01692ff04fa4ab438088db0e3218642ed800f1b4a05f442b8b3a800b0f140cd82b303460e5c1c68047001a067c0b6837f055e0ad4015812b02fa05e4064800b03aa183c63982af0256336c0a58413006a00148d792ff06561ff4016814d24ca003c3d0813d067a23ea007c14d0206233c25e82bd01cd00360b1924b020d001666d81d50296176c3078c73000a1e846498e11190a3dc406a400598e6052c0eb87c31eee1e9c002800f027a1d34028800d1b8a348c23b8dc6801b01bc19d800c80a302cc6ee400f83ae1f1c41587c519b6233c25e800f00ba3df466c8c8900a22b9a02ec4bd00c623ec2018cef11521b648c488530dde3e9435b83df07f6308c5d7400f89a6132c2028437085e02146e08e391a9633b400740478c2e0f14159861d07ea05ac0de802a806b0abc15980470bee415427085d50dda1bac37383f50c2e035c0cd8397071a1f341b580a1111a1c6402e803504f9035e15985f720aa0fd437386eb09c20abc2ea811f1a1e0dac49f40478bee011a02ac69f00aa44240d9817903821c5406440c585660ad40058183078d011e2ea804680f30abc0058f4501d5011e15782b3056a011c08f8078808f26dc48f401d85660ad494681830026174c869400b87860f0407f82b3001617dc82a83f50baa0484023400b81fe0f0400e8117001600ac1d4897c80e348240d9400b81fe0f0400e82af014e045c1e180c514fa2d8c13480d716ce01c42bf83bf0476540c005925b1f2e501c59a8b6b0dae04a458b8aed169d035e07f83c1003a045c06b40c581fe0f0400e8117018a035e209818b11ba0efa062c0ff0782007408b80c5178601c40ae40c581fe0f0400e82af022e01c41df835b2a06002c92d8b2f166a3aa459d407181fe0f0408b83c30752375c16088e700e204cc06b88bd0c3a3afc0004071856603fc1e082af00e204741fa82b507523a7c06292cd244600020c5c3a9005503fe01583a9074a045c1e083c3055e3e3c07f81cb038612e40d8800101e61bb424140ff822e00ac1d282af1f1e0f0400583a9073e19b420985f7294a053492d80ff0b7a25f47cb8b350d562cec1868ea916cd03fe07f86191b5615ea046cbc3179a02345e840a9994e06b2048c4db0c1e4b840e94087810e024405440479e660bea022c045008e26b449b89a512b624844dd82bd09e21b54397865c830b52840d7413f827e2e6a06fc0df0309056e2ea85d70972056a0bfc9cb0271056e4e58b1d0271044e0de832a81eb187c7f587eb0df903ae0958a62818f062c059c78308f211cc69440ad84ba37a2051c15b03b229b43e3409989d6514a03dc5cd27a617242f3940080f30fd430e402b803601e403d817313f601e40598a3f0d7e02b40159237031e114403d89eb055e275c0998387071a0aa40038a5b1c1e170c7e4407b80f202b401589eb144209b40599237031e1b5c1578ebf00f6270409980990bee000401c8a3f078a1afc52785c5024a342c3a68cb2813301e4056802b246e27ac51082af016601ec0998ebf05660ad4136818f0c3a13941fa8a3f0d7e026406385c50b86293c52d84f9023e2d2a04cc6c513d6288413689d713f60af435f89c1022623944748807068e02643a5874f1c0a360c7eb80d30b0607dc05140998d7e1b5c36280990e9a3f5c65781f7024a028e55b8a4e8133026474d82a30b8a392452791af0cbd01ee91b86c51d7e0acc05386450c8e03ac0918001023a0464033807b07ea0fac34f861d0b5a06740d380a281d70e5c1578133007102ce056802b246e063c362807925a2138480982b5294a40942eb85db0afa535c209836f2936182434180b3072e03aa059ca2113f6295415e8a611062293a015c079015a02cc7d8948309c2297c3538ebf13d60abc15a94a5204a175c2fb94d708260dbc0008bc100ae182405283fd16da1a0c015802d20f62884267872d02da1a6467582f7073e27041b2880d0fd21ae414389d6816701e405680b314be288415782b302e60e3407a85d317fe03cc099928d032903d603c89eb09b6063c36b89eb147e27ec5a989d681670abc0bf80790326275c135813300f2297c4eb819713f602cc23680f5031e1b5c4f54197872e0d0416094bd032a035c30e4195878e0ad44448001241248ec0d94193869205fc03c89d700f20e1452f8a0f0c3e064c2e18a5b0bc6063c228850d13d5064e03c8a0f057e09ac1c28359100e3d5a0bfc079147d031e47989fa815b0abc3768079015a04cc30e844d00ce059c2fb86190bb636940d489c1082615f4510867113ae293c52a89fb09d61cac15e85bb03ba297c52d867b0bc62984615818e815b1ba415982b5055e01e43ac8173071a02b420a817f01e64a342098001078e04cc0638039036218241b987be82ff0e345ff90e507461acc13d827902fe0f1c443802f0ebe099401d83d928c614040f64191a04a026c01c4069830e) (ReplayFast.packedGroup 6 0xe60008079073a00e203cc28d053a06da03bc39d123d0186030802080eb228c7a780772286242c18f81f480e3487c018406f8d222e0a036c09d095e4b82035c02b00d6136475683a5027101aea0e802a80bb1cfc27b807f0b1a047c09a853d00ba4222033c59500cb164c414406383a200aa02fc733017901761e6857680932284024811b058e14ea028c05100b9014e35f8b2480a304e4029800300a22b7ca8383b680bb2c84736804d027101561bf84150a0d014e0bf8e6c80a301444e58e6c80a3014ca7980511115014e3f7838315f1014600183b702123aa46c840458002272c55c404389b605eca6f85d32676056a01dc399008500de36e82c4806b00049c240278736052200ec39b02a900460b280ac801f1ac4008400d88ca027a005c1092879002609183950c6a029c2ea806d02aa006465880b518e900162f881d0800300ac00285d7000a1b1c01a82af05660ad40058009001a0dfc1e28397000613845c48d670c0204ac30e949b0bb603242be94d70002019c0b181cd02da067c0bb869922ae12444638bc1100a3ec48c483ef089e19c489e800f0c920cac3938225004e188401b86d30cb621f400e8ac121762a4201bca8b1776308c5db402797b22a6c6118bca803b43dc615400f889e3b3c0fa82b90ce2003c0a6801d109e0d8c407877f101621b43388ae30ea603643ad833b00ea467c59b401d95021b041358ae301b20d9c2d5897d166a057c406400f829a238c5a786210daa003c54086c104d22b8c8c094ff16c5003e427800f0c562c3a007c5c112ee117c5b2400d800a00d4a814009800a00d41c69502800b001401a82af00160024013800315862aec55f86ab0b8a003c443946700a6022c3b08bf7158a22c42ed88bd10be003455e93f71581003e00583c7000600d4159897d02e600740078352804f0014005805c8013001400485db004e003400285db001642fc2fe85e3078e004c01b40278012176c0028035001601441e394b904ae00242ed8035000a0344028800b078e52e42de8337055e0acc15a8b1d025651141878161004e1094272861b0afa031402a81d31c4205b44878341063a31cc58d944725f653fc9a487290076011402385a910c2211c436851b0ea619d46734055a21249840548341153d0146002800d8566104c30d800f07e90026005800925ae00141598413001e0fd4300800c80130014005800909b6033c12b8005055e00e430e800125d601c2004c009000a00d415782b50016000c1e3805100c6009c0c4803900fe139430e80c50002111421f8054804f001400583c700060abc15a805f221203240138179021a06b47c79467194e12e4531405f8016000c157806502c2017c7c7946709723882032c00b00060abc53181cd097205ec1a08f8e80c7182412b94b880a3001400583c700060abc15a85fd0b9a0194065818900723e3c272800128ce03ca004c005006a0abc005800900061aac097805100bb17f401540518d56001c4608bb117762a5c36b812c808f114c22a8ba280770174580400f80160f1c157888702ca0642004c0050016136c067802a800b0e3400282af025600aa002c00906fe0e5c1c68005008e014400582af006a003c0358003056600ec4608e07152e2f8c02e8bd7231200ac1fa813100f100ee0058003072e00d41bf838d000a00240238051055e003c035807b00c6114435585c300de3aa43b092fb25922b040ae808d117201e413686c5277e04c401d8bd280f7018c005800316ce3aa45b5406b80a200141cb8035056a002c3ab85cd217e16dc4a0861728023fb400081ae80c7002c0018b5f0016000c01a82af057a2a2c5dc8b35176e0eac5f188b7177a4fec362818f177e01e4098803a801f000c467800f1746000c5448103057a09ac25e84eb000615fc39580f51766018c2ee802b00f62ec2031c83103ba2ed45d8867b288e08e42344051808e00240058003071a0dfc01a82af0bb601442be860f00c6040c46784bd15122e8c15e826b09d61cac41880f5176a46245d94063806a0dfc0058003008e176c037806301322eea031c2af071a002c001806314fa299c136808e80c700d41bf838d0016000c02380090bb601442be860f00de021403188e3157e0af45f18831158d018e22882af006a0dfc1c6800b00060024028860f0d561b5c134806b011e2d8c5b780630249023e36b82af006a0dfc00580030012011c2ed80510afa183c355806f010a1cac3058005078a0af404788c10133179c015408f8b8a13ac1d58125013222dc6598c7119f6315442884c906121552042cbcd0bce2952031c6210209014601a800b0006011c028837f055e018c2ed813680df42945fb8bc280c7002c01a861d0b9a011c0048003071a0abc4608a97176201745f1918917ad017654b8bb116d62f3487b86ab17762f6415e826b08a20402028c02b078a1bb430682b307ea1b9c3758047000a0e341cb8035055e179c02e8ef5026206bc49f83230e024ab4028405d801600d415782b5039a03244268027004a1c04384934300a303845d38cb4808f0014015800b12be05c2004c0050016000c1c68397006a053400493b713f50036099861c80130e5c01a800b00060e341bf800916020abc57f8af51d522bdc09589fa80130e341cb814d0b9a02bc0154005800a1bb40d186190bb6066c1cb838d008e))) (q (q (ReplayFast.packedGroup 6 0x374c9868dfa80330b4c000802b039a138426d910903660e743ac806d25c209ec38c40178c22136c031802b280202442c48c4e802702dc5b0400580020012005c5ed00550016002867105a601e400580bd012e0af400b8075009e1a0433d80af015618843948055005201f444d845f10fa016444b85d50e3e13c405d801900ce1af40168025151e004a014c0290176014c04390250b2220a202ac67b015602bc33888b9116e2204863889b00fa00a405d84ed00b217540b7858900ba2a3c439404f80c21ae430f8097017a01e40278055101a00ac01c80bb27da00da02ac36106ce0e7c0b6801b015e00e49db80bb019601bc03e90a5010e019c00f404f84da00da00bc00b012e0af416980bd0ce209fc360826b073a005c03081270402030443b85bd261e1f9c0859081051205b405281b4802f002c04b82bd000a01e433d80ab0e52005c013c0230175002e00280790ce20b4c01380bb0052002c02a847d030e01f42ed80750d8200dc36b8269009e018433d80ab018a188444d887d11060d4442a844f115249c402c404f952a11b443d80870fd6013ca0d40278b3201ac03a83870d82001403c84550ce2009c037807d22ee429402c808702de00dc03086d704d2187c1134027804e02ba00fc4e1006100160028089010d001626d800100620004226801f0bc6001405d85c3003e151c000806b09b61b743388075015e0e1c09390a500c2176c00d86c50cf6051406f917c800b178c26d82d3000a17542ca86191052176c53c90a5017500162a385e30b2e00ac0b194df00fe0dfc0d18005073e02ec04b82bd0e56033a03fc0bb000f016404b82d300fe001c3958574819f13c42e18ec6815b0e74725404d815a025a00fc5e309b6000406785e9003e529404380310c3211342c885bd105202ec03a80ab006e0e1c0269026819f000403e40a38b8602ea039d17d0055019606d80a2807702ac00f8078806b06ac0d382fe805f056c01540278af200aa00ec4e10d8e1bbc01a80b9229500662ea8067005d00262de839b00ca00249cf80190076046410a80f6801301940048023002a021a004c06b073600740138008803302e400c4065804616f4032807316f102fe05d85bf00b101ce035839b017e01ca032c01d019e019430e40cf803a1394414400380062c9a037c00300dd032e001813e808f000c02340c780060ec2062c003029d02f60018f908177000c5cd40b380063352057c003027102b600186368157000c5d040a980061d02050c00317a5027e00183bc813b000c1dc40998006182204bc00316a101f60018b9480f3000c5c1407580062a12030c003173d01660018b8c8093375c1608e251ab60cc201bc003157100be38f86bd0092046c0ba40138236047c030802e80232e4413b8a7e801b05a4941857d001a16f430885d30002098490f91b90b2e30141aa85d7116a000c2e6860b05a6029c043803728da0164009937b073606b400880aa802700045c18b8d173613b4181816d04424da4430884710a2146c00992b9288631cc03c815321da07643e187a7021e03bc863830521522f3a01ec69d0d4a1bba009c31b06425114015400d82d24a0c2be800104c2004c2e9869f011a2d840438597180a0d540018619088a0b4c1818b8d0bb600345cd84530b7e35b408581af00fa43b4063400d82d2165c2228001180a46e413087570072003401e870d00ea06042dc408f8d3e174c48e910904690236130816901c60084a6b844500260004941857d180a000c5c683ff04c2038c01080a728da4bdc30c85db00020d54160800305fe042c04686c91f562e0c01580390a7e2e6a046c0e300024dea02cc1a703564bdc02c408b8d8e1764a4d83d507d9022626a802a810f000c0008b7c804f0e6c05385d5024620a407c8027171d020e63081cc80fb18649258030809b056445c40398bce002a014c5e10015008e04c800b8016173407e9327108211a430c861729d21644392813b041a0fd2005c00b0bc611a401290bf25c253d4015400ba17e002c2e6861702c62b24947400b8b9a11a401493510c2d000e36d8755000653cc015836913960ed41d685f302121bfc387870d0e6a0454677800b0baa184490f8cf500fa0adc36486ef109a475c9fe805109460442005d4f300560da439a81091396000c08a8cef0e1e1bfc2f983ad076a1b6c3aa861909ca008c041860502ce051c0918051069e002c41486eb073a29e4045884d1cae35d47268e4f19d234da005c1990015008e01585f30c321394273811506de000c015802306d206dc2f986190e1e0eb401c82fd0736022201cc02b139653cc0018023035e05e40df81bb036e17cc30c84e7022a0da439a86ff2a0e04241d683b5009a1b6c3aa839d00a2019c0db839d19de33d4149808726ee00e2043c14b2106475c047808702ae0232047ce031b9634b46b18dfd1b3e382c60c408d9c763114043867f09d23452043c0d303b21f0c7bb80871a3a349469e8d4308123512011c02b0be6272ca7980030c32139c1b48109022a1c3ca8383ad076a013436d875523ee0234011808f033e0bec01c80970fa2053414a8b7901c9023e19381b11fe60a7a011c90f0176008c193408d8c32139427394b911461f441558626811701441a78a791ca902162708379118d01fe1c187ee809b0134015407b851a0e7203cc2cd0f01) (ReplayFast.packedGroup 5 0x2f401580390176001400c94a5010e429400e86dd09b6537c01e869f0baa01ec003401d805600e4037401985a6005c05e802b007202ec00285db0186429404384e1204a00747d894d70b2e452c9b28f4f10520a54299839d01c9005e01580390176000c00284d90af245f48cb83af02f6011402180750d52174c84d8fb109ce4b84a4388b91162021c02381d3046e056442f85db1e960282007c2d3017a000c01b809700fa4f94a2f4003802e00640018029001e00ac2f8817b01ba47dc04181b0801f005c001802900d201ac00c85db001e0b4c0008051069e00141bf802d017601d43608033010e1b1ca4d802f016e067c0d28a0b0082170401585f1008a0324027804d1afa36c43a18de2809f358c15188651be101360268d5305463bc46d6404d81b600ac0328eed24c617b407480ed1b92050c0b18de4808339cc73e87611bce36cc7008d13086e22c407680db1f42217c7e78eec8067000400b8003005201a403580750d8202ec1bf80190bb6003c1698051069e170c0298bf71ce622c442f900b0df613d48748e0101b63bb2016c02900d6000c00b800f05a60004028834f000a398c72f803308d611dc69c802b2212067c0d28d771bc236bc6fd802d0a161d0a019ce5f1cca10dc043802f016e06946d78dfb0066054c06d84d3107e1c4c4328e3e805f1b1c24a817b005500a600182d3000201441a780b3005229e4056402985a60004028834f0006003c0598005002e398c3648e5f0d3e1bbc7d591070db201e4043847708e634e472d91f71de61b8a001c019002e003c0008005013a027c2f881c90bda072c0018fb1204a0074a6b86d922964d942cb80a91d9e0a543028531059e016c0454003810e003c079857d007200640bd85f1002e0b4c0008051069e000c05d80790b8639cc6f38d7f1c023754922805f232500660078619002f0004017804d0005003e00786110135003e0078001000600ac0bd804c801f003c0d78019002e0b4c0008051069e00140148ca7039e183c020803909c2021c00080a2808303c473b402d80722de2014c5ed15260612007c00f0eb201ac012c48109c20a3c04a8718801f003c000809c8033136c8fb8017001e07140e5803905a60004028834f035e009433685330031009600b800f038a072c01c84e1010e0b4c0008051069e009426d806f0cda010400c40259a8639ec23c8e6a803306bc2708087028e02fc2a38d411baa38046488de6802f003c000809e801f003c03182d30cda058c00b400f89c2139c1698001003231840d881af001e0a6403b84810eb21c6200cc4db05a60004028834f0056073400c827f00d602cc8fb8de11a72)) (q (ReplayFast.packedGroup 4 0x3a9c430884709da17042eb853f0a32042c1ed8c5917da02e4a18400380060014003859908aa0c0c00f806f0afa3a9c8bb853f10c21ae436090ed10a242a4008400f858213842eb8123003e31642ca85930042004c05b86af0d3e1244249873d0ed1001e002818d012e008c05d80070a8e02bc04386bf000a008c2e184f1214a014c2ed801b00de22e445b84db29be25c442380370baa15f400680fb04da38ac02c851b0156042c39e91890091001e04b802300fa02ec04386bf00460014a6780150ec222e405780590f1e05b401593b7006e0e7c1368e2b0de24fb401d40058282000e00180050002001a002c0b90009000e0008003000a001e043800f0055001600385bd000a1384a6e400f800e00e40514003800e008c05d800309c20072001c00705a6003c2de802b004602ec1ce8003000a1a7c30c803101c617b46028865056e33d400b81b10a66015c00e40178386044a007c023000e16f40078017017600645e0801d8b86021a00cc0030eb20014071802510ca0adc2e99447010245f401280070b7a001482a86190b120264a41808f19564e0a00bc0030d6601ca007c003000a003c2e98072801f001c2708b78800f0004015803905a602ec00b80bd000e151c2f694a5010e014c4588ec5012e0af401b8e97001d001e03e82d3002e) (q (ReplayFast.packedGroup 3 0xdfc2be844d21421bbc02c803f03ee024c03040078562000c1bf8005002600342728611000e026a006c00306fe0ac4002800d000e02ba006c00306fe004c01885d5000a163c0068dd7015d004e001837f036e0046002800306fe02bc473800f016a235401083f501620b040058c3d00623f0401a8b070b1e0232007c003000a0634063400b815e13842eb800306fe001405382c111ce003c005914b18ae021430c80710aae2a3a005c00500060dfc47382c1016e002c06680208017175ca6b90248007000c01340078096375a001c0af000a0b0400384e10bae3bf403c800f00b2000c008857d0016184a008c4552356) (ReplayFast.packedGroup 1 0x800f000a0aac003811d07ea00c415582b1000a001c08e802107ea048c08580090d92004400580870006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30083 : (runProg 6 (evenMask 217) (s30083,get4 s30083 0) p30083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h80 h87 h88 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have good : Claims4 f s30083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z4954 u15 15),Z882,Z882⟩,⟨Z1764,Z6022,Z1764,Z1764⟩,⟨Z2444,(R Z7440 u80 80),Z2444,Z2444⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1082,(R Z5121 u32 32),Z1082,Z1082⟩,⟨Z1954,Z6366,Z1954,Z1954⟩,⟨(R u120 Z2704 120),Z7737,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4172,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z5396 u63 63),Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z6674,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z632 78),Z4496,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1505,(R Z5602 u32 32),Z1505,Z1505⟩,⟨(R u60 Z2252 60),Z6989,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z4978 u15 15) u63 63),Z915,Z915⟩,⟨Z1816,Z6138,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7479 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R Z5202 u87 87),Z1127,Z1127⟩,⟨Z1985,Z6442,Z1985,Z1985⟩,(R u117 Z2741 117)⟩,⟨⟨Z482,(R (R Z4251 u63 63) u87 87),Z482,Z482⟩,⟨Z1377,(R Z5435 u32 32),Z1377,Z1377⟩,⟨Z2163,Z6740,Z2163,Z2163⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z687 78),Z4604,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1564,(R (R Z5646 u32 32) u63 63),Z1564,Z1564⟩,⟨Z2308,(R Z7072 u80 80),Z2308,Z2308⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),(R Z5002 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1854 68),Z6218,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2605,Z7580,Z2605,Z2605⟩⟩,⟨⟨Z316,(R Z4052 u15 15),Z316,Z316⟩,⟨(R u121 Z1265 121),(R (R Z5284 u63 63) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2026,Z6537,Z2026,Z2026⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨Z1421,(R Z5487 u63 63),Z1421,Z1421⟩,⟨Z2186,Z6835,Z2186,Z2186⟩,(R Z3050 u124 124)⟩,⟨⟨Z746,(R Z4905 u15 15),Z746,Z746⟩,⟨(R u88 Z1634 88),Z5753,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u62 Z2354 62),Z7150,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u88 (R u68 Z1013 68) 88),(R (R Z5050 u15 15) u63 63),(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨(R u117 Z1911 117),(R Z6306 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,Z7700,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),(R Z4101 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u58 58),(R Z5339 u63 63),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6594,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z580 68),(R Z4424 u32 32),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u61 61),Z5542,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2223,Z6928,Z2223,Z2223⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4926 u15 15) u87 87),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R u112 Z2428 112),Z7344,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z891,(R Z4958 u15 15),Z891,Z891⟩,⟨Z1787,Z6062,Z1787,Z1787⟩,⟨Z2453,(R Z7447 u80 80),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z180 1),Z3805,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R Z5137 u63 63),Z1101,Z1101⟩,⟨Z1963,Z6390,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z7761,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,(R Z4188 u63 63),Z436,Z436⟩,⟨Z1347,(R Z5418 u32 32),Z1347,Z1347⟩,⟨Z2131,Z6690,Z2131,Z2131⟩,(R u121 Z2935 121)⟩,⟨⟨Z637,(R Z4552 u63 63),Z637,Z637⟩,⟨Z1527,(R Z5611 u32 32),Z1527,Z1527⟩,⟨(R u112 Z2269 112),Z6998,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4982 u15 15) u32 32),Z935,Z935⟩,⟨(R u4 Z1825 4),Z6158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7514,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u88 Z1219 88),(R (R Z5221 u63 63) u87 87),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2003,Z6502,Z2003,Z2003⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z514 u15 15),(R Z4262 u32 32),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,Z5444,Z1387,Z1387⟩,⟨Z2171,Z6758,Z2171,Z2171⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u78 Z697 78),Z4626,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1585,(R Z5671 u63 63),Z1585,Z1585⟩,⟨(R Z2320 u61 61),Z7091,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z5013 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6242,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2609,Z7625,Z2609,Z2609⟩⟩,⟨⟨(R Z330 u87 87),(R Z4062 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1274 121),Z5313,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2034,Z6545,Z2034,Z2034⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z546,(R Z4366 u63 63),Z546,Z546⟩,⟨Z1426,(R Z5510 u32 32),Z1426,Z1426⟩,⟨Z2194,Z6859,Z2194,Z2194⟩,(R u60 Z3061 60)⟩,⟨⟨Z750,(R Z4909 u15 15),Z750,Z750⟩,⟨(R u1 Z1663 1),(R Z5778 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2375 112),Z7177,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3742,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R Z5075 u32 32),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1919,(R Z6322 u80 80),Z1919,Z1919⟩,⟨Z2661,Z7708,Z2661,Z2661⟩⟩,⟨⟨Z387,(R (R Z4119 u15 15) u63 63),Z387,Z387⟩,⟨Z1322,(R Z5343 u32 32),Z1322,Z1322⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,(R u120 (R u88 Z2898 88) 120)⟩,⟨⟨(R u68 Z592 68),(R Z4436 u32 32),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1473 u61 61),Z5560,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2230,(R Z6940 u80 80),Z2230,Z2230⟩,(R Z3259 u128 128)⟩,⟨⟨Z833,(R (R Z4932 u15 15) u87 87),Z833,Z833⟩,⟨Z1738,Z5974,Z1738,Z1738⟩,⟨(R u112 Z2432 112),(R Z7400 u80 80),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4966 u15 15) u32 32),Z897,Z897⟩,⟨Z1791,Z6094,Z1791,Z1791⟩,⟨(R u112 Z2491 112),(R Z7466 u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R Z5164 u63 63),Z1110,Z1110⟩,⟨Z1972,Z6410,Z1972,Z1972⟩,⟨(R u53 Z2731 53),Z7804,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4202 u32 32) u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1364,Z5422,Z1364,Z1364⟩,⟨Z2147,Z6714,Z2147,Z2147⟩,(R u121 Z2939 121)⟩,⟨⟨Z641,Z4570,Z641,Z641⟩,⟨(R u78 Z1532 78),(R Z5619 u32 32),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2275 112),Z7018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z943,(R (R (R Z4990 u15 15) u32 32) u63 63),Z943,Z943⟩,⟨(R u4 Z1833 4),Z6178,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,Z7525,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z262 78),Z3873,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5235 u32 32) u87 87),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2008,Z6514,Z2008,Z2008⟩,(R u117 Z2750 117)⟩,⟨⟨Z525,Z4294,Z525,Z525⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨Z2176,(R Z6787 u80 80),Z2176,Z2176⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4674,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1592,(R Z5686 u63 63),Z1592,Z1592⟩,⟨Z2336,Z7122,Z2336,Z2336⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R Z5021 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6270,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2618,Z7691,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4070 u15 15) u32 32),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5318,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6553,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z2806⟩,⟨⟨(R u4 Z555 4),Z4382,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1443 u124 124),(R (R Z5520 u32 32) u63 63),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2207,Z6870,Z2207,Z2207⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z754 u80 80),(R Z4913 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5806 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2383 78),Z7225,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),Z5091,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1933,(R Z6333 u80 80),Z1933,Z1933⟩,⟨Z2666,Z7715,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z396 1),Z4126,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1328,(R (R Z5351 u32 32) u63 63),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z6634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2920 57)⟩,⟨⟨Z619,(R Z4449 u32 32),Z619,Z619⟩,⟨Z1485,(R Z5580 u63 63),Z1485,Z1485⟩,⟨Z2236,Z6951,Z2236,Z2236⟩,Z3317⟩,⟨⟨(R u65 Z849 65),(R (R Z4939 u15 15) u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5989,Z1746,Z1746⟩,⟨(R u112 Z2436 112),(R Z7412 u80 80),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z4970 u15 15),Z908,Z908⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z7472 u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3837,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u88 Z1116 88),(R Z5182 u63 63),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨(R u117 Z2737 117),Z7821,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4222 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,(R Z5430 u63 63),Z1373,Z1373⟩,⟨(R Z2157 u58 58),Z6727,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z683 78),(R Z4587 u63 63),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1540 78),(R Z5627 u32 32),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2295,(R Z7038 u80 80),Z2295,Z2295⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z958,(R Z4994 u15 15),Z958,Z958⟩,⟨(R u4 Z1838 4),Z6202,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2585 u58 58),Z7544,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u78 Z274 78),Z3877,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1235,(R (R (R Z5246 u32 32) u63 63) u87 87),Z1235,Z1235⟩,⟨Z2014,Z6522,Z2014,Z2014⟩,(R u62 (R u53 Z2758 53) 62)⟩,⟨⟨Z532,Z4314,Z532,Z532⟩,⟨Z1396,(R Z5472 u63 63),Z1396,Z1396⟩,⟨Z2182,Z6830,Z2182,Z2182⟩,(R u121 Z3038 121)⟩,⟨⟨Z742,(R Z4706 u63 63),Z742,Z742⟩,⟨(R Z1601 u87 87),(R Z5724 u63 63),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2346,Z7133,Z2346,Z2346⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5031 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6286,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,Z7695,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z347 4),(R Z4084 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨(R u112 Z2061 112),Z6562,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u4 Z563 4),(R Z4418 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5531 u63 63),Z1447,Z1447⟩,⟨Z2219,Z6904,Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4922 u15 15) u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1706,(R Z5831 u63 63),Z1706,Z1706⟩,⟨(R u78 Z2392 78),Z7268,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z5102 u32 32),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1942,Z6350,Z1942,Z1942⟩,⟨(R u60 Z2681 60),Z7724,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5374,Z1336,Z1336⟩,⟨(R u121 Z2115 121),Z6654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z627 78),(R (R Z4467 u32 32) u63 63),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1497,(R Z5590 u32 32),Z1497,Z1497⟩,⟨Z2240,Z6984,Z2240,Z2240⟩,Z3325⟩,⟨⟨Z873,(R Z4944 u15 15),Z873,Z873⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨Z2440,(R Z7434 u80 80),Z2440,Z2440⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R Z4955 u15 15),Z885,Z885⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨Z2445,(R Z7441 u80 80),Z2445,Z2445⟩⟩,⟨⟨(R u68 Z174 68),Z3791,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R Z5122 u32 32),Z1093,Z1093⟩,⟨Z1957,Z6370,Z1957,Z1957⟩,⟨(R u120 Z2705 120),Z7744,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4185 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5403,Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z633 78),(R Z4510 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u62 Z1507 62),(R (R Z5607 u32 32) u63 63),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u60 Z2256 60),Z6990,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,(R (R Z4979 u15 15) u32 32),Z916,Z916⟩,⟨Z1817,Z6142,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7484 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,Z3859,Z225,Z225⟩,⟨Z1146,(R (R Z5207 u63 63) u87 87),Z1146,Z1146⟩,⟨Z1986,Z6493,Z1986,Z1986⟩,(R u117 Z2742 117)⟩,⟨⟨(R u78 Z485 78),(R (R Z4252 u63 63) u87 87),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1379,(R Z5437 u32 32),Z1379,Z1379⟩,⟨Z2164,Z6746,Z2164,Z2164⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z688 78),(R Z4618 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1580,(R Z5662 u63 63),Z1580,Z1580⟩,⟨(R Z2316 u61 61),(R Z7078 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),(R Z5004 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1857 68),Z6222,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2606,Z7586,Z2606,Z2606⟩⟩,⟨⟨Z322,(R (R Z4054 u15 15) u87 87),Z322,Z322⟩,⟨(R u121 Z1268 121),(R (R Z5291 u63 63) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2027,Z6538,Z2027,Z2027⟩,(R u53 Z2763 53)⟩,⟨⟨Z543,Z4338,Z543,Z543⟩,⟨Z1422,(R Z5498 u63 63),Z1422,Z1422⟩,⟨Z2187,Z6836,Z2187,Z2187⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z747,(R Z4906 u15 15),Z747,Z747⟩,⟨(R u88 Z1637 88),(R Z5760 u63 63),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u62 Z2356 62),Z7159,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u88 (R u68 Z1015 68) 88),(R (R Z5060 u32 32) u87 87),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨(R u117 Z1913 117),(R Z6309 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2648,Z7701,Z2648,Z2648⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),(R Z4104 u15 15),(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1315,(R Z5340 u32 32),Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z6602,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z581 68),(R Z4428 u32 32),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u61 61),(R Z5550 u63 63),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2224,(R Z6935 u80 80),Z2224,Z2224⟩,Z3256⟩,⟨⟨(R u1 Z814 1),(R (R Z4927 u15 15) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5962,Z1734,Z1734⟩,⟨(R u112 Z2429 112),Z7347,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z892,(R Z4960 u15 15),Z892,Z892⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R u112 Z2481 112),(R Z7461 u80 80),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3806,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u88 Z1103 88),(R Z5147 u63 63),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1965,Z6394,Z1965,Z1965⟩,⟨(R u53 Z2725 53),Z7797,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,(R Z4190 u87 87),Z440,Z440⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨Z2136,Z6693,Z2136,Z2136⟩,(R u121 Z2936 121)⟩,⟨⟨Z638,Z4556,Z638,Z638⟩,⟨Z1528,(R Z5612 u32 32),Z1528,Z1528⟩,⟨Z2270,Z7009,Z2270,Z2270⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R (R Z4983 u15 15) u32 32),Z938,Z938⟩,⟨(R u4 Z1827 4),Z6162,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7516,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3863,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u120 (R u88 Z1221 88) 120),(R (R Z5222 u32 32) u87 87),(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z2004,Z6506,Z2004,Z2004⟩,(R u117 Z2747 117)⟩,⟨⟨(R Z515 u15 15),(R Z4264 u32 32),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1388,Z5446,Z1388,Z1388⟩,⟨Z2173,Z6760,Z2173,Z2173⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u78 Z698 78),(R Z4646 u63 63),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1586,Z5675,Z1586,Z1586⟩,⟨(R Z2321 u61 61),Z7093,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R Z5015 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6253,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2610,Z7688,Z2610,Z2610⟩⟩,⟨⟨(R Z332 u87 87),(R Z4064 u15 15),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1276 121),(R Z5314 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6546,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z548 4),(R Z4368 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1431,(R Z5512 u32 32),Z1431,Z1431⟩,⟨Z2196,Z6861,Z2196,Z2196⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z751,(R Z4910 u15 15),Z751,Z751⟩,⟨Z1680,(R Z5782 u63 63),Z1680,Z1680⟩,⟨(R u112 Z2376 112),(R Z7191 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3753,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z5080,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R Z6326 u80 80),Z1924,Z1924⟩,⟨Z2662,Z7709,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u15 15) u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R Z5344 u32 32),Z1325,Z1325⟩,⟨(R u57 Z2086 57),Z6618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u120 (R u88 Z2901 88) 120)⟩,⟨⟨(R Z595 u80 80),(R Z4438 u32 32),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1476,(R Z5565 u63 63),Z1476,Z1476⟩,⟨Z2233,(R Z6942 u80 80),Z2233,Z2233⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4936 u15 15) u63 63) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5978,Z1741,Z1741⟩,⟨(R u112 Z2433 112),(R Z7401 u80 80),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R Z4967 u15 15),Z899,Z899⟩,⟨Z1797,Z6102,Z1797,Z1797⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z7468 u80 80),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3830,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u88 Z1113 88),Z5166,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨(R u53 Z2732 53),Z7806,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z464,(R Z4206 u87 87),Z464,Z464⟩,⟨Z1368,Z5423,Z1368,Z1368⟩,⟨Z2149,(R Z6716 u80 80),Z2149,Z2149⟩,(R u121 Z2940 121)⟩,⟨⟨Z644,Z4572,Z644,Z644⟩,⟨(R u78 Z1534 78),(R Z5620 u32 32),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2279 112),Z7020,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z945,(R Z4991 u15 15),Z945,Z945⟩,⟨(R u4 Z1834 4),Z6182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,Z7527,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3874,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u120 (R u88 Z1226 88) 120),(R (R Z5238 u32 32) u87 87),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z2009,Z6517,Z2009,Z2009⟩,(R u117 Z2751 117)⟩,⟨⟨Z526,(R Z4309 u63 63),Z526,Z526⟩,⟨Z1392,Z5456,Z1392,Z1392⟩,⟨Z2177,(R Z6789 u80 80),Z2177,Z2177⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4690 u63 63),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1595,(R Z5697 u63 63),Z1595,Z1595⟩,⟨Z2342,Z7124,Z2342,Z2342⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3721,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z999 68),(R Z5024 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6273,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2620,Z7692,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4072 u15 15) u32 32),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5319,Z1288,Z1288⟩,⟨(R (R Z2056 u48 48) u56 56),Z6557,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z557 4),Z4388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u124 124),Z5521,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2210,Z6890,Z2210,Z2210⟩,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R Z755 u80 80),(R Z4915 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5810 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2385 112),Z7239,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z5093,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R Z6334 u80 80),Z1935,Z1935⟩,⟨(R u60 Z2668 60),Z7719,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4130,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z5353,Z1329,Z1329⟩,⟨(R u57 Z2100 57),Z6638,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4450 u32 32),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1487,(R Z5587 u32 32),Z1487,Z1487⟩,⟨Z2237,Z6955,Z2237,Z2237⟩,Z3319⟩,⟨⟨(R u65 Z851 65),(R Z4940 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z5990,Z1749,Z1749⟩,⟨(R u112 Z2437 112),(R Z7413 u80 80),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R Z4971 u15 15),Z911,Z911⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z7475 u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3839,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u88 Z1117 88),(R Z5186 u63 63),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨Z1977,Z6430,Z1977,Z1977⟩,⟨(R u117 Z2738 117),Z7844,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4230 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1374,(R Z5431 u32 32),Z1374,Z1374⟩,⟨(R Z2159 u58 58),Z6734,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z684 78),(R Z4588 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1543 78),(R (R Z5631 u32 32) u63 63),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2296,Z7042,Z2296,Z2296⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u87 87),(R Z4996 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1848 68),Z6206,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,Z7562,Z2598,Z2598⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨(R u57 Z1239 57),(R (R Z5257 u63 63) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2021,Z6526,Z2021,Z2021⟩,(R u53 Z2759 53)⟩,⟨⟨Z535,(R Z4318 u32 32),Z535,Z535⟩,⟨(R u60 Z1398 60),Z5473,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2183,Z6831,Z2183,Z2183⟩,(R u121 Z3039 121)⟩,⟨⟨Z743,(R Z4707 u63 63),Z743,Z743⟩,⟨(R Z1603 u87 87),(R Z5731 u63 63),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2347,Z7135,Z2347,Z2347⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u88 (R u68 Z1008 68) 88),(R (R Z5035 u15 15) u63 63),(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨(R u117 Z1905 117),(R Z6294 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2635,Z7697,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z352 4),(R Z4088 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z5329,Z1305,Z1305⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6570,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u4 Z564 4),(R Z4419 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z5532,Z1450,Z1450⟩,⟨Z2220,Z6910,Z2220,Z2220⟩,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4923 u15 15) u87 87),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,(R Z5856 u63 63),Z1712,Z1712⟩,⟨Z2401,Z7279,Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5107,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,Z6358,Z1945,Z1945⟩,⟨(R u120 Z2693 120),Z7727,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4150,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5376,Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z6657,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4468 u32 32) u63 63),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1498,(R Z5593 u32 32),Z1498,Z1498⟩,⟨Z2241,Z6985,Z2241,Z2241⟩,Z3327⟩,⟨⟨Z875,(R (R Z4951 u15 15) u63 63),Z875,Z875⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2441,(R Z7435 u80 80),Z2441,Z2441⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,(R Z4956 u15 15),Z887,Z887⟩,⟨Z1770,(R Z6042 u80 80),Z1770,Z1770⟩,⟨Z2446,(R Z7442 u80 80),Z2446,Z2446⟩⟩,⟨⟨Z175,Z3801,Z175,Z175⟩,⟨(R Z1098 u24 24),(R (R Z5126 u32 32) u63 63),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R Z2716 u124 124),Z7745,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1344,(R Z5407 u63 63),Z1344,Z1344⟩,⟨(R u121 Z2126 121),Z6682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z634 78),(R Z4512 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u62 Z1509 62),(R Z5608 u32 32),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u60 Z2258 60),Z6993,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4980 u15 15) u32 32),Z917,Z917⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7490,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z228,Z3860,Z228,Z228⟩,⟨Z1147,(R (R Z5209 u32 32) u87 87),Z1147,Z1147⟩,⟨Z1995,Z6494,Z1995,Z1995⟩,(R u117 Z2743 117)⟩,⟨⟨Z490,Z4254,Z490,Z490⟩,⟨Z1381,(R Z5438 u32 32),Z1381,Z1381⟩,⟨Z2166,Z6753,Z2166,Z2166⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u78 Z695 78),(R Z4619 u63 63),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1582,Z5666,Z1582,Z1582⟩,⟨(R Z2318 u61 61),Z7084,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z5011 u15 15) u63 63),Z970,Z970⟩,⟨(R u68 Z1859 68),Z6226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z7593,Z2607,Z2607⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4056 u15 15) u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z5302 u63 63) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2028,Z6541,Z2028,Z2028⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z544,Z4346,Z544,Z544⟩,⟨Z1423,(R Z5502 u63 63),Z1423,Z1423⟩,⟨Z2188,Z6837,Z2188,Z2188⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z748,(R Z4907 u15 15),Z748,Z748⟩,⟨(R u88 Z1643 88),Z5762,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u62 Z2365 62),Z7161,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z5065 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z6310 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2649,Z7703,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4117 u15 15) u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5341 u32 32),Z1316,Z1316⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6606,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R u120 (R u88 Z2892 88) 120)⟩,⟨⟨(R u68 Z586 68),(R Z4430 u32 32),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u61 61),Z5551,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2225,(R Z6936 u80 80),Z2225,Z2225⟩,Z3257⟩,⟨⟨(R u1 Z817 1),(R (R Z4928 u15 15) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z5966,Z1735,Z1735⟩,⟨(R u112 Z2430 112),Z7348,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z894,(R Z4961 u15 15),Z894,Z894⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨(R u112 Z2482 112),(R Z7462 u80 80),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3808,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u88 Z1104 88),(R Z5156 u63 63),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R u53 Z2726 53),Z7799,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z450,(R Z4194 u87 87),Z450,Z450⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨Z2140,Z6694,Z2140,Z2140⟩,(R u121 Z2937 121)⟩,⟨⟨Z639,Z4566,Z639,Z639⟩,⟨(R u78 Z1529 78),(R (R Z5616 u32 32) u63 63),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2272,Z7012,Z2272,Z2272⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4985 u15 15) u32 32),Z941,Z941⟩,⟨(R u4 Z1828 4),Z6170,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3866,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u88 Z1222 88),(R Z5225 u87 87),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2005,Z6510,Z2005,Z2005⟩,(R u117 Z2748 117)⟩,⟨⟨Z517,Z4274,Z517,Z517⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨Z2174,(R Z6782 u80 80),Z2174,Z2174⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4647 u63 63),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1589,(R Z5679 u63 63),Z1589,Z1589⟩,⟨Z2322,Z7096,Z2322,Z2322⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3716,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z5016 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z6254,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2611,Z7689,Z2611,Z2611⟩⟩,⟨⟨(R Z333 u87 87),(R Z4066 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z6549,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z551 4),(R Z4370 u32 32),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1432,(R Z5513 u32 32),Z1432,Z1432⟩,⟨Z2198,Z6865,Z2198,Z2198⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R Z752 u80 80),(R Z4911 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5795 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7196 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z5087 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1929,(R Z6329 u80 80),Z1929,Z1929⟩,⟨Z2663,Z7710,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),(R Z4122 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z5346 u32 32),Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z6621,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u120 (R u88 Z2904 88) 120)⟩,⟨⟨Z599,(R Z4440 u32 32),Z599,Z599⟩,⟨Z1479,Z5572,Z1479,Z1479⟩,⟨Z2234,(R Z6943 u80 80),Z2234,Z2234⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z843 65),(R Z4937 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5985,Z1743,Z1743⟩,⟨(R u112 Z2434 112),(R Z7405 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R Z4968 u15 15),Z901,Z901⟩,⟨Z1799,(R Z6110 u80 80),Z1799,Z1799⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7470 u80 80),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3833,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u88 Z1114 88),Z5167,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1974,Z6418,Z1974,Z1974⟩,⟨(R u53 Z2735 53),Z7808,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4214 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨Z2151,Z6720,Z2151,Z2151⟩,(R u121 Z2941 121)⟩,⟨⟨Z645,(R Z4585 u63 63),Z645,Z645⟩,⟨Z1537,(R (R Z5624 u32 32) u63 63),Z1537,Z1537⟩,⟨(R u112 Z2281 112),Z7023,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z4992 u15 15),Z947,Z947⟩,⟨(R u4 Z1836 4),Z6193,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2581 u58 58),Z7535,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u78 Z268 78),Z3875,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5239 u32 32) u87 87),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2010,Z6520,Z2010,Z2010⟩,(R u117 Z2752 117)⟩,⟨⟨Z529,(R Z4310 u63 63),Z529,Z529⟩,⟨Z1393,(R Z5463 u63 63),Z1393,Z1393⟩,⟨Z2178,Z6796,Z2178,Z2178⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z703 78),(R Z4692 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1598,(R Z5701 u63 63),Z1598,Z1598⟩,⟨Z2344,Z7126,Z2344,Z2344⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3722,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u88 (R u68 Z1002 68) 88),(R (R Z5028 u15 15) u63 63),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨(R u53 Z1885 53),Z6277,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2621,Z7693,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z341 4),(R Z4076 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5326 u63 63),Z1299,Z1299⟩,⟨(R u112 Z2058 112),Z6558,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z560 4),Z4390,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1445 u124 124),Z5523,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2212,Z6897,Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z756 u80 80),(R Z4916 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7244,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),Z5097,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6338 u80 80),Z1937,Z1937⟩,⟨(R u60 Z2675 60),Z7720,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u1 Z405 1),Z4132,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1330,(R Z5362 u63 63),Z1330,Z1330⟩,⟨(R u57 Z2102 57),Z6642,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4465 u32 32) u63 63),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1495,(R Z5588 u32 32),Z1495,Z1495⟩,⟨Z2238,Z6982,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z859,(R Z4942 u15 15),Z859,Z859⟩,⟨Z1750,Z5994,Z1750,Z1750⟩,⟨Z2438,(R Z7417 u80 80),Z2438,Z2438⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R Z4973 u15 15),Z913,Z913⟩,⟨Z1814,Z6129,Z1814,Z1814⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z7476 u80 80),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3840,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u88 Z1118 88),(R Z5194 u87 87),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1982,Z6434,Z1982,Z1982⟩,⟨(R u117 Z2739 117),Z7846,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4234 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,(R Z5432 u32 32),Z1375,Z1375⟩,⟨(R Z2161 u58 58),Z6737,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z685 78),Z4592,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1548 u126 126),(R Z5638 u32 32),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2299,(R Z7068 u80 80),Z2299,Z2299⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),(R Z4997 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1851 68),Z6210,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,Z7578,Z2601,Z2601⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5267 u63 63) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z6533,Z2024,Z2024⟩,(R u53 Z2760 53)⟩,⟨⟨Z538,Z4322,Z538,Z538⟩,⟨(R u60 Z1409 60),(R Z5480 u63 63),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2184,Z6832,Z2184,Z2184⟩,(R u121 Z3040 121)⟩,⟨⟨Z744,(R Z4708 u63 63),Z744,Z744⟩,⟨(R Z1604 u87 87),(R Z5742 u63 63),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2348,Z7141,Z2348,Z2348⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z5042 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z6298 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2639,Z7698,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z361 68),(R Z4092 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1310 u58 58),Z5331,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u112 Z2065 112),Z6578,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u4 Z566 4),(R Z4420 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1453,Z5534,Z1453,Z1453⟩,⟨Z2221,Z6911,Z2221,Z2221⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R Z4924 u15 15) u32 32) u87 87),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1718,Z5914,Z1718,Z1718⟩,⟨Z2412,Z7288,Z2412,Z2412⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),(R Z5114 u63 63),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1948,Z6361,Z1948,Z1948⟩,⟨(R u120 Z2698 120),Z7728,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4166,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5381 u63 63),Z1338,Z1338⟩,⟨(R u121 Z2119 121),Z6662,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u78 Z629 78),Z4480,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1499,(R (R Z5597 u32 32) u63 63),Z1499,Z1499⟩,⟨Z2242,Z6986,Z2242,Z2242⟩,Z3331⟩,⟨⟨Z877,(R Z4952 u15 15),Z877,Z877⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨Z2442,(R Z7437 u80 80),Z2442,Z2442⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,(R Z4957 u15 15),Z888,Z888⟩,⟨Z1782,Z6061,Z1782,Z1782⟩,⟨Z2447,(R Z7444 u80 80),Z2447,Z2447⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1100 u24 24),Z5130,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R u53 Z2722 53),Z7756,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4187 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,(R Z5411 u63 63),Z1346,Z1346⟩,⟨(R u121 Z2128 121),Z6689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z635 78),Z4520,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u62 Z1518 62),(R Z5609 u32 32),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2264 u48 48),Z6997,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4981 u15 15) u32 32),Z924,Z924⟩,⟨(R u4 Z1822 4),Z6150,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7512,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R Z1151 u24 24),(R Z5210 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1998,Z6498,Z1998,Z1998⟩,(R u117 Z2744 117)⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1386,(R (R Z5442 u32 32) u63 63),Z1386,Z1386⟩,⟨Z2167,Z6756,Z2167,Z2167⟩,Z2999⟩,⟨⟨(R u78 Z696 78),(R Z4620 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1583,Z5667,Z1583,Z1583⟩,⟨(R Z2319 u61 61),Z7089,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z5012 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z6234 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z7603,Z2608,Z2608⟩⟩,⟨⟨Z329,(R Z4058 u15 15),Z329,Z329⟩,⟨(R u121 Z1271 121),(R (R Z5306 u63 63) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6542,Z2030,Z2030⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨Z1425,(R Z5509 u32 32),Z1425,Z1425⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,(R u60 Z3060 60)⟩,⟨⟨Z749,(R (R Z4908 u15 15) u32 32),Z749,Z749⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5767 u63 63),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7168,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z5072 u63 63) u87 87),Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z6318 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2660,Z7706,Z2660,Z2660⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),(R (R Z4118 u15 15) u63 63),(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨Z1317,(R Z5342 u32 32),Z1317,Z1317⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6610,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R u120 (R u88 Z2895 88) 120)⟩,⟨⟨(R u68 Z587 68),(R Z4432 u32 32),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u61 61),(R Z5558 u63 63),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2228,(R Z6939 u80 80),Z2228,Z2228⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z819 1),(R (R Z4929 u15 15) u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1736,(R Z5970 u80 80),Z1736,Z1736⟩,⟨(R u112 Z2431 112),Z7349,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R (R Z4965 u15 15) u63 63),Z895,Z895⟩,⟨Z1790,Z6082,Z1790,Z1790⟩,⟨(R u112 Z2485 112),(R Z7464 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3809,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u88 Z1105 88),Z5157,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1971,Z6409,Z1971,Z1971⟩,⟨(R u53 Z2728 53),Z7801,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4198 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1363,Z5421,Z1363,Z1363⟩,⟨Z2145,Z6702,Z2145,Z2145⟩,(R u121 Z2938 121)⟩,⟨⟨Z640,Z4568,Z640,Z640⟩,⟨Z1531,(R Z5617 u32 32),Z1531,Z1531⟩,⟨(R u112 Z2273 112),Z7014,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R (R Z4986 u15 15) u32 32),Z942,Z942⟩,⟨(R u4 Z1831 4),(R Z6174 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,Z7523,Z2560,Z2560⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5234 u63 63) u87 87),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2007,Z6513,Z2007,Z2007⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z518 u15 15),Z4290,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1390,(R Z5453 u63 63),Z1390,Z1390⟩,⟨Z2175,(R Z6785 u80 80),Z2175,Z2175⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4648 u63 63),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1591,Z5681,Z1591,Z1591⟩,⟨Z2334,Z7119,Z2334,Z2334⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5020 u15 15) u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6262,Z1871,Z1871⟩,⟨Z2613,Z7690,Z2613,Z2613⟩⟩,⟨⟨Z334,(R Z4068 u15 15),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5316,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6550,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z554 4),(R Z4372 u32 32),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1442 u124 124),(R Z5516 u32 32),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2206,Z6867,Z2206,Z2206⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z753 u80 80),(R Z4912 u15 15),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1692 65),Z5802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2381 78),(R Z7198 u80 80),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3483⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R Z5089 u32 32),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1931,(R Z6330 u80 80),Z1931,Z1931⟩,⟨Z2665,Z7712,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z395 1),(R Z4124 u87 87),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1327,(R Z5347 u32 32),Z1327,Z1327⟩,⟨(R u57 Z2093 57),Z6622,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z618,(R Z4446 u32 32),Z618,Z618⟩,⟨Z1481,(R Z5576 u63 63),Z1481,Z1481⟩,⟨Z2235,Z6948,Z2235,Z2235⟩,Z3263⟩,⟨⟨(R u65 Z845 65),(R Z4938 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5986,Z1744,Z1744⟩,⟨(R u112 Z2435 112),(R Z7409 u80 80),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3621,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,(R Z4969 u15 15),Z903,Z903⟩,⟨Z1805,Z6114,Z1805,Z1805⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z7471 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3835,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u88 Z1115 88),(R Z5171 u63 63),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨(R (R u53 Z2736 53) u61 61),Z7813,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4220 u87 87),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1372,Z5426,Z1372,Z1372⟩,⟨Z2154,Z6725,Z2154,Z2154⟩,(R u121 Z2942 121)⟩,⟨⟨Z651,(R Z4586 u63 63),Z651,Z651⟩,⟨(R u78 Z1538 78),(R Z5626 u32 32),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2292 u124 124),Z7029,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,(R Z4993 u15 15),Z952,Z952⟩,⟨(R u4 Z1837 4),Z6194,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2582 u58 58),Z7542,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u78 Z269 78),Z3876,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R (R Z5241 u32 32) u87 87),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2012,Z6521,Z2012,Z2012⟩,Z2753⟩,⟨⟨Z531,(R Z4311 u63 63),Z531,Z531⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨Z2180,Z6829,Z2180,Z2180⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4705 u63 63),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1600 u87 87),(R Z5716 u63 63),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2345,Z7131,Z2345,Z2345⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3725,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1004 68),(R Z5030 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6282,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,Z7694,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),(R Z4080 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5327 u32 32),Z1300,Z1300⟩,⟨(R u120 Z2059 120),Z6561,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1446 u124 124),Z5524,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2216,(R Z6902 u80 80),Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4920 u15 15) u63 63),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1703 65),(R Z5827 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7266,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z5101 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,(R Z6342 u80 80),Z1939,Z1939⟩,⟨(R u60 Z2680 60),Z7723,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R Z5372 u63 63),Z1335,Z1335⟩,⟨(R u121 Z2112 121),Z6646,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z626 78),(R (R Z4466 u32 32) u63 63),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1496,(R Z5589 u32 32),Z1496,Z1496⟩,⟨Z2239,Z6983,Z2239,Z2239⟩,Z3323⟩,⟨⟨Z864,(R Z4943 u15 15),Z864,Z864⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨Z2439,(R Z7419 u80 80),Z2439,Z2439⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,(R Z4974 u15 15),Z914,Z914⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7477 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,(R (R Z5195 u32 32) u87 87),Z1122,Z1122⟩,⟨Z1984,Z6438,Z1984,Z1984⟩,(R u117 Z2740 117)⟩,⟨⟨(R u78 Z479 78),(R (R Z4250 u63 63) u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1376,(R Z5434 u32 32),Z1376,Z1376⟩,⟨(R Z2162 u58 58),Z6738,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z686 78),Z4600,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,(R (R Z5642 u32 32) u63 63),Z1553,Z1553⟩,⟨Z2302,(R Z7071 u80 80),Z2302,Z2302⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R (R Z5001 u15 15) u63 63),Z967,Z967⟩,⟨(R u68 Z1853 68),Z6214,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z7579,Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3881,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5276 u63 63) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2025,Z6534,Z2025,Z2025⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z540,Z4330,Z540,Z540⟩,⟨(R Z1415 u32 32),Z5483,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2185,Z6833,Z2185,Z2185⟩,(R u121 Z3041 121)⟩,⟨⟨Z745,(R (R Z4904 u15 15) u87 87),Z745,Z745⟩,⟨(R Z1605 u87 87),(R Z5746 u63 63),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2353,Z7148,Z2353,Z2353⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R Z5046 u15 15) u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R Z6305 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,Z7699,Z2645,Z2645⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),(R Z4098 u15 15),(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨(R Z1311 u58 58),Z5332,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u112 Z2067 112),Z6582,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z574 68),(R Z4422 u32 32),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1455,(R Z5541 u63 63),Z1455,Z1455⟩,⟨Z2222,Z6913,Z2222,Z2222⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4925 u15 15) u87 87),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),(R Z7301 u80 80),(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,(R Z5118 u32 32),Z1076,Z1076⟩,⟨Z1949,Z6362,Z1949,Z1949⟩,⟨(R u120 Z2699 120),Z7730,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5389 u63 63),Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z631 78),Z4490,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,(R Z5598 u32 32),Z1500,Z1500⟩,⟨(R u60 Z2245 60),Z6988,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3337⟩,⟨⟨Z879,(R (R Z4953 u15 15) u32 32),Z879,Z879⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,⟨Z2443,(R Z7438 u80 80),Z2443,Z2443⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30083 ok30083)
