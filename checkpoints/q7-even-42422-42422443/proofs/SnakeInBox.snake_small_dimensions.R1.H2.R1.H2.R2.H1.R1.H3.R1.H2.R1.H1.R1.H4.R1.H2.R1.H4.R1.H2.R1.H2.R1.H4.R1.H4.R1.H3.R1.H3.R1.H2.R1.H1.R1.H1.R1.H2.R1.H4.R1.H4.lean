import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s29388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 34637904994319) (lf 131955757547606) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 999917871176597592) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 7010609514903689986084) (lf 2056439) (lf 2056439))) (node (node (lf 13758472331) (lf 963872583899070522) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 137999447515168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 6493947546356924235790) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 7969930291925018607676) (lf 2072827) (lf 2072827))) (node (node (lf 12684845197) (lf 11543363628) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 1022431474689376278) (lf 139100906021037) (lf 139100906021037)) (node (lf 13208400242012121219110) (lf 693636812161368086) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293453)) (node (node (lf 8486322021408760414342) (lf 1080983764853276724) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 828753597545512998) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 720660608948895770) (lf 8389500973) (lf 8389500973)) (lf 3490125))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 136354877866086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 6789095450437302304780) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 1153022671488221232) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 16107233392) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 1022413881831981068) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 8191075022739054264334) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606910140) (lf 1153035867104346182) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812127759) (lf 8855401020266358947884) (lf 1812127759) (lf 1812127759)) (node (lf 140200551866551) (lf 882790196004290586) (lf 140200551866551) (lf 140200551866551)) (node (lf 16175112393) (lf 7010510428015306260502) (lf 16175112393) (lf 16175112393)) (lf 3227941)) (node (node (lf 1384613) (lf 138550679928886) (lf 1384613) (lf 1384613)) (node (lf 1679437) (lf 1022425978875985968) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 7674701303260138422298) (lf 7584211023) (lf 7584211023)) (lf 3227993))) (node (node (node (lf 598041) (lf 11678048302) (lf 598041) (lf 598041)) (node (lf 97318524526737) (lf 9298185946023162839116) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804653084887) (lf 792710506405560332) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 7969840217733447778360) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 136348502523982) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119897) (lf 720654012348891150) (lf 66524279119897) (lf 66524279119897)) (node (lf 17248805073) (lf 828740402936217614) (lf 17248805073) (lf 17248805073)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 131953073193006) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1022420480244023328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 1153022669743390742) (lf 892971) (lf 892971)) (lf 3309873)) (node (node (lf 12550758539) (lf 138550948364346) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 999900278990553144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792662171728) (lf 8191147090228696973344) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3424613))) (node (node (node (lf 9597722763) (lf 139647037456436) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1144052852273938510) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 999876089399181324) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 1153030368606601272) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 1135033558995271782) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 140754333843470) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 936826793993306126) (lf 1876195) (lf 1876195)) (lf 3162371)) (node (node (lf 125355869667493) (lf 14362001460) (lf 125355869667493) (lf 125355869667493)) (node (lf 963880284776317062) (lf 1022413883442593828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958059) (lf 8191237156723686408214) (lf 1958059) (lf 1958059)) (lf 3522875)) (node (node (lf 103915728511141) (lf 126457528238156) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 1022425980218163268) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 7969876233336327274528) (lf 974965) (lf 974965)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 91277957943849737030778894) (lf 125358956118106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794259) (lf 17181925468) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 8191147093527231856678) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 13690830855) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091763) (lf 138001460781118) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 7305604285601620901902) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 1153040264479834172) (lf 2072701) (lf 2072701))) (node (node (lf 1548429) (lf 126455380754476) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 1022439171270885398) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 6789122477532624715798) (lf 15503777959) (lf 15503777959)) (lf 3162391)) (node (node (lf 2751782949) (lf 102266795671606) (lf 2751782949) (lf 2751782949)) (node (lf 1777865) (lf 882796793074057254) (lf 1777865) (lf 1777865)) (node (lf 16175177933) (lf 7010555466210603302938) (lf 16175177933) (lf 16175177933)) (lf 3490127))) (node (node (node (lf 581639) (lf 11543085063) (lf 581639) (lf 581639)) (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 7674566187574735667212) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 1153025970023153712) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731789) (lf 16912539772) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 855760901658624012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 6494001589552452780046) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 8191327260602071187536) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375563279) (lf 8855473077860397006892) (lf 6375563279) (lf 6375563279)) (node (lf 139650796044470) (lf 1022431474957811738) (lf 139650796044470) (lf 139650796044470)) (node (lf 16712081609) (lf 7231916392896497319958) (lf 16712081609) (lf 16712081609)) (lf 3227943)) (node (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 999895880944042032) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1153030366593335322) (lf 7449927727) (lf 7449927727)) (lf 3391835))) (node (node (node (lf 1384583) (lf 981880385338818606) (lf 1384583) (lf 1384583)) (node (lf 132503030833321) (lf 1135024762163740750) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631447) (lf 7674674273965792755724) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 7305766438277950718008) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252850316) (lf 1035945571099918422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416630952) (lf 1022413881966198798) (lf 12416630952) (lf 12416630952)) (node (lf 14564335777) (lf 8191201123528620867598) (lf 14564335777) (lf 14564335777)) (lf 9445881521099197104318)) (node (node (lf 12013854883) (lf 1080959575597367342) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 1022431475360464928) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 7969840199041750106134) (lf 811083) (lf 811083)) (lf 3522869)) (node (node (lf 33538124898341) (lf 1080966172667134010) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139599) (lf 1022421581634715708) (lf 44535523139599) (lf 44535523139599)) (node (lf 1657386792527724592) (lf 7674674284960909033504) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3408231))) (node (node (node (lf 11476787339) (lf 100064618463286) (lf 11476787339) (lf 11476787339)) (node (lf 102266796662946) (lf 8855473100950141190230) (lf 102266796662946) (lf 102266796662946)) (node (lf 1549304248486395928) (lf 6124994650483552600078) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17249018103) (lf 8191327247407931654200) (lf 17249018103) (lf 17249018103))) (node (node (lf 6107127819) (lf 1144050653854679160) (lf 6107127819) (lf 6107127819)) (node (lf 105015911211163) (lf 1022407285433204758) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1153040261392826382) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 16107044916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 1022420480512458788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056363) (lf 936831192039817238) (lf 2056363) (lf 2056363)) (lf 3195205)) (node (node (lf 103915460010125) (lf 139651667968076) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 140752723673156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 138553095848026) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352197) (lf 6789077436038792790028) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 1153024869840420902) (lf 1728691) (lf 1728691))) (node (node (lf 5301739535) (lf 14362001415) (lf 5301739535) (lf 5301739535)) (node (lf 105015777091735) (lf 693631315072991244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331803290) (lf 6493974567954688507918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675347516) (lf 8191291221909447508030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228128795) (lf 139649520484396) (lf 4228128795) (lf 4228128795)) (node (lf 4228341807) (lf 1022405086678351898) (lf 4228341807) (lf 4228341807)) (node (lf 16711999717) (lf 7674566193072293806102) (lf 16711999717) (lf 16711999717)) (lf 3490079)) (node (node (lf 3825541157) (lf 112162400469046) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1022435873809694758) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 7010591495007622332442) (lf 15906676909) (lf 15906676909)) (lf 3260753))) (node (node (node (lf 1630343) (lf 94567060324396) (lf 1630343) (lf 1630343)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 6789140486433576091660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 1153029268558086192) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 112159246368844) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1022425976460066828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070935) (lf 6789194530728616263694) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953199) (lf 1153043564356943952) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6375858199) (lf 100067235512366) (lf 6375858199) (lf 6375858199)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 1080990369708572840) (lf 6936804516513626652694) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3457325)) (node (node (lf 11745468587) (lf 112162668904506) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 140754334122032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 999883785980575770) (lf 16175194343) (lf 16175194343)) (lf 3539291))) (node (node (node (lf 1646761) (lf 1144009971924451374) (lf 1646761) (lf 1646761)) (node (lf 8855234388183685070992) (lf 1135026961187029070) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 7010609501709550452748) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 8191210153817619808312) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 1144031962157006934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16644513960) (lf 855762001170251790) (lf 16644513960) (lf 16644513960)) (node (lf 122060287901856) (lf 7674701296663068655630) (lf 122060287901856) (lf 122060287901856)) (lf 141304358969585)) (node (node (lf 55528894341157) (lf 8855419035764380090414) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022439171941974048) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7305766419586253045782) (lf 1958125) (lf 1958125)) (lf 3522871)) (node (node (lf 33538393350157) (lf 9298122885732774887482) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 972880880249536572) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177937) (lf 1153022670414479392) (lf 16175177937) (lf 16175177937)) (lf 3539303))) (node (node (node (lf 7453250302387237781643) (lf 1035927978913873974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 8855473103149164445786) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777865) (lf 7010438366023221690382) (lf 1777865) (lf 1777865)) (node (lf 17249018041) (lf 7674701321951836094524) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698373275) (lf 1080958476085526572) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 828744801452490774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906676933) (lf 5903651740395191353366) (lf 15906676933) (lf 15906676933)) (lf 3227913)) (node (node (lf 96218610196643) (lf 1026932871938015284) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 891802892817186852) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 140747555438614) (lf 7584194661) (lf 7584194661)) (lf 3342661)) (node (node (lf 8707655931444491223180) (lf 15435874382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579145) (lf 1022439174492110918) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 8191327234213792120864) (lf 811059) (lf 811059)) (lf 3424627)))) (node (node (node (node (lf 106663500660870) (lf 3383707) (lf 106663500660870) (lf 106663500660870)) (node (lf 96218744414351) (lf 136354743648356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777861) (lf 675616916093714444) (lf 1777861) (lf 1777861)) (node (lf 8121131109) (lf 1153030367398641702) (lf 8121131109) (lf 8121131109))) (node (node (lf 79174434898054) (lf 14630838362) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802102669463) (lf 738667311346778124) (lf 135802102669463) (lf 135802102669463)) (node (lf 191321265094732) (lf 7231844330904412749838) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304224653501) (lf 999906875724759108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375612439) (lf 8486421102795223040044) (lf 6375612439) (lf 6375612439)) (node (lf 69823216672815) (lf 828747000475746330) (lf 69823216672815) (lf 69823216672815)) (node (lf 16175128777) (lf 1153009475603660822) (lf 16175128777) (lf 16175128777)) (lf 3244321)) (node (node (lf 12416524455) (lf 125356540198966) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 846773493613166640) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 1153022670011826202) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473751))) (node (node (node (lf 204817) (lf 1144008872412823596) (lf 204817) (lf 204817)) (node (lf 11215841098488869093392) (lf 8855419052257054507084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 6789194529629104635916) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 1153040263674527792) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 117656804573262) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 140752723214348) (lf 66524279136309) (lf 66524279136309)) (node (lf 139652943790294) (lf 1153018271159943182) (lf 139652943790294) (lf 139652943790294)) (lf 141304358887615)) (node (node (lf 1318945) (lf 117659421818926) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1022413883174158368) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 7674674279463350894614) (lf 909421) (lf 909421)) (lf 3522863)) (node (node (lf 11745452195) (lf 125356808634426) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 882806688678707256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 6789140497428692369440) (lf 16040911023) (lf 16040911023)) (lf 3318163))) (node (node (node (lf 1812045835) (lf 9060335668) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 1144040757645852750) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 8191237151226128269324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 1153029269094957112) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 1117018060974129252) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 972855591482097678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 1153029266276384782) (lf 827491) (lf 827491)) (lf 17249050873)) (node (node (lf 94569275629730) (lf 1026922976333217844) (lf 94569275629730) (lf 94569275629730)) (node (lf 98530627489893313900199942) (lf 140754333990944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 8191210135125922136086) (lf 1941675) (lf 1941675)) (lf 3391803)) (node (node (lf 90673421184014633310388236) (lf 13690847308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 140754334220348) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 7674701306558673305632) (lf 17248952529) (lf 17248952529)) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 12482723845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950764785700) (lf 9372026979807314968678) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 51133398278171) (lf 675618015605342222) (lf 51133398278171) (lf 51133398278171)) (node (lf 1024123) (lf 1153029269363392572) (lf 1024123) (lf 1024123))) (node (node (lf 10805797005) (lf 8043618180232095678508) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860085) (lf 855766399216762902) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369543845) (lf 7010456384819777716246) (lf 15369543845) (lf 15369543845)) (lf 3178765)) (node (node (lf 127005875298467) (lf 131948912164916) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1022439172210409508) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 6936696432321592819738) (lf 8389501029) (lf 8389501029)) (lf 3293511)) (node (node (lf 1433647) (lf 17046683726) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 124808529150032) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 6789194542823244169252) (lf 2056437) (lf 2056437)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 136353804124246) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151171) (lf 140752723837016) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 1153024869706203172) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835723) (lf 1135009369739460666) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 137999715950628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 6789095451536813932558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 1153035866433257532) (lf 2089211) (lf 2089211))) (node (node (lf 1319053) (lf 117659287601196) (lf 1319053) (lf 1319053)) (node (lf 16980091067) (lf 972859989528608790) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 8191048005539336503318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326221)) (node (node (lf 8486322024707362447494) (lf 1135026961187029044) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1646789) (lf 846767996055027750) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 8191075029336124031002) (lf 7315497005) (lf 7315497005)) (lf 3408207))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587207) (lf 8191048000041778364428) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 7010609521500759752752) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731791) (lf 16644104312) (lf 2214731791) (lf 2214731791)) (node (lf 135802505322663) (lf 828739303894351884) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 1153009475066789902) (lf 69825364451407) (lf 69825364451407)) (node (lf 1139548161054703804) (lf 8191327255104513048646) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4228079639) (lf 8855419034664868462636) (lf 4228079639) (lf 4228079639)) (node (lf 140200551866543) (lf 1022424877887946778) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175112361) (lf 8191102048734865047574) (lf 16175112361) (lf 16175112361)) (lf 3309861)) (node (node (lf 12416589993) (lf 139650191573046) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 1022431476434206768) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 855768597770256410) (lf 7584210991) (lf 7584210991)) (lf 3277145))) (node (node (node (lf 598057) (lf 918829990555516974) (lf 598057) (lf 598057)) (node (lf 132503030849709) (lf 9298239989218691383372) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1153018271025725452) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 846777891189915704) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 138547525812302) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1022405085873045518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14966988961) (lf 8191183109130111352846) (lf 14966988961) (lf 14966988961)) (lf 9445881521099734106334)) (node (node (lf 11476967587) (lf 136351119769646) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 882793494539173920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 7010609507207108591638) (lf 909411) (lf 909411)) (lf 3375413)) (node (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1022439173552586808) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657386792662171696) (lf 1153018272367902752) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3457381))) (node (node (node (lf 10403029131) (lf 12214255623) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 8855419057754612645974) (lf 12550856883) (lf 12550856883)) (node (lf 1549287205854838808) (lf 140746884349964) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13872496543863466033208) (lf 936849883737489464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 1135039056553410672) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 693636812631130134) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 8191291195521168441358) (lf 1892579) (lf 1892579)) (lf 3293443)) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 828752498033885220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859787) (lf 8191246163922941165590) (lf 1859787) (lf 1859787)) (lf 3350935)) (node (node (lf 97318390243469) (lf 131955086458956) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1022431477776384068) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 7969885240535582031904) (lf 958563) (lf 958563)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155307) (lf 126458467762266) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 8190993956846249820172) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 1153018272770555942) (lf 2056371) (lf 2056371))) (node (node (lf 13758734477) (lf 13691314252) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 138003205611608) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 7674539167076483022862) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329235005) (lf 140750105575484) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103364831690892) (lf 131952938975276) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638576148527) (lf 1130525562327777302) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 6936696430122569564182) (lf 131407143297191) (lf 131407143297191)) (lf 3211543)) (node (node (lf 3288670247) (lf 7896044233139708969014) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7231916395095520575514) (lf 16175177901) (lf 16175177901)) (lf 3178833))) (node (node (node (lf 1171591) (lf 11543830572) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 7969714092754625363980) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 7674728336952530599984) (lf 2072821) (lf 2072821))) (node (node (lf 3288473613) (lf 17046683653) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 882782499422896140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054863) (lf 7010510423617259749390) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 1153040265822011472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858203) (lf 9372062976718496792620) (lf 6375858203) (lf 6375858203)) (node (lf 139650796044462) (lf 972862188551864346) (lf 139650796044462) (lf 139650796044462)) (node (lf 16712081577) (lf 792716003963699222) (lf 16712081577) (lf 16712081577)) (lf 3309863)) (node (node (lf 3154485291) (lf 9298140897932261146678) (lf 3154485291) (lf 3154485291)) (node (lf 59929625501773) (lf 140749300326448) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735119) (lf 936833391063072794) (lf 8523735119) (lf 8523735119)) (lf 3440987))) (node (node (node (lf 1646727) (lf 1035923580867362862) (lf 1646727) (lf 1646727)) (node (lf 132503030833297) (lf 1144031961552699470) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 828739303424589836) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 7674701319752812838968) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1080981567373705302) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 828740403405979662) (lf 16644513974) (lf 16644513974)) (node (lf 17248755873) (lf 1153024868229808142) (lf 17248755873) (lf 17248755873)) (lf 9408965512754617893054)) (node (node (lf 8338730055520019054755) (lf 1135002771931119662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 972865487086747680) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 846759199492243478) (lf 811051) (lf 811051)) (lf 3408183)) (node (node (lf 24741897609229) (lf 1135009369000886330) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784583) (lf 882808887701962812) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248952559) (lf 7969822190140798730272) (lf 17248952559) (lf 17248952559)) (lf 3424615))) (node (node (node (lf 13624270987) (lf 963870384875814966) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 9298239994716249522262) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777879) (lf 6493929531958414721038) (lf 1777879) (lf 1777879)) (node (lf 16712130745) (lf 999900278654992440) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 1144052852877934716) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 747680008159674390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134604257418382426180) (lf 999877188910809102) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 16643981364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 855774095798157348) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 8191291199919214952470) (lf 1663147) (lf 1663147)) (lf 3227973)) (node (node (lf 130304812884133) (lf 14362001486) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540187664) (lf 1022431477910601798) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 8191291205416773091360) (lf 974931) (lf 974931)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 139652607492186) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777875) (lf 6936651388628737638412) (lf 1777875) (lf 1777875)) (node (lf 9224480056518695862450) (lf 7305766428382346068006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5301985295) (lf 14362402902) (lf 5301985295) (lf 5301985295)) (node (lf 135802505339063) (lf 1022401787203895308) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 6789122473134578204686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675216444) (lf 1153035866567475262) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375612443) (lf 918828887218683948) (lf 6375612443) (lf 6375612443)) (node (lf 69823216705583) (lf 738675007928172570) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023753) (lf 7969714098252183502870) (lf 15504023753) (lf 15504023753)) (lf 3522847)) (node (node (lf 3825606697) (lf 12214452278) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 124805710577702) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 7231952423892539605018) (lf 16980484301) (lf 16980484301)) (lf 3342673))) (node (node (node (lf 204807) (lf 963864887317676076) (lf 204807) (lf 204807)) (node (lf 62125695688721) (lf 981896874993238092) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151126) (lf 7010501415318493364236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 1153030368069730352) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 981896878013235276) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1022431474018287628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 7010555459613533536270) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953183) (lf 1153043564893814872) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6375858191) (lf 102266258800686) (lf 6375858191) (lf 6375858191)) (node (lf 13356277955) (lf 747685505717813280) (lf 13356277955) (lf 13356277955)) (node (lf 1117019166727536808) (lf 7010591492808599076886) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3522861)) (node (node (lf 11611234467) (lf 12482887738) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 846777891659677752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 140747823874074) (lf 17114734831) (lf 17114734831)) (lf 3195229))) (node (node (node (lf 109962438246534) (lf 425989) (lf 109962438246534) (lf 109962438246534)) (node (lf 1080961229026328720) (lf 1144034160575987790) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 7969840193544191967244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1153025970560024632) (lf 16577781975) (lf 16577781975))) (node (node (lf 12215050374) (lf 1035947770123173978) (lf 12215050374) (lf 12215050374)) (node (lf 1531963) (lf 882783598934523918) (lf 1531963) (lf 1531963)) (node (lf 140752388292768) (lf 855762000700489742) (lf 140752388292768) (lf 140752388292768)) (lf 17249067257)) (node (node (lf 88255274378863047984037892) (lf 12214255668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 1130525562998865952) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941731) (lf 7674701301061115166742) (lf 1941731) (lf 1941731)) (lf 3277113)) (node (node (lf 33538124849165) (lf 8855419042361449857082) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 103360737542204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177905) (lf 7010609512704666730528) (lf 16175177905) (lf 16175177905)) (lf 3359083))) (node (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 9372026973210245202010) (lf 64325524332597) (lf 64325524332597)) (node (lf 2040025) (lf 7231799294908138962958) (lf 2040025) (lf 2040025)) (node (lf 141303956054201) (lf 8191210156016643063868) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073868939) (lf 100067101294636) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 1022418280549646358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 6493947550754970746902) (lf 15906676901) (lf 15906676901)) (lf 3260681)) (node (node (lf 100616656707747) (lf 1080976068271767604) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436416069) (lf 1022425978070679588) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1153043560464629782) (lf 8389533805) (lf 8389533805)) (lf 3162439)) (node (node (lf 8707709976289488486540) (lf 16107044942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948557) (lf 140750776721478) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 999887084515459104) (lf 679987) (lf 679987)) (lf 3473779)))) (node (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 105015105904783) (lf 138553766936676) (lf 105015105904783) (lf 105015105904783)) (node (lf 2007257) (lf 8191029985643268849676) (lf 2007257) (lf 2007257)) (node (lf 8121131061) (lf 1153035864956862502) (lf 8121131061) (lf 8121131061))) (node (node (lf 95667176464518) (lf 15301640197) (lf 95667176464518) (lf 95667176464518)) (node (lf 105015642841255) (lf 1022407284762116108) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7674566188674247294990) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 140750642446404) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4228128783) (lf 8855355984270085161004) (lf 4228128783) (lf 4228128783)) (node (lf 8523341879) (lf 846761398985261082) (lf 8523341879) (lf 8523341879)) (node (lf 16175128745) (lf 6789140491931134230550) (lf 16175128745) (lf 16175128745)) (lf 3277089)) (node (node (lf 1384615) (lf 126456051843126) (lf 1384615) (lf 1384615)) (node (lf 14698504387) (lf 1022420481317765168) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 7010609509406131847194) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 335889) (lf 819750798753185838) (lf 335889) (lf 335889)) (node (lf 11216124826914795094032) (lf 9150566957436944203852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 7010555458514021908492) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 140749300269104) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 119855827861582) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136297) (lf 140754333827084) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967054545) (lf 7010591488410552565774) (lf 14967054545) (lf 14967054545)) (lf 141304358756543)) (node (node (lf 158331889188880) (lf 119858445107246) (lf 158331889188880) (lf 158331889188880)) (node (lf 1613893) (lf 828750299010629664) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 7969822184643240591382) (lf 893027) (lf 893027)) (lf 3211569)) (node (node (lf 12550791339) (lf 126456320278586) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 1022425979412856888) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 6789194540624220913696) (lf 17114718383) (lf 17114718383)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 117656804573236) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 1135039055815114830) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 1153029266142167052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 7674737348549831868472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825410071) (lf 1135032459483644004) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 1022435872199081998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 891790797719519246) (lf 843875) (lf 843875)) (lf 17249050865)) (node (node (lf 1026915284316102818) (lf 1080966172666970164) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821732469624815622) (lf 747687704741068836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1153025968278323222) (lf 1958115) (lf 1958115)) (lf 3440955)) (node (node (lf 90673421238057828838834188) (lf 117661435084876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523156041) (lf 891817186468347966) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952497) (lf 855771896305139744) (lf 17248952497) (lf 17248952497)) (lf 3506539))) (node (node (node (lf 9887797121270128132100) (lf 12482723847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 137998105337868) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 8191029986742780477454) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 7969885255928744820796) (lf 1040507) (lf 1040507))) (node (node (lf 12684894363) (lf 8855274919476792344620) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860077) (lf 1022424877619511318) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 7231817313704694988822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195149)) (node (node (lf 127005875364007) (lf 138546787237940) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 140752723410980) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 7010483408616565243930) (lf 7315693645) (lf 7315693645)) (lf 3342663)) (node (node (lf 26941189349391) (lf 119861129461846) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948497) (lf 999913473130086480) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267)) (lf 3375481))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 140754334449752) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1153030367264423972) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 1144016568994218042) (lf 11611021453) (lf 11611021453)) (node (lf 93696104703966975552176150) (lf 138000521257008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584816600607743361050) (lf 7010456380421731205134) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 972880879779774524) (lf 2056411) (lf 2056411))) (node (node (lf 1548449) (lf 119858310889516) (lf 1548449) (lf 1548449)) (node (lf 16980091053) (lf 1022435872735952918) (lf 16980091053) (lf 16980091053)) (node (lf 16040911047) (lf 1153006177068728342) (lf 16040911047) (lf 16040911047)) (lf 3162383)) (node (node (lf 8486322024707295297670) (lf 1144034160575987764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 1022420480646676518) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 1153009475872096282) (lf 16175177957) (lf 16175177957)) (lf 3440975))) (node (node (node (lf 188423) (lf 100064618266629) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587159) (lf 6493974566855176880140) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 1153024870511509552) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473615) (lf 16912449541) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322647) (lf 846753702403866636) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 6493992582353198022670) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 999907975236386886) (lf 2089087) (lf 2089087))) (node (node (lf 6375563287) (lf 9298140892434703007788) (lf 6375563287) (lf 6375563287)) (node (lf 140200551833775) (lf 1022425977399590938) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711983305) (lf 6789194535126662774806) (lf 16711983305) (lf 16711983305)) (lf 3162407)) (node (node (lf 1450153) (lf 9150503894947532996662) (lf 1450153) (lf 1450153)) (node (lf 51132458688581) (lf 972874283179769904) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735143) (lf 8191210137324945391642) (lf 8523735143) (lf 8523735143)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 95666571952174) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030849705) (lf 9298276018015710412876) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 7010591487311040937996) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 8191201146618365050936) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 139647037456462) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289750265880) (lf 738668410858405902) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248805025) (lf 1153022669206519822) (lf 17248805025) (lf 17248805025)) (lf 9445881521099734106302)) (node (node (lf 12013838499) (lf 138550143057966) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1022424878290599968) (lf 13758931139) (lf 13758931139)) (node (lf 909387) (lf 7305757412386998288406) (lf 909387) (lf 909387)) (lf 3424565)) (node (node (lf 26941055131685) (lf 9298077849736501100602) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 140754334187576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 7010591498306157215776) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506533))) (node (node (node (lf 13624254603) (lf 12214919222) (lf 13624254603) (lf 13624254603)) (node (lf 12282388643) (lf 9298140915524447191126) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 5682272792713718054926) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1693419988264353848) (lf 8191291218610912624696) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1269787) (lf 1144046255808168048) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 720658410395402262) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 1153035863346249742) (lf 1859779) (lf 1859779)) (lf 3416479)) (node (node (lf 56628540203047) (lf 15301640244) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1022418281489170468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 1153030366324899862) (lf 1859755) (lf 1859755)) (lf 3547567)) (node (node (lf 103915728511117) (lf 136353133035596) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 124807723843652) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 8191246169420499304480) (lf 958547) (lf 958547)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 131956025983066) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 1152999579327774732) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8191183122324250886182) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401546) (lf 1105998) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957911) (lf 639588119544446988) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868874) (lf 8191048001141289992206) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68726792364093) (lf 1153043563014766652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214813719) (lf 136350985551916) (lf 2214813719) (lf 2214813719)) (node (lf 4228341815) (lf 140754333909014) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 7010483406417541988374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326231)) (node (node (lf 3825541159) (lf 8043618185729653817398) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1022431475763118118) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 792718202986954778) (lf 16980484325) (lf 16980484325)) (lf 3211601))) (node (node (node (lf 1237127) (lf 918828887084204039) (lf 1237127) (lf 1237127)) (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 8191075021639542636556) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 882802290162434096) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 17046683655) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1022424876948422668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 8191102044336818536462) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 999913472794525776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228046863) (lf 11677368366) (lf 4228046863) (lf 4228046863)) (node (lf 139650796011694) (lf 1022435873004388378) (lf 139650796011694) (lf 139650796011694)) (node (lf 1117024664420122824) (lf 8191147084731138834454) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375405)) (node (node (lf 3959791659) (lf 9371972910223507357750) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 140752723509296) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 8191291202118238208026) (lf 8523735087) (lf 8523735087)) (lf 3473755))) (node (node (node (lf 1384593) (lf 1116988374160179246) (lf 1384593) (lf 1384593)) (node (lf 797232803100295312) (lf 1035947767908483150) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 8191183108030599725068) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 7969849224932702535736) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1117010364392734806) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 846754801915494414) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248690337) (lf 7231979438893234110478) (lf 17248690337) (lf 17248690337)) (lf 141304359002361)) (node (node (lf 1351717) (lf 9150548926545760272430) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 1022435873407041568) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 8191201127926667378710) (lf 614443) (lf 614443)) (lf 3424567)) (node (node (lf 33538393350181) (lf 8855401027962940342330) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 891816086956720188) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194289) (lf 828750298540867616) (lf 16175194289) (lf 16175194289)) (lf 3457383))) (node (node (node (lf 11476885643) (lf 981884783385329718) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 9372026971011221946454) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 6789077437138304417806) (lf 16711885015) (lf 16711885015)) (node (lf 17249018101) (lf 140749837140024) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 95669054717996) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 792716004433461270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604257418382426148) (lf 140747018567694) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178761)) (node (node (lf 88859811120685952419553286) (lf 16912449588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 882795693562429476) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1153035863883120662) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3260741)) (node (node (lf 6936768500368374268044) (lf 14630469710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226405969936) (lf 1022435875957178438) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 1153035864554209312) (lf 974899) (lf 974899)) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 126459138850916) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728709) (lf 7231799293808627335180) (lf 1728709) (lf 1728709)) (node (lf 2007157) (lf 7674701309857208188966) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 14630469637) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107859607) (lf 720652912837263372) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 6936696425724523053070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050138345532) (lf 8191291225207982391364) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214780943) (lf 7896125292435443646508) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 747682207182929946) (lf 8523341883) (lf 8523341883)) (node (lf 15504023721) (lf 720658409925640214) (lf 15504023721) (lf 15504023721)) (lf 3178785)) (node (node (lf 11342766245) (lf 117659958689846) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 140754334040102) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 828747000005984282) (lf 16980484269) (lf 16980484269)) (lf 3408215))) (node (node (node (lf 335879) (lf 981879285827190828) (lf 335879) (lf 335879)) (node (lf 62125695672361) (lf 1117004865827618892) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 7231862344203410636812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 936845485690978352) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 1035940073541779532) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 972854491970469900) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 792711605917188110) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953151) (lf 140752387293276) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10551960982613844508686) (lf 112161863598126) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 13624713411) (lf 1022408385615937568) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664419893416) (lf 7231952421693516349462) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3408175)) (node (node (lf 12550774955) (lf 117660227125306) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022420481854636088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 1153043560733065242) (lf 16175194287) (lf 16175194287)) (lf 3244381))) (node (node (node (lf 1138699) (lf 425991) (lf 1138699) (lf 1138699)) (node (lf 1080961229026295952) (lf 1144039658134208590) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191327264458147414166) (lf 1153024868095590412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 7674728341350577111096) (lf 16577781943) (lf 16577781943))) (node (node (lf 14362534022) (lf 1135026961925505114) (lf 14362534022) (lf 14362534022)) (node (lf 33539064487979) (lf 1022424877082640398) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752388227232) (lf 8191210130727875624974) (lf 140752388227232) (lf 140752388227232)) (lf 17249067249)) (node (node (lf 88255274414891845003001860) (lf 1144014369366392884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687883331) (lf 140748226584608) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056429) (lf 7969849206241004863510) (lf 2056429) (lf 2056429)) (lf 3309881)) (node (node (lf 59926403915789) (lf 9298140900131284402234) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 999902478013808700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347121) (lf 8191201133424225517600) (lf 141303419347121) (lf 141303419347121)) (lf 3391851))) (node (node (node (lf 9887652990688889487364) (lf 1135007170716205110) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 9298276025712291807322) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 7305586271203111387150) (lf 1794139) (lf 1794139)) (node (lf 16711884985) (lf 1153025970828460092) (lf 16711884985) (lf 16711884985))) (node (node (lf 119859250946186) (lf 9371765739143089799212) (lf 119859250946186) (lf 119859250946186)) (node (lf 1548349) (lf 846759199962005526) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 6789095455934860443670) (lf 16443547845) (lf 16443547845)) (lf 3293449)) (node (node (lf 100617059360931) (lf 1135019264605519924) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 972867686110003236) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 6493974574551758274586) (lf 7584194637) (lf 7584194637)) (lf 3211591)) (node (node (lf 8707709974640019669132) (lf 16643981390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 140754334302278) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 140748226527264) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506547)))) (node (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 105015105872015) (lf 139653278580836) (lf 105015105872015) (lf 105015105872015)) (node (lf 2007237) (lf 1153003977374351372) (lf 2007237) (lf 2007237)) (node (lf 8389566565) (lf 7010591507102250238000) (lf 8389566565) (lf 8389566565))) (node (node (lf 95667109314694) (lf 15301927012) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642841239) (lf 747674510601535500) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938767) (lf 7969714093854136991758) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131196) (lf 936857580318883910) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6375612431) (lf 1080958476085739564) (lf 6375612431) (lf 6375612431)) (node (lf 8523341871) (lf 1022420479841370138) (lf 8523341871) (lf 8523341871)) (node (lf 16711999657) (lf 7010501420816051503126) (lf 16711999657) (lf 16711999657)) (lf 3178789)) (node (node (lf 11879653541) (lf 131953610063926) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 882802290632196144) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 846761398515499034) (lf 7584211047) (lf 7584211047)) (lf 3178841))) (node (node (node (lf 598033) (lf 11677319173) (lf 598033) (lf 598033)) (node (lf 11216124826914660876304) (lf 9298140910026889052236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748119) (lf 7231916387398939181068) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 1153043562209460272) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 125353386082382) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 675618016075104270) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248805081) (lf 7305739393590442262542) (lf 17248805081) (lf 17248805081)) (lf 140204310388927)) (node (node (lf 1319057) (lf 125356003328046) (lf 1319057) (lf 1319057)) (node (lf 55530505183301) (lf 1022418281220735008) (lf 55530505183301) (lf 55530505183301)) (node (lf 1007725) (lf 828744800982728726) (lf 1007725) (lf 1007725)) (lf 3244337)) (node (node (lf 11745452171) (lf 131953878499386) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1022435875017654328) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788341934) (lf 7010555469509138186272) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3375461))) (node (node (node (lf 5033271307) (lf 131950455947316) (lf 5033271307) (lf 5033271307)) (node (lf 3959857203) (lf 1144046255204073550) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8191291194421656813580) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 7969885253729721565240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972893719) (lf 1080990363466727526) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 999877189246369806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811075) (lf 8191246159524894654478) (lf 811075) (lf 811075)) (lf 17249018097)) (node (node (lf 125355601207458) (lf 13690830900) (lf 125355601207458) (lf 125355601207458)) (node (lf 127008023060679) (lf 1022408385884373028) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 7674728322658879438870) (lf 2056431) (lf 2056431)) (lf 3473723)) (node (node (lf 103915728511147) (lf 119860458373196) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434573) (lf 972881979761164350) (lf 62127843434573) (lf 62127843434573)) (node (lf 16174948529) (lf 8191210140623480274976) (lf 16174948529) (lf 16174948529)) (lf 3539307))) (node (node (node (lf 9887797121270329483268) (lf 12483354682) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638441930775) (lf 137998239555598) (lf 34638441930775) (lf 34638441930775)) (node (lf 50033349713947) (lf 1153003977508569102) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 8191246184813662093372) (lf 1007707) (lf 1007707))) (node (node (lf 1269901) (lf 9371783753541599313964) (lf 1269901) (lf 1269901)) (node (lf 68723570810925) (lf 891795196235792406) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 7305604289999667413014) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 139646433083444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 792724800526483494) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 7231844337501482516506) (lf 7315693613) (lf 7315693613)) (lf 3375437)) (node (node (lf 34637904994343) (lf 125358687682646) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823225868432) (lf 1022439175163199568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007251) (lf 1153018272636338212) (lf 2007251) (lf 2007251)) (lf 3408249))))) (node (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169870) (lf 139652339056726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 124809468690524) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 1153035864822644772) (lf 2023603) (lf 2023603))) (node (node (lf 13758505101) (lf 13690830853) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730988573316399126) (lf 138001326563388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 7231817309306648477710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 8191327249606954909756) (lf 2056379) (lf 2056379))) (node (node (lf 12684894349) (lf 125355869110316) (lf 12684894349) (lf 12684894349)) (node (lf 138551150198956) (lf 999881587292880918) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040911015) (lf 6493974572352735019030) (lf 16040911015) (lf 16040911015)) (lf 3211535)) (node (node (lf 1384489) (lf 1080990361923141684) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 1022421580158320678) (lf 1712329) (lf 1712329)) (node (lf 16980517101) (lf 6789194537325686030362) (lf 16980517101) (lf 16980517101)) (lf 3457359))) (node (node (node (lf 319495) (lf 11543085061) (lf 319495) (lf 319495)) (node (lf 8781442908838841073806) (lf 136355548954736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 6789122472035066576908) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 8191210149419573297200) (lf 2040053) (lf 2040053))) (node (node (lf 5435957263) (lf 16912449543) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 1022420478901846028) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604059) (lf 1153011674090078222) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544902529118) (lf 1153043563685855302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228079631) (lf 8855464070661142249516) (lf 4228079631) (lf 4228079631)) (node (lf 105015844192430) (lf 936833391532834842) (lf 105015844192430) (lf 105015844192430)) (node (lf 16711983273) (lf 7010555464011580047382) (lf 16711983273) (lf 16711983273)) (lf 3211559)) (node (node (lf 1515689) (lf 9150548930943806783542) (lf 1515689) (lf 1515689)) (node (lf 51132727140421) (lf 1022435874480783408) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 1153025968546758682) (lf 7449927759) (lf 7449927759)) (lf 3359067))) (node (node (node (lf 1187975) (lf 963865986829303854) (lf 1187975) (lf 1187975)) (node (lf 132503030849681) (lf 1080981565829988430) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441649815) (lf 7231952416195958210572) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1153024871048380472) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 981902375571374166) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297257) (lf 792711606386950158) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248755921) (lf 846754801445732366) (lf 17248755921) (lf 17248755921)) (lf 9445881521099733975230)) (node (node (lf 11476983971) (lf 139649654702126) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1022425977802244128) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 7674692293861860409366) (lf 909355) (lf 909355)) (lf 3473717)) (node (node (lf 26941055131661) (lf 981886979388588090) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 855787289937690684) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792661942320) (lf 7305739403486046912544) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3359079))) (node (node (node (lf 10403045515) (lf 918834388602028086) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 9371927891819419615318) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 5903633721598635327502) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1693419988130136120) (lf 1153035866164822072) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 6107127827) (lf 1135043454599921784) (lf 6107127827) (lf 6107127827)) (node (lf 105015911276699) (lf 1022405086409916438) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 8191327224318187470862) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 15435874356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575462789254) (lf 846766896543399972) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056395) (lf 7969930271034297679894) (lf 2056395) (lf 2056395)) (lf 3178821)) (node (node (lf 130304812916909) (lf 138552156323916) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 1022439174357893188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1153030366995988512) (lf 958515) (lf 958515)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 136354072559706) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569923) (lf 6493929530858903093260) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1153022670817132582) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 14362001413) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 675616916563476492) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868826) (lf 1153006176531857422) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050675347548) (lf 1153030369009254462) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813711) (lf 138550008840236) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705591) (lf 720660609418657818) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175128805) (lf 7231844335302459260950) (lf 16175128805) (lf 16175128805)) (lf 3408159)) (node (node (lf 3288670245) (lf 9150422830154240180278) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 972868785621631014) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 1153018271965249562) (lf 15906676941) (lf 15906676941)) (lf 3244369))) (node (node (node (lf 1368199) (lf 918828891043889196) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 8191237171017337569328) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 891789698677653516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604047) (lf 1153012773601722382) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 140751447752784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375530511) (lf 1026916379263402030) (lf 6375530511) (lf 6375530511)) (node (lf 1597507) (lf 738678306463055904) (lf 1597507) (lf 1597507)) (node (lf 1117024664420122792) (lf 1153018271696814102) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440941)) (node (node (lf 3959808043) (lf 9298276005921082507318) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 140749300523056) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1153035864151556122) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 1646737) (lf 1135002772669693998) (lf 1646737) (lf 1646737)) (node (lf 1080961229026328744) (lf 1080983764853276750) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068439) (lf 1153022669072302092) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 855785090444673080) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838921751) (lf 1135024762902249558) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 1022420479036063758) (lf 136351858475176) (lf 136351858475176)) (node (lf 140752388292816) (lf 7305766415188206534670) (lf 140752388292816) (lf 140752388292816)) (lf 17249067261)) (node (node (lf 55528894308389) (lf 9298122879135705120814) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649893058) (lf 124805307924512) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 109412288176133264657432618) (lf 1153024868766679062) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473719)) (node (node (lf 26941055082509) (lf 9150548933142830039098) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 936852083230507068) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507191877809) (lf 8191183119025716002848) (lf 132507191877809) (lf 132507191877809)) (lf 3506535))) (node (node (node (lf 13624369291) (lf 1026920779659116598) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834789) (lf 9372081014206750490710) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885015) (lf 6936651389728249266190) (lf 16711885015) (lf 16711885015)) (node (lf 17249018073) (lf 1153043562746331192) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698111115) (lf 11543150636) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1022413882503069718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 1153043559927758862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 17046683700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 1022424878559035428) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 999881586957320214) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 8707709976289488486564) (lf 15301640270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432137) (lf 999907975571947590) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 972865486616985632) (lf 811091) (lf 811091)) (lf 3391859)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 131956697071716) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 7674521151578461880332) (lf 16443449541) (lf 16443449541)) (node (lf 8389599349) (lf 1153025969352065062) (lf 8389599349) (lf 8389599349))) (node (node (lf 783705509597364358) (lf 14630469639) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 1022405085738827788) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 7010483402019495477262) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1153035866970128452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228128791) (lf 8043699245025388494892) (lf 4228128791) (lf 4228128791)) (node (lf 4228309039) (lf 792718203456716826) (lf 4228309039) (lf 4228309039)) (node (lf 16712081639) (lf 8191075027137100775446) (lf 16712081639) (lf 16712081639)) (lf 3211553)) (node (node (lf 11879653543) (lf 119858981978166) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 828759095103651888) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 8191183115727181119514) (lf 15906480301) (lf 15906480301)) (lf 3424599))) (node (node (node (lf 204805) (lf 1080958477629521964) (lf 204805) (lf 204805)) (node (lf 62125695672337) (lf 1144026463994495052) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 1153011673955860492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 1153035865627951152) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 1144026464598868044) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813353) (lf 1022435872064864268) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612375) (lf 8191147080333092323342) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887647)) (node (node (lf 10551960982613441822734) (lf 11677581358) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13624729795) (lf 792721501991600160) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664285675688) (lf 7305739397988488773654) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3457327)) (node (node (lf 11611234443) (lf 119859250413626) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 855785090914435128) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 6493992592248802672672) (lf 17114718439) (lf 17114718439)) (lf 3277149))) (node (node (node (lf 1006739467) (lf 1105972) (lf 1006739467) (lf 1006739467)) (node (lf 1080961228892078224) (lf 1080990361923141710) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571222) (lf 8191210129628363997196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 882806688208945208) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959222406) (lf 1080989263955099748) (lf 117659959222406) (lf 117659959222406)) (node (lf 94905178124558541550665770) (lf 1022431474152505358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140751985574048) (lf 1153025967741452302) (lf 140751985574048) (lf 140751985574048)) (lf 141304224751857)) (node (node (lf 125905692565667) (lf 12482723892) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 140752723378208) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 855766398747000854) (lf 1941707) (lf 1941707)) (lf 3359035)) (node (node (lf 90673421238059478307651620) (lf 9372026955618059157562) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644899552838074382) (lf 1022439173821022268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 1153024869437767712) (lf 132507057660081) (lf 132507057660081)) (lf 3441003))) (node (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363716799950966136882) (lf 9372081016405773746266) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52233044189211) (lf 7674521152677973508110) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445854497302812229816) (lf 8191237177614407335996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319067) (lf 102266124582956) (lf 1319067) (lf 1319067)) (node (lf 33539064504365) (lf 1022420479572934678) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 6936669408524805292054) (lf 16443547813) (lf 16443547813)) (lf 3326217)) (node (node (lf 127005338427555) (lf 119852807864372) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1022435873675477028) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 6789122479731647971354) (lf 7584194605) (lf 7584194605)) (lf 3227975)) (node (node (lf 8707709976289488437388) (lf 16912449614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579089) (lf 1022435876628267088) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 1153043561135718432) (lf 2023669) (lf 2023669)) (lf 3539315)))) (node (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 131403384938639) (lf 131956831289446) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915823812) (lf 6493947545257412608012) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389566517) (lf 8191183127821809025072) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 792710506875322380) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 720654011879129102) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975676) (lf 8191291226307494019142) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6375858209) (lf 1135001672419491884) (lf 6375858209) (lf 6375858209)) (node (lf 105015911309487) (lf 855768598240018458) (lf 105015911309487) (lf 105015911309487)) (node (lf 16712081637) (lf 8191093041535610290198) (lf 16712081637) (lf 16712081637)) (lf 3195173)) (node (node (lf 12416524453) (lf 136351656640566) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 891809489886953520) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523751535) (lf 1153024869035114522) (lf 8523751535) (lf 8523751535)) (lf 3211609))) (node (node (node (lf 335897) (lf 11677319175) (lf 335897) (lf 335897)) (node (lf 97318524526761) (lf 9371927886321861476428) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 7674638245168773726220) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7305757431078695960632) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 126452897726542) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 693632414584619022) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967054497) (lf 7674674275065304383502) (lf 14967054497) (lf 14967054497)) (lf 140204310257855)) (node (node (lf 2617548835) (lf 126455514972206) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 846764697520144416) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893003) (lf 8191183113528157863958) (lf 893003) (lf 893003)) (lf 3260721)) (node (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 124806918537272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385)) (lf 3391845))) (node (node (node (lf 1812062219) (lf 138547525812276) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 1135043453861691470) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 1153035863212032012) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583224) (lf 8191246182614638837816) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825475609) (lf 1117019160485757030) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 140752723230734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811043) (lf 1153030365788028942) (lf 811043) (lf 811043)) (lf 1157564759124410608)) (node (node (lf 125355869642914) (lf 639028) (lf 125355869642914) (lf 125355869642914)) (node (lf 127008023044291) (lf 792723701014855716) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 882787996511272982) (lf 1958091) (lf 1958091)) (lf 3506491)) (node (node (lf 103915460059301) (lf 125358016593996) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523155985) (lf 140754334236734) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107209818288) (lf 1153025968949411872) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3285391))) (node (node (node (lf 11610988683) (lf 102263641718842) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 137998776426518) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961290) (lf 5903651735997144842254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 1153030368875036732) (lf 1007675) (lf 1007675))) (node (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 12685107373) (lf 1022425977131155478) (lf 12685107373) (lf 12685107373)) (node (lf 13208400242012121219142) (lf 7674539171474529533974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 1080981565829988404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 1022413883576811558) (lf 1646791) (lf 1646791)) (node (lf 8389501005) (lf 7674566195271317061658) (lf 8389501005) (lf 8389501005)) (lf 3457357)) (node (node (lf 26941189316623) (lf 126458199326806) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 140754334384208) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 7010591500505180471332) (lf 2007219) (lf 2007219)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p29388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x299453b8a61093a29ba7a8c7cd0eb910c631f84311ea213fa801c78d1fe7201c37d4a6594ca127c7f94a6594ca12a452850018186014a55dc51f15753ffe062805295772aec5ec8fff12ca0be450d4fff8d0e26e27fec08503e52aee55d86010bf211cc33b4c098f9a1d1a55dc6750a52069c28f8abb18111bce02286f30f4530262ae85df0c1215a434385f9083e0c1c08481f102ba005c007834f07ee014a55dc1090a3e17745ff856715760f0c6044ff79fee1bc27fdc37701c211a41f68ff98f423fde3fc878e9feb092c0294c0993be0eb460447218ff21c827f9c4a314913fc62c089069fdf06b417d82da9fdb090c7f5c5b504513b063408ec09fbf0b6c7ef84869fd3103419c83609fcf03541594fe5836e06cc00c4fe386720ccc20f4ed185fe3b427f0c2671edd3e0634185bb1f013f7e3b087650f613f76341864d0b6e1b127e2c6431f891df6342877c9fb71a043be4fab9f561b123cbc8010f2d3f66204848c8f0716841ee854f0f060f4a7ebc7bb0f113f562cf849f0c763dea7e9c0c700a53f463b287609e931d3c3e6c7e90f99205e33f830f1e911d5e33f8261061a0b5a354c8170eae19ec35485ed05ad116e1ec845a9f9f3bc44044fcd8b8608bc1124f5389b63d4a7e5c6390b4a1a9a7e4c17b044d3f1e05c80989f8b033c1434fc386ae13fa7e0c5ff04ce107c7dfc34500313ef60d182d09f770e0c0294fb9872e10242494fb78d0e3aec1788ebd04ce3dc2776c6870d3e1a842ff8eec9f6b1bcc0224ebb8d0e15ac0df81c11d753ece0d085348fab024c67747838faa20343c147558f721d527d8c40108653e662358f989f5f1a1c19186c89f5b167c3754fab8c0e0baa7d4c59f0d4d1f663ec854e9f4f16cc3614fa58c9e1b0a7d1c3571d4d202e343880b091d3e8634380f10922123c2b5880b8c220bca372c6e510153e7e1ee85c49ebb19f41c7857f1eb93e760dd856c9f371a1c0dd83230b761b2c30382f29ed30d341df46eb8cfa3e243758f689f0f3e1c3cb4f99880e115a7cbc68703760c8c2dd82eb0c0e1b2a3d3c5970f4d3e560da82ff0f4f022c0f946eb8f4e1a9c37585e110121a3a7c9c8190f4d3da633e8483090215147b446ad8cf61ab27c8c62b0d3d3e3e2d586ac9dd71a1c7754f8d8b661b227c5c63d0d553e2633c881710361bac37288090f52120c240853f0bca1a3a129c40b0031093e129804d049d116e11785c488ab116c30284549f0f200440e4f858cf618e42d286a88a07136c2814f8388d613427c0c3230d893dfe19286c49efb138c273817e9ef73b2c35347d38dd61f4c2a747af8a9e202440c87d28dcf1b9c3d74f798afe125c7bbc4a30cf63dd434788090dd61e9c40b8ee49eeb128c1c885ab0cf617842f286a71dde11fa7b9c80d0f513dc61ce839b00313dbe1cc839500313db63538eef9dde1ea27b5cf5510393da62f586a69ecf139427380189ecb18ec25486a68eff1fa43bf4f638b261a827b0c80b101a1f8a7afcec30fc13d7640d86e50f52205c3758809092e1a3c2f2847e9eb7167c7acc67b0d513d5e27085911e3d1ce67a188168dd31ba439c4f5590021f2a764cec90a9d3d4e1ab85029ea31f343f487989e9f07d405f82549e9b153c3d687e90fb13d2e04581f49e93098416b41fb8a8215342e281fb07a93d1e0d7826105bd1a9e33d86a68efb18ac34d43b588fe0ed43d388190ef93d163d38f439032202239bc7e90e6d1d4e33d81af0626082435787370fd2207a162c2c5008a1d4c379c7df0de53d0619983629e7f06540a0815c9e7b0a441644f3b805e065c107817c9e73201c38b4f37881a123a79ac0d30cae035275cc6551d713cce1bd83fc9e63181c30884528883131426185de887310e422086129e5f138c285856c9e5b05040ad4f2380623c8a795c2fb0eb13ca601781b1036605fa793c4e109ca0d3a792c197032a07ba791c33706c13c8675b836706f20dec1df4f1f8d0e06d42b64f1383623c4a78ec02f0332014a78dc3270b760ca278cc48b0ad93c5e0d885971e2b0e5c2b64f138b72089a788c03106fe014a787c4e30d0619343094f0d870e19c42ec85348e3f201c38f4f0b832a00bc0a081809e13083c783c02f032e060a3b9c8050ee53c161f780529e0719e4780848305b21e9c2f386eb10121a5a780c6790eae1d7c37586e710121ebc24084830bca14fc34b4eff8622024c09a4efd8d021634314869c9df719ec31e831b0d5d3be61c380529def3bd434b88090dd61d5c3f682d70a9617d277ac53b0a8217d416b8ef38fe220043ad4ef190321d5a777c6e510353b5e26c86210afa3b5a776c55905d53bae17682ef0bfe15643514ee98cae184a773c685072e124a772c67b0b560e4435385eb08fd3b8e07582de9dc313841a684fa9db7187c2c082fd0d213b5633d8ee08eb319ec76d86eb10123b543ac86e510363b8635586ad0bc214e43484ed585b2179c76a4edf90363b7640687589db719ec3ab881705b217b43554ed984ba0b5a76bc15109dd3b5616d85410d213b4e1c185349da306d41774ecf84c60cb2766c67b0b5a06ac3548ecb8a9e206c764c80d0fa93b1e30b857f0d213b1633e80eb05b53b0e40c88169d8318ac3514ebf8dce208275ec4930c220bc275dc493081e006275cc4e30b7205ec2864eb7866e0da2297c6510d9514b629680510a5d) (ReplayFast.packedGroup 6 0x3f523c1c38d0f0507ee2d781fa876b19f41da4ee38cf23bda76cc02b20813afe6878fe68a7b14f477a4ebd81623fea43bc63f1f8520663418faa8ea716b43a9480d80623c82403c6871d7920162518ee4900319fc77147ff89b63afa3fcc68520451fde3418f428feb1a0c7bf47f38cfe3b623f6c4db10ed1fa60d190008fcf19fc7f747df8b2e3d2a3ebc30b1e8d1f1e33d8f8a85b719fc16d44eb89b213aa27fc4db09fd054e00e815282ab00740aa4341803e0d0219fc01f067d0d0e00f834280f3006c03c407b803601ea03ac01b00e901de00d807680fb006c03e40d1804a034204ac023012905a6013816882d7009c0b54167804e059a0b7c02702dd05b6013816c86b700a41ad435980520d62355c67b0d55140626d85008f7f20343df47bb90321f5a3c8c8190f8d1db63ef876c8dff1f7c37f473f8fbe1cfa3bbc7df0f211dae3fc876a8e531fe439447658ff21dda3a8c7650ea11d263b287488e671d9439947138eca1c4a3cdc7bb0f351e063dd87808e231eec38847d98fd21f623e0c7e90fcd1ee640087fe8e8b20043a2477190021f023b1c7630ee11e963b187a48f271d8c3c9477b8ec61dea3a0c7b90e811cae3dc872a8e471ee439147b3900e1eca3b4c8070ed11b8640286e08e4b201439245f58fee17d23eec7f50be91f6e3f985f48faf1fb42fa454f8fba153a37bc7db0a9d1bd63eb854e808b1bdc02246ef8dea0112376c6ef00891b8e376804480171b8c005504b829a13ba3b0c7610eca412641186aea08f129c18a80eb05b217cc33d82db0a9a17b42a386af208b206c3d4c80d0f52121a7c7c67b1f1d0b5e33f82d685bf19fc16f42d98cfe0b6216ec67f05b91a3e33c868e8d2f19e434b46958cf21a52763c6791d8d1abe33d86ae890719f424144878cfa121a23fc67d08fd120633e8480890b19f424244ed89b213b2277c4d909dd40d60189034a06700ac81950198d0640625e2c68317893f1e0158fc69f2b165c7ca44318d0210c27f4c0311fd13b463438ed09fdb06c47f64f8d8d063e327d3c6831f4d3ebe2dd8fae9f4b1a0c7d24f35805a3cd27c8c6811f213d060188f409ec71a047b14f658b563d9279bc6851e6d3cb60ca8f2c9e1b069c786417d805e05f20bfc02f02fd06060178180830b00bc0c2436580620d921b4c03106d10d8e018836286c300c41b0436780620d9a75bc0311d6d1b1e34186c68d8b1a0c36246c98d061b22361c6830d851b2e34186ca8a5f1a0c2974183805e060a248c6850921123e342848e85e71a1c17944958d0a1252246c6850919124e34284929fb31a147ec469f8d021a7a0a5c4e702950276015809c8a1b138c28640d5805a035206bc02d01ad026e015809a812f00ac04b409980560262069c02d01a50bae34382ea85db1a1c17642ef8d0e0bba178c68705e13b6e33c8eda89f7138427d46a38d021a8a350c6810d411a76340869c8d371a0434d5037805640da817c679205d29de33c8a769f731a147dc4f7d805e3df261bc1d1039a30da370c6e10015410e0678a00a083025c034903f80d615b281eca29128a08c4487503b86ca139419c8612a07315942b180711ecd3afe2d285008f1319ec2d583d50d5e3afc3c45037817640ca81ac33706c540ce0358098a06300ac0178226a05f19f433f89d4a05b12b4524502b8afa05440eb4a778cfa19ec53b50298062115270bccd703fe385a813c6490c4e11b433b5025836a0bfc07c81f2a047189c2048612858f0b1c029502194460d5c5024d7d8092003c0ae4d0f805a00bc1594c999932343c0908d7ca03f3b0c3de501d89b616a432081650a011aa633c86a8a03718742bc86918cf21a4280cc6451789405e3228f808e631fa439846938cf21a4a76cc1af1db13d0e1908bc48d531a447a186a88f0f1fa43c35015893e1a9a21dc43b0c2540461348612a01f19fc0d7830b05ad1f0e13a87478f861fa43a3472f83ae1f04400872e9fef15842ef47f190020ffc3f84ef39de617d2602c15116d12fd6808804497bf0114808807c978b16cc36247cb8f9620043c24b9588da114a5acc7e90f852aee18d898890ef169427f46f18ff21bc402243eb87d615a67fb8044886314a4295855d0ad2177c55d843120022d6443b8052961b1f04400880e90ef02e41238ae10d061a1c08d832b17bd1c2605c80528c131e742fcc8050e1110c628b84d9005600c421886750bf221dc30447ef901a1fbc2fa487797fe2fd41e68ae08c13182401680310c02116445c8c0508562fd22fcc02d161910c6017802d0d0a1a0c30586010bf219dc1578431161a21dc13f8bc490ef00bc5ca443188ba21dc436887110d21694251846f10d610041ab84309077090c41545698a5614a42ee883b201e15a40295013a02623dc17c88eea0270bec17e89568ad330145d886090c0215a42ae802d005600bc0188b0d15c22e541138bf508b207fc2158846a01f14a441d85170cb2011c04f80c5201e2d62808cff30ddd403e60280e10c1217e420f8f4117ea0dc423487a18f421fe479cc719027520ee1fd86750bba14ac029855d005615a40178227005a180430582af178a2ec45868ae1172a09fc0ff883a8df73ce437d500d94620c4c4a2474d90021d32805c3fb0bbd4026310900790021fc63f885f4a00b0fec0294a6f8ff21e82382c8050e092996194822494c3)) (q (ReplayFast.packedGroup 6 0x47f625b86caa3f70dec1b350878b42136c84351f990221f042e051f7881a114a80ac63b202947d637286909e731bc479c51f38c96448a8f8c59103e547be13884eca2471a1c89151ed903a1ee432e51eb9fa2208c7ac4ee18c5a3b828f4c4b11e6d479e8e084eca3cb067412650bb896242ea8f1c0ab047201d47f9873aa3c3470432e51df9eb2151c16b51dd84c60baa3edc5b31f491f163ec87da8f0313ac1d887810f89476e25986c2a3b306840b051d784b61eea8eac383069d474e1ab8f650952207c3c383d28c2b179c2f085e50c2a1d343cb828308660ad422e8676a3a306b416b51cf845e170a772c38f1dc947363678fdaa39705040be51c98b3e18c48e3d1b11eb142f630891ad217a0bc28ddd1bb103d47163df87e2a2bb457440e51c389da197c8e0c7bf0ff946fe7618f588fd71ccc3f551bd8b1e0efc1e280c10a4e149402951bb8f82170a8dccec30d4d46de30f82f90d2146d619d904aa36703c47dc51b19ebe17023a8d01d02ca1f443a88286a35f14ac02950f38b7208921e3c53121e614da1e0c3c70aae0f028d6c267037e0bc28d5c00300ed46a627883bb069d14162828362a34f15642b583c2a34b010c01f803b23471e8423151a18b0a14ca8cfc37f0a120d8a386c77b0e19467601480251ac5466e2db86caa31b463438e5199867e465e3b18702801300240b35195834a09528c9c37f06cd46461cb8fd8a31f15442af83c2882f014412a42b18aae15ac0f742a98562181c15444118822105c309518d8e4a05a28b0c0b522c1462e0e18158a31305140ae518789f214da8c2c44701a9460e13d816aa3030a641468612a2ff054c391c7230e0145f639086fd00e945ee27c815ca2f300f402181ff00ae05a403c8ff30e4d45de2268360a2eb1c9438e517384fe04fc0b5517180c202d404c516f8c1e180c157516d8bd217c48b5cf5922d33b7c16b5167833a05728b2c6870d02458e809896d121e0bdc4e0516180c202328afc40d08ad45763dc865ea2b714e47ac51598f761fea8abcb0d09d545562f682d68ad306242b451538c723e147b587eca2a3181c30884569def0de477b514f8f7220728a6c68704c63ba289dc2632275452e05b809aa29316b435751478242325a8a2c74504ed450e13182aca2830c8c0dd8f810c0e0bca89fc2630642449c894513d85da0bbc30385610d8944ee18f913983760bca304c60908c944de31886aaa26b20843e3481986462062899d00300f144c612d8282a25f06ac874512d836a0bfc175512b819e0a0a894c65106421b12893c56105e5449618a89bca247098c30951198f621b9c7e88821223144860d482f0a23f0e2429b511d82a2188427647c786361f1a88dc54d05bd446618a86ad0d56151c2f682dea2270c7488951178bda1aba88ac2f90fe5444e2d686ac8feb19442dd87f4a22318cc803510f862206bc400510d836207ca885c1b104514426054807ca20f04dc10480b106de062c11e80d920e1441607582dca207054413a49278af2160449351018b760c8c36550ff833a095287ec3910b5e0f5a2fac7510be9153e049838d04121ba42a750fb8d1e1ce435550f989c6194c30950f18c3e160487850f78c8a1b1a87ac061003143ce323850ca1df096c30f90eea0cf15fc8334f498c82059480e8f49050143c617e8696a1df136c320900693af0c344eb4f218b5e3c82876c1c105dd43ae0d682fb0ead43a604985af040d439e3dd8808a1cb08bc7ca50e38bde1f62870c2611f89437e2b581f29f63033c3218fb0a1bb0e4404985af07a9436e13082d8903316ec0dd8818a1b3153424350d79e8a120a86ac345083d41de17f9076a1a7164427d50d181e23eda867c397216543360d6825d05b9432e2ca90c9860a1a8a863c2f103760cb2862c59701160f1a2b4c56907d1430e40d86e50d1d43062bc861d0d1d3bae1818eeaa17f01a404e50bd8382094a85dc397091942e62129006a16f3f642ab877ca16b19342db86c2a167165c04583c2a0b30e3c0759058a1630e5c2c7834d20c612ec1df50af88ba1972856c409083d42ae39c8690a15305140ac50a784ba429617c90a0a1470ccc1b050a18d223f3c16c47dd8f361f7284fc5b70c9a14340cd8536a13b04f426b509b86764266203841ea12f04346ad5095869e107a849cded1bce0f346515091833605f2847c8130d1d42367b9847ea1170cfc3b18044a1131864275508790ee1974842c7910ff5420e3f7881aa1031b9c3ee507f80ce025a83ec6231fcd41ee0d38530a0f3186432f5077836a0bc283ac1a3059141ce1c884010f921f3c7b98fd70f36121c1eb8121086d41c63a086eea0df06ec175506da0ce120a3b0c3150ec2411a835c25d05b141a6033809c84771bbc3a0823aa0cf3d1434b5065831a1ffa831c40920c30d3420f505f869a101c235862d083d3da62c78f68a0bb019c7e3505b80ce026282cc1ad1de9415e2dd86450d8541562dd8fa4a0a7097416f50518af213aa827c57f0d1d41362c68fdaa083185c811c57f092e3f7c7a2868e9ff702ec04d4fef8f0e1eb27f3c5930d353f7e2008497071e11fa7eacca3022e31f27e1c1a50a613eae1c8847e9f170e3c2414f7f896210342464f4b835e0b7a7a3c1a50a693d0e05c809a9e4306ac3ec4ef786660d92162c0df05892f7e00d8bde9deb19fc7ef4ee58cf6) (ReplayFast.packedGroup 6 0x492a8ddc59f0ae246ec81d5307a252158496d53058da6191436253038b7205ec7e653018b6a06c4121858b044a3cfc0f752ff836a477297ec1b10b1615b277ac4a701d61ab435585470a8a17ac77a52fba5263ae297cc6910e721f1a97bcedb0e72444a97ac62125d104d62d684af012604d435750bb881a42ea979c26305e1459e2cb90ed22ce07ca836c38f092e41b28e0c57d0c424ba48e0911ca5e3453c81d52ef85fa06ac1188edb20561cce3998814a15742ac7ac500587f24012976c5730c3e18c481d881f103a206c5ac87b90dca13b432f82710d214bae8db8fcf2229474612e82f723a14ba615c92e78c6e197a2a7c5af0a9d46be29491ae9f8318447e050c38ae6430a96cc57325b11db61ba876ca4eb02b493a526b86da49aa907c4e3241d421e31f9086a0e7129483947838aea1e0a1dac38f076947ae31e91eaa54b18c495251d38b56474a3a8c6410ea145b62a1916c8ec3129c3b052df8b6e4b7a8dcc59f23713ffe0168ffea4bb02e492e529783424a5a8bdc1a122f546a61c391a8a30f06848c35233870648ca94ac19b25294b962b89088a4a3154c928450586fe141243bc5a710ed45de1bd9176a0cb18e483249278ae6249a831c62d20c51ffe31c87fe8fdb18e43f647d78cfe1f5a3fbc6510fed41f636c907ca5c71b6c11551cb832a472a56fc02315bd466e326919aa5c3164c760503586f640d2218c55508613d061bc8f40a3d70c3c8f58816a5bf193490952dd822a046466152db86424772861d0c323714b6685591b8a5af090c88650dd894a437296ac3050d411b4632286d0a5a7128c24152d18a7215048b552cf8caa1432966c1a50a6d0a063f7874b05014b2e1bb80b30dc54b262c986a2a52f0e0c94b52c785320b3432480d6a32f105420e86128683009406e86f08077010c01d807d232e0d0281fc1bd043e40fa962c0bb20b5001600f876b0de2001419f46fb8df604ea961c6ff0f6d427e84f852ca58315442b081ee8e7f1cfc38d52bf8176025a77cc1a51df101b6037806d0ad94af600b815a8edb1db419f46d18da23e9a95dd0771e3e4ae60768f6694cf02e476c43b1871a0ec2529c37b06c5292e5298a4b094a299a529c4ab0942294a115c5871fb5088e11585610445081e2d18206a56f136c2ce87d2a443163491052b58ab21a8a959c8230d594ac6673842b19b94abe0ab814aa553098c8374135a55204d2956c0b720b54aae20684b709194aa63888820a54f15cc8db52a58c2e4812951c1b700e13a8e6738ea9079a3a8a950c44d01a949d693783cb24e94a7e14880d2a53b3fcc946529180ae4a4294dc52d1dc3163c7705291814201da1acc3cb06b1059e09f8166a3330ea48cc9290a5330fdc1a741f7817602620f6c1ed0ab207da386c0d10e1a0d6a94bc4f90a651db63b684628eeb0d6c3ba8342a52b14240c0529386fe0d82948c0ad075201da947c3ad00ed4a3602c8076a4eb1e3c3c687651fe649d41acc36f06b14a2e0d38052a51310242495287852a4a160cc82c8a50702dc04c527f86e649de93b927e854b0a741528612a0331b4480c528186fa0d8293fc71702750a4e1d3833e85130a4c1448612a4fb068478852779fe61da493b527b8ca21b1a93cc409091d49de1d7833f24eb001c03b5273828a09a2938c00d00a549be1b783cb07cd49b61d78076a4d700a4198908aa4d3069c299523389f20d3a90dc195243544ce2c5923287d30dcc05383a900ae44cc1f447758ed21dd2106c20d042e15b2933c37f0a1240d28c3c383230d13de27b8f3e8eab110c06a42c38dde1d54161526588920352931c015012d49860c4813f02a9497e2c483c4a1470de48514ef9818e3be292ec21102fe004c04b4fb5803e0dd47da525b80ce3d9a928c56524a14966016802f22dd495e55d89c3061a268a55dc31515752b5e0518ad6a4a307d492881f2a19316542fd90c8a49b176c29640b5816a493292ac0a924a7016403a525189c2139c8b3524f815202c4559524d80c2025a918c37d2461492e3ec875d05b9492602682d0a48f014416852458ae24722921c1a705a1490627084e7244d48fe014802515fd48f6301860d09c613941b18458a4770e2429952398a9a121291bc4e109ce485a91ac1a103e148ce12585de9e4f4864793523189c6139421f8364a45f124c507522d90363b7416c5071a0e208e2915cf3f044948a639286e2a44f067c0ae5225834e0b22031c0631ecd488e3d88fd105b1488631486a2a43f03bc00c503b8b3e18c47ac460985920b4413d86590c12034256fc02515be31f2379c6f308c52b7e014802719be32bc2848ade95c305241344adf804e32bc0148cdf005a2b8456f80d3054e0a7c14a903b0896409c90f503b804e32bc0148cdf2076189c90fc62d0336487a81dc02919be2b841bf903aa43f0dfc299521d888e035a3b6c76d0f45112e22584510c25486e0a08158a43318ac7f3492f8c3e187449752178342057290ac267037e0baa909d0910a1948460d084faa1db165c0fa40f381e643b2907c6470cda184a906c0b720fd175e2eb85cf0ad9482e2008486a4130c8429751b98c7a3d623fdd1b90ff5481e0cf8160a0cf3f7c24b9066a40b42ac353487789b621da244c6110912480e75d82f29e8b3d1424252018d1e3d147d5508f8dce15cc84751ff89fe19741a8845d08a5))) (q (q (ReplayFast.packedGroup 6 0x3bd2a0ac1b10b6a090c11254139fa2208c3af86e70802127c35794118a8a121aa07c4570ca63d02a06c46b09a5463631b8617102d055609f918d02a947ae8f5940f0c365032a07c2f5061e098431b916d0e8a503c15c8276a81f50348f5d2e305ea06b48f585ab0b3e27caa06c30511dd502e826869b0b0e285aa04c4a913f5501e2d584a30d5d4b462d584a90d5d205e130830f25a21a4440b93f888a706c4113435d8ca60d74229531da63a0b7aa02c1a12009500e1f984d4a80319742e0845d270d44be118912ea7ff02041cc83c2a3e306d48f853fd812612bc66a50fd812643f2898c2b922614fee0da824ca7f34b4485548179012151c7788816a37f06bc8df53f79de21fca9f8d3f10d3548e613082de890b098433e80eb27da121491c51bfa37e0b5a960c2fb21d646fe7e78696a2b7067c960453ba2b614ec2a191bf0d1d4fd62af8226a5b3167c96c533da67a14322a7c5730d1d0e8e18b84db0a9d07662ba8231074607628a2d145101d4f4e9e9903aa7e317f424653e3861e09842468493093603949f886aaa65715f49f152cb835a47aa3ccd32b0f313f360dc8fcc9ea31b8496547d78fae3d4480e53f385fa42aa861c59f21854f460d793d08a9f05942a7536f896e4dba91cd23905bd3bb61818eec9bab0e346ea53f19dbe0b7a9f7c54d0a923bcc400515b8cf21fbc803881b101e456a9f6c30d04c203ac9a941d58b561a9a0e5c1cb03aa1f629f5c6311f514fa67779014a7cf167c80a53e589c614b29f1c151223a1d1e3a38278a7c30c747ac53df862a47428b5c3130b5a06bc8b553dd89da09b432f53db811e08b29ecc2dd27af3bc43de42078462081a9eac0eb0cfe443c9a9875b26ae121a955c7ad045e1e1c2ef83d921b947f68fe855f25554f4e40d8edd23a14f462d7838d0fa54df61c8937ca79f15840f9515ba2b61a3a98bc40f262e123224ac0ef073a12520bac175266d4f362d584af0d4d4f2e2c581f2a6c3136c9b045038b4a140a873c25d21ce46da9e4c5710fb149760cb925ca78f0c4497553c5832e09429e1c1ad062208c487453c181e241da9dfc26500314ef68b88226a7434aac2af93a0a777193c30951fd8c9e47f29dccdbd1a4e045465953b785e6181c36553b59026413a9d9c5ad1eb14ec6078913aa3bf167c2b990aaa37f46fc404516d8eb620748ef454b8a9645b29d7c3f71e394eb62da8f9c80f3015c0508078a5fb16d497e53ab8d0616ec7ce4417809e105a9d4c6830b763c5a9d3c593274b0c0c35053a381e23aea9d0c4b71f494e7e32886c4a73b3a34665812f1a9d339e04984ab19cd4e6e121939983621e9a9cbc30325514e560da92daa7270c8c83751d78c6e475a314c6290b1a13ea9c8c64f08a54e3e05b8ed8a71b0fcc867538b8362442c99b9171028207c29c4c58922230e5c1e1481589b644423a4c74910294e1e1ec84d09f9b05dc7e6538583760bcc177826705ca157c1ce839b266e00bc00c53838c8644aa9c0c38d0fb14dfe0908ceaa6fb16bc3ec537b805e00c428653798ad607c29bbc59d0b854dd6028817ea203193c25a9100a007400c1f3537385fe43429b8c14102fd14062ce86330a014dbe32791f6a1cb43942e1536d81e247a29b5c6330cbd449e1318321224e4822999c32126651e6e2d085c28def18fc26d8391093a0d5c3cd86f6a6d31cac005531f84ca4c7a808c01720210ec61ee83b0a6cf136c2d387d8a6cb10343095363896247da9b0c5a70fa54d7e2a682daa64f16849ad4c49a64e3ae2623cc49074e311a9aec57702a2470c27685ed0f854d6e1ee85c0a6b34b948e2d1c50b8112163ad848526af152480353558ee21bd29a9c67f0f561ec48038fd10a960b7a9a8c15703dd33067358129198141ce1ab907310ed4d3e2599318a69b155c2b581f49e2b45c408542d585aa401a2e2c5bb064a14ba1d1c3a30b89398e08e8cb2948315d42b88a409897398c1d48c4a9be7162478a4dd58b061f620d1c1a30499325664a8d0b025e3752664c335073d327e64f8d15025e37ca637ccc91a9a04746374cc98232045466452dda5ba373c684812f19254b7696e8d3f023a31b29a5cd771b9e04946845349821a34ca7cfc5a11f3d4d1e08e8c6aa68b387c08c8d24a68706ec1775139864644e28e1c57123854d0619d92e4a56b4ad4178533f8b46170a954c31f2551081e39b85770b4606ac3ec8207166e04745d450c7a18e0bb299ec03106be006299dcf4d09091e463c887e09cbb39a469d842f1cb94ce606382569017202c2b5849094e72974539849d14d90b9630882e509254cde1128fc704594cd69088534a66747742b0852ea6633dbc1e15275875a49d2997c5a706ae41cc2814ed39da613ea3cdc79b086d4cb627d921102b14cae3e68502a11b4054200849f211a206a994c7d30fc14c9e0d3837f0a6d4c962c585dea6471cdc3a7532196b21f0427681cd0b853f362dc8fcca1b7098407584011de6436a82ac4b520a94c7e0dc817502953fa675c837f1fd23c8c249531d8a8e3d6298dc5790c3a13b298cc40f243e124498bc39d00314c560bc814a881f103c1cd848ca6270e5c04585970789435e1c7849721ae43028dac3f30116469c1e091b50fbd3c161fa8f04a62315c45ac87c125ca0e9c2e0530f8d223f3c3ab530d8b164c2e0da81eea613457481d524b8cfe) (ReplayFast.packedGroup 6 0x3ff62c58ffca8bf01b407a545d80ce03d2a2dc4af1f1d516620484b3091a49e4235936f206a515e07b84d0a8ab0f346b654538c5a0d341e092111e0951461f983c0a89f0e1c945544b99de04546b954478b0e1b5c8a254458c763ea2a1fc49d204550ce23984d6a85f127c81154158c621a9a9d1c40708da115a986c78707ad4516311869a86030c04a1f512b824a34f2789c0bf04ad201e18192e085cb059451240f381e628c429e89c30c6e0c0c9108a1d0c323b04a1994410b0e24445159447238509d69d1880681e7196413d82cb286609d450989f90a7a270c17280f3128d0b9629e89c304ea284c078863712de096c789880f0e9a4e148f482e49e2709d4509853d138625bc45793731db62442172ca07061244aa079c0f104f607e40498317282a0cb465d81c100d603cc17282f284eb27e413a89e9071a15fc33c853d1386196413d8497059650cc4b78f13128e0c5ca0a832d01da3b445db89111e4220448784f1392de096ca19827513d2125c2bf86171e260bd48a286969e2714f44e181bb12de50cc13d8659059609d44f484971c860bf4488942f0b16090c0f9930d1e2616d478593bc9e27090c986858b037607cc28791711e7e3c4aa17c6890cb250baa0ac27b128e0cb404e8093062e32ea13ad4151222185ca19896f04b60bf476d880f0e8a09d40a681511dc22872a17c6df1cd9505629e89c3036a0bfc3ef814d0c2e22bc31b827b28664ed450e9415238628aaa0ac2ff036a1e9c3ef819d2736462498753b58b2e06d417f87df01160d340ab8f6f07894c3e196912ca5cf128481150678dce4ed2830c401093a3eaa586d31b161a43027cfc49d20cd1d5e2c4942e8a7b05548308757128e0c2c0aa861704c218dc9f8896f1f3e4bac3ad85790a7a15fc3dc8a1d07fe508c4f4506182aa1d5c30b93f1261e05544b7875727e250cca2282610cfe18dc8308a07282a512c9738401142650944f48ec72856203aa25c4db0a1e2892a0ad44505a609eca0a506182aa25bc3ab93f128660984a258a1d0c5a185c83089e9289b4514763544b82aa25bc3ab93f12866185c130914520354c3e4888581035a4c3aa24c38f0fb1505612181b10b1616d4194941522163cfc8b881f0a88b055413087570c2e50cc9f8896f14564514953475782aa50cca2289110eae25ba973c61b0fde1ff432f4757835a0bdc3ab861b25cd511e0a8896ea88b0554a208a30a7e30be44b74ef5862a3bd29d6c687275937ce3428df2a16318b485852d18c764b42281c6390a0529062b98a40a62b099498a511d8afa4472857c6cf27e1201e18180f105e217fc85788068c13037430447578ffa3b743ab5443809a14da3e1c57d223a05443e15441860a50fe2ca8ec0a6832d649a0543d8b12022c12181b103e24a5c1e05061880e11ac83046638f72198a9f8c4b328761a6c9f885f70abe476aa1dc4b30aa2155c8ed94398c0a12327d2c5511f4950de25a8fa4a86b157c2465433857225ba96ac59525a950be1f985dea8431cd41044f1b896a193c78d540587e6500c267838920014b062c092c09e371b0c78d86c6a7c7024c67653018d9e1b54514518d8daa28028b6c6cf209942be2ab86a28dd31ba410447db8daa1f6a831c969201f24b411888ee9f6b0ae44964485861a12127cfc261201d34762c592fd0362090c81885df280a0ac23edc4b50fb52be60d782d688f715d47cf415588f645b457c830f0c6e05547ac85ab207627ca3f8c5571d8111ee187863702aa3d642d589f712be0be48c6415588f6055440d8edd103e2d6440e916d061e18dc13087f095f3161c36d86a08fe318ac33f8ec10b1a161c57c87f1121647444b44af9920e47444b2447b82aa16548b68ec082ab0b4ca17918d02aa404a15dd04f2182277a0aad42f0576098431b830f0c2e11ec0aa918d05f220743a68287103e2d648b6896510a625742bc9421236a25a215dd42f02aa463417c82610c6e0c3c40e874d050e207c8b686a505a609ec4b2896309b215e420493e3125a0aec7da896885770ca49804155a31a0be430b881d0f720c3c31b82610b22215c0aa847b12ba3b841a6808b2846055c1e2839904a505568b68637231a0be4a1982bb0c2e20743dc90af0c5a13a440e874d103e1f3418786a504c20b4c13d89630812418c20f895d09f215fc4af832901a64d344b080cf10ee3f1468e8af927c605529a6d1e91efe03f49a654338c2e4572a18c333069d446e76e8f73223550be4b6942d903a50ae3dc92e8a853167c2e0542783a2478a78bc68509c616e478b5425869a4c4aa11c62d069a42bc20f4287804e00941434fb58c2e430c81d881d0f72207c5ac859f0c6e46ec984924525ca4c8498880b3057a0aec7da87b709315086187903b103a1ee440f8b590c6e098433f84d90c3246ec984924525ca4c8480380b3057a0aec1ba84010de5446e88d8486a70305048bd531d8afe4e022bdc4d90af65072858d0b1232114ee0728fb888f715fc24b90fb209e14ec23d88091d863bc498e53e3835e50741c593e28fe31ee43f8541f8abe0f12a0ec67f0b5a06bc3ec47f189b218643f89416a5d3186c974541b8cfe06b42bb87d8a8330f8c1f286f2a82f4b94990833b08ba107a990c6190cb947ae30c9320a2db0bd48f5918d12da0bd418782610c6e45b43a282b90c3609da77ad0471dbe)) (q (ReplayFast.packedGroup 6 0x14a479390c9122222ac45688af09c22874273852b02b6196413d916f1ffe25bc8d78151013e0fdc5b78b65166227a419e950d058945be0f28603219224442708a1d0c1e0ab48b783092a0a0c7c4e1896f0e5f44749eb91d08d3b19bc60284e1143a079486489110afa22bc2fd86d70aa61a7417a896f0e5e46ba926c389248306948b4500b955a0eb45f14c0583ca3014337855b0aa6402c36d85dea017079486484e109ce2874a5b89110cde1764a7b896e980b13840f284e30aa617ec926869a83cb07940d382d1180a0bd451884e1143a15e445781e50cde156c2a991af0ce225bc805872f845e092c1238911128e054488e81ab0e5d301651888af09c228740f2866f2a0249048d7896f2a36092c602551b83ca540433888af0cde46bc2ad85532015540627084e303ca069c30685fb0a665454a8055199462545e9f889c2aa2b138427181a7070614ca95cca971672073c598483983ea20e495c5513833605fa0f2d23703ca49642b2855309ce1394a8981f100fe0062a89c96f1462138450e89112a2344743b8880f1db5079691b92590aca13842a981e5143a28c44b78f6725762da40a8891100fe07d295dc96f0ab6158c307855327e20bf44e192bb12210796a8882ff0cde544491b81e4aa230c1ca8892591e8653f2a88c0ff2275543e8098a30aa1b06440c98b60a9870e44a61423d832602bc11e4c05980a24421dec3bd069d5426123805286cb138c272844706c90aae95c82f283cb180c3078243049207947be95090555301617e8c04a5331384272838125320b1aa85d2b905e140e608180f7207154262b2855303e2090c1955507803a064479c4bad87120f1a52cc59d0b4229625bdca2506ae27e2337c66f09c2183427185fb0a5a41ec33a8383083d19be337950695732dec5d681cf1571541e27184e10a5a180ca34550583363df2a4dc4e109c6249e027804d0a6119be27084e30a5a1b6427184e10a5a19bca4d8a31124e2874488861d2a060cec2758771101e3b6c4b755038c1a17ec20f549b946228aca8184e309c214b4337860d0bf615cc50e841f0c3a1594270855309c60cec1c184eb0a621dc40d0880f293607baa52c4e309ca5292a81c4e309c218342fd8fc3070654061c4841ea9ff251c1188910a9fb03fc0849038a9f704240f846f788021bdaa7cc2a1045153de0a88b7aa9eb19dc1c48fc2a9e7195c19094eea9d71384a7554f1870e45a2a77c4b50d8d53b61c7839113b153ae203862d2299140e22b845909360d442814f778ae63dda281cfcb1ed6140aa74c93b046224120bcc01702f20d8aa69c40729a5539e203862b22993ba69df8ee8a9cb191436991da9d4b3ab467583cd1d49538e67283d11d4153867588ea7079a33baa6fc38d23a550562d59414a9bb16dc326937aa9171604a4552c3a5861262a6dca2b29b312b42578a46a9af195c1328612a9ab26f44f984ab26da2802a69c62722990e4e1c98486826b0c7409a54d18c961fe2a67c427085635caa66c27f02d5504e2ca86a2a64703c476842099f8a4c8c10453db82c64f6a9f9c81d0e8a097417b862102a209e29afd35f1e05438617b8ef49f573e4c2f78faaa09f16049f94f85892e413a357c30d21c1151e0878cd485bf127c200941322360b7c40d85470d5d1ffe7c28f6b0ffd532e31d84ad0d5d3d4e31f8f52a99318e435754c78b6e53160bc92cea987129424153c989b24f22a60c4d90af21ebc80d4ee38bde178c2f485f11dc552fe2778771101e406aa46c1af291945a627184e10a653d6640886a996b244722f3c6a91eb2179c8b44f599eb2178435454bd861e46e2a5dc5730d2152e6286833725250b360d382cca96f06840ad53ad84ce06fc179506f872a51d219ac585242a4eb483783350bfe4cb2a5acd4f022a332aa08cec31f26100424f941120293d4e2d38f52a96718e490254b18c764812969c39125a544d63739134a6cb1a149b254af862a12bc35740f381e6268aa56d47b0a192be67e78af8a9571b547d34c9d993a0f346f14f259e4a060aa54ccc51a8204546e84eff8cfe3bfa5e2c6d51789529e20080eb090d3bfe2528efea7a313649e887e18fc24c9a77fc0eb072252243ae87ad221e17cc243470f81d60e4477f870f1ee63b7424385f31e9552961bf8362a94716a427f549189b2524296bc58b25ad4f4633f93d0a3ff18cc8ff54a18b120fcc1cb83bea93f12ac4fc549d812631f2978c63125e1526e17a901aa9330c6c4cb52f1a5e24c82a4bd41d103d525625189b2a7c316b49f05493a926131c2648df6a9273ac42658deaa6234c4484654918afa3c82a47c45d07b2135a914cf5d0f8d1db6071876ca29f18c49f5914f264105b6914816c8e731ce4356548d86220b6aa45c1ab1d91455635686ab0a8e4552a44c1af26f94d4e9a98486a8ef1b54a3b548787e6135aa42c81f2225445e33d85ab071a1f643ae881f222e0b5a3ccc799086d520e2cf86aca0e718fc8395481882e031c1fe547f89423f7aa3ec81b2225205e31e8816a8f70dfc0d08536a8f3174c2b654778b66476aa1ac5fd0bee12cca1a91daa8eb16249d65473862a26e27f7cfef21b951c605b8096a8df16ac25186a6a8db0c6c4c7546b8c6245749f5546988e6519e3138676a8cb167c256863b0d4d1fc693c8fd901fe1fc2a31c3452625518611d81930cbd) (ReplayFast.packedGroup 6 0x34c5bf923d15de009c77b8a97174108f638183830aa61384272834f0ac60f0c3c5809514a20e8427392590032015437d807680fb2a4c04a87030706154c27084e5069e158c1e1878b14a20e84273807d005a034c00c805500ee3fcc38b823d0d4604ea11ec38309c2138c83d92992a2901f6381838309c213941a792370aa6158c1e18aa1152602543c58a5108ca0e84271923d12ee3bdc54d8b0516ee073c03e87010e822ab45de823d047216fc08a810d03f2526c56d907f16592ab62718f0d18052a863c584e109c6061ca86818f031614c45b293af16b92a6e91f8a9b039e2ba454b8b7295371bec03e4a938e060e0c2a984e109ca0d3c2b183c315262ada54bc3710f452a4e38183830f162a8491b8a9b031e1194549473f82761cfc11c4a93812a038438183830f1629442718f41156200a41b88f388bf717ec2314a51815e02a4550497781c2036458247a388561bca383c029004e2e2a382c05100920282351c0e101be2ef2232c01d00362a6a1a0c0b115ad0286270855309ca0d3c9ff8f66812b1c0c04a80a1012a13341a04095868202543818ac309c213941c1834f0056158c2a984e708ca43d41e1446589ca138420c8b4d07060d3c1d084e3077a17647a08f0d0f162a5c2988b47167a2ce4232818700520dc407180ab17bd0d061a08b568bf71bfc3d1446589c2139c0e194b725710d063818a51014102f62ad84e10aa6138c29692410bbd02862b184e10aa613941c1834f02060f0a04ac703012a02f405042ab8ae24d6205ec703011e25dc52887028143138c7a08b47079a2d2427084e507020d3c1d083bd152e4a4437e8a6f077a2a5c050801b070210645a68371017a2b9c215834101ba061c232865922d102f6394808f09c2139c01694fd24a2034c0af827b16621e2c1558b39166a063c0ff8166812b1c0c2718095017a3d045a340bd8e062ab404780bd15fe00b481c40bd824203dc59240958e061a8c3828383012a02840528ab3077a1e2c5504095812a015c02f8ab3077a03dc5494095817a13842728383069e0e8404a87071fe601dc559860309c2138c2fd84cd07e61324296907b0ced2ace0818ab2817b13842728383069e07e4a828a51171a07fc5d181a50ac6154c1e180bd216609323c5c4e109c61e2a528c4e109ca0e0c1a783f309c20e0c30184e30bf614b483d8419099a19da382c4e109c613945a48381077a0d3c54b83a100ae028403b86f90e0a02540fc9505166a07fc59c878b8bba3f0a351c6a3169e1e2c38149c785f61a5a3c5c08f07b225da351c08f07b20dbc38186a30f1625de081856309c2154c27283c3069e012c81c478b962203f43c5478d8b7e14c23c5c0a7152e015c1d6900300ed1a8e047878b09ca13841d0834f00961a8ca7e903916811a8e306856301ca124c2b2860f0aa617ec17a82f10d461e344e580eb14a11e3624b89c705f225da3c5c60d0ac60394249836f0aca183c093878b05ea0bc44d980eb13d91e2e053805f07ce1e2c382809503f204a43c68ff300ee048407285650c1e2b241788bd715ee2f241958acf896a0352564c109020a2a5a556c4e31e8128f613f886a9073169490243bd89c213941c083bc8e0720e4591870301ee2d12381ca3d17ce1c0c08e8ad4947b1c0c56a9503097e1d545a2811515f520e6a8188390e062b540948be6907312f45f447038e062bec015925b1646043441c8b448e0728f45f1802b2a062f943aa8f6717ce01540308aad201602b403b87030f2649bc5f0836586fa0d9251ed503098e2fa241ccbe50ac618342a9810301ee124c1e28b231072402c5f484c517ce11dc4ee49c5947a03ac4e24ab9805a00c422c4aa7832e08447be4a65839e22b602c80ab00e922ae3fe865c910b015c03a4839899a2fa236bc21320fd1a761d6807c8cdf069c33a94f0867b027c04c42c789c6139452942c584263d0a155c55b0aca0614a7c950483cb028c0578ac88183066ca78406380c60c240f28947058a03042b2860f061a0aac4e142c58ab61594123c02b005e08b20f2c0c1062e018a0adc5c31ec252ea060c0c11345018e06089a301820b941238947058e0b1403188af02b6138450e8a310af208bc17a901b10221f040f285db1455079627193771449056e0ad80c1067a07948d7415b82b61384271852d0c06138427185fb29e90cf627184e7032e0602163c96f058a28c403182f509c20b1c17f8a1d12223d6480d42c78aca0b1c16280630182154c18394fb0ab615942718f0b14c90b1e1238946858b018c17a896f2192138412d8a1d12220ade310932a830b138c273819b0301018e12382c5179225bc0ad8bb5058e030427184e7056e0cf45c28185043a3c247858acf17362da40698af702422c740318aa7039e015c8f1433d82b62ed4060827f01a62bda163c02d005e0cf2162c4e10aa60b146be88611d8223ac17e82f9058e2212162c66f219225bc48882f7058a270a337d2bb1461091e0fc80c109c6091c27184e7018207e40c2832d170d0cf657b827f17090b960798a2e848f091c4a342c78aca183c2a982f101fa20e2162c5650c1e542a123c2e5134507962ad85650aa6091c11380bb0bbd056e91280c183ca432448888af09c2139c602866f0dae14ac0ad855b0aa614a434e85df058a0b1c0608ab8858b156c2a9866f03ca301436b869d0bbe)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c2cf90152622207a837c1ad28361d7416d506d93c608c449a503f805e050498c50398db24132815c3132291407e2d294c8a017129480589f08587038c1614f45871e3e1424b8f44a017126c85a900b094a1b3c4fb500b893616dc904919b20160c2485a85c5094a24dc36a89f30ae64bac4af500b894a26ca0cac19526e14026118933ea00719f4a245001869a46f2277c57909dd3fe62d290149fab055c041841e9fa7189c23986d31f63191433b438187020ff27cec19f05913dae1fd909c9ec30d5c2558ea69eb31914a3b4f4990ee3dac7b24f2f8abe3f62796c25b1e913b5e32493628e8f1d1c76b4f2789664642585c529161513be30e84ee9c5b26c417c895c97eb02ac0c58bf51159310606e87a2958731045618e35075238b2561c3af158531066208c3f074e30f2786c72d122d30661d48c189e13235446788c30e5a238275ecc55039e380a715c06f073d37e634193ba9beb3d4c7b592d09bd71364310825b0fdd379639c94ba870b0e147e94b859faa04b408d8d18954f15f48f546f78b4e1bda382c11d17091bee05486fa8a172a9c28540a5814a1c12580c25d160135c633c948a9ac319e4a6042df8c760b7a387c3110e1d35762b893269a4719f4a444b2387ba2c8a380c31d0e01271e2c089c69a3f157ca5c4c3989ce535a60dc5ab295d1cb62d39072842318645e4417f842205fa0b3c18902cd12de25b872c880b193ca774393880a0e4a60ac4e520dd2e362038b8c806b009401a41d98a9a0762602c67f21b5300e18893d497ef004c9c54bed8c364caa5f4c61b26b92f9e33c931c8f8718843e14be5863a4ff25f1c67d26f92f8630d91d697af18648e14bc98c624c225dec01f24d50ec62ba83b0976b0e24585c1a52001000e1d480050dfa01dc001800716150b5e3728edd04ba46dc2a082d681070d341298f6f01060f125d3cd7119da04546fa4ba38ca64dea5d0d3eb203e4b925cdc30324412e5607e83c0972317dc2fe8458971b00c4016846d1717192422c43df871a0f7c04883d4970f30541d68d5c970b00c4016811516ff358c1e68d6a96ef046c08b8c7a96e700c40158deb19420f346f24b6f8206135a5b4c383069a14ca5b2d2652302034a050c01b01412d86198836d06852d761b9801f0162037c376429386620a4a5a6c4070c922e525a2c04f009a14d25a0c6350b420d5c3e5c4ff0f960f4a598c0f724f12cb68d383c109f207c2594c0a925192c962d087c126b52c8e1c685a107a52c7607b84d29623038c05986f2961b15dc0d5823103ad182e3058fe11f392b5e12d82b915ad1bee37d9254828707b40f9814302b92c2e00f83a906e6422a584c5510ac207d2582cfcf1d8d2c0630f82f9237d2bfe2b993c695f715cc57bc30b25d52bbe08d812d1a0d2ba67128c4303a637f256dc57127a12b5e31091028ba715f42e94ad58c461b6434f4ac99bf2074c61c4ac3875a38aa2f3c2fb0bcd2ade12d8a92956712ec1e04ab18b3e170a556c59f0ae64812550c38f092e423254dc15116192a5e2d592049527136480447dd88021f747d84a678ae61a52528c57f20d925de09481211a2d20b6650812518cd1e766bd91471a191206075922309011e2e2cb81f08e5b193c8af45d389b21f4c396902a843f06c412b4219862a097417c93f8830700bc015856b0abe08b2035c4ad095e22e201ac027233a348c03580350b12163c0c1417f81724f1201ac06b233a00d42c2817f0f1635ac0138d23043e01ac01a85851e5a347c10c8c1b075220b40e785d31a591e2e03585d1006b008c63d919d006a35ac128c0bb1e6500d63c5821f0432306c01a806b004631ec0138d23033613c42798d611a3e0ea441681cf1a5a02e4128478b804e348c0c1919c843f01ac0138d23233a162c2c88182843300d401180b518f5060e0cd837f0a1214c201ac0350306306a01ac0350386008c63d80271a46084469681cf2436347a0c1c1091a9a009c691802318f60844696803500d6008c63d80271a46070c0e681d11a3e306c796858f22c100d60118c7b004e348c1088d2d03f2000c01a91e322e2306a0bfcd6102f30de4a18406b804631ec0138d23233a2c2c584806b0432087c933856c80d701ac02680271a4646740bc8509030505e6035804d009e009c691919d02f214240bf406b804631ec0138d23233a2c2c3c58097002a004c034806b1e5e4dd41b1478b804631ec0138d2316162c2481f80988e8302ec1bd926306c5142e108925d0a16299a382c1ff04711c0e4a38701862a24ca36bc4130836184a351c59f0af218c47d4881f254a51ac5ac91ee8ad34d5488e43bd8f3a118a1a0c07d0676540a0f2c37d06c5018603081e5077a493a030c569068200ac0308f668ad30ef40f244658c7a098416f43bd870e1e2a0f2ca5122e2079211ec0af027501f6381841900f9061605c86d681434a74376409586ee0f9c7fc846280fb025438184e109c613941c1834f074248dc03e83bd01fa021c38280a122d214c4788802d0056008401786590b7e25dc1a0818517ee2ddc5f68adb17220dbc00e83cd0ad1061675e8b29021a2c0203ec4e50e06138491b8383069e02542b18553078611943c58a51152601f45d38b6101c208f40c286a303122dfa11ec7030706154c27084e5069e158c1e184e3047a0fcc83d46a387061e2c5d384e3030a) (ReplayFast.packedGroup 6 0x34e608b8d3899f749cc91b861298d31394808479da5761e72002c4bd01fa001423982cb05a201247de868318d201fc20d841302123d9c144915a98d311cc00282cb0832131c16880490b8a19447de868318d2106c2098cfb01023d9c309828904ca1b2c7b78551077d33ee8b08c870f024a42634c473000a0b2c2e280b51059001607e80048e33048c6bc4005a2e20012046c237046623b2002c005098e321c4164005811a0e8420c85bf105a02c463492dd12ee4a4463280df032604ec1b980050e3131a60458f13032e061c63492dd12ee319406f8e5a990f36b408681131ad502368b8847101fa023261ed0d3213d02362638c3d08320234042882d25ba25dc94880df032636b48a38c651cb631a60128c6898cb321c08a8cfa98bf0474632408d898e30f4416846b08e616fc62f897725221ae435a841b082602343c08dac811b1a0c2e28323011a52948088360811b1a0c84f84e10c2646f4134808d029214345a24c3d8b7e11cc05f8c3c9b5b36b408c8cfe9cb7007c058933e9c5f0f4472d4c5fa20638ba3cec79d18be31fc0968cf0a2b70b2c168915b0a5d440e086811702323692845c2e7263203d274dcd3f022633d239fc0af0e7d38be62f8e9b02363192659ccb3255e04746964db98d9e0c1c6c5c6830d6a0b843094c3f831e064c6dc4c3d834a48f2003c0052206001a60fc01706c1001e00f86f10dfa0ebc93680072115303e6c581251c5d028606f8ac30142007c002908b0dfa001c6078077187d303e06f8003181e307a050cc3d0142362a881c6fd2355139e881815f09ce184a99fc3731e714cee8de80f4a6570c941544c9b9afe048464d4c69804e008c634531d805e065c02953119a1204846494c259976045c6364c0f984a0434607530d9972363c0908d2ea613370c65c81151a5d4af66e1810d1a5d32ce63592af022e1aec6594b85970a335c6ef81151ab546661b991988e1300ac3845271a4e2023295dcc5f1d36046c08b8c649b7f36fc05480b1187d36fe61280ad1b7d4ae66c28ca302423462957c115023232da94ccce5022a35b2948c977190149be6488d07025e3702602c9bb136621dc4da45c98c8630122e3c13d00a514e62e485390b8d49ae4fb8a230e5a28420adc5730c2e056a933c383066649960bc851106c5455e80d861d22ad498e7ee86c50a5a154499a525da0da23fa92dc2311285496642082311055493e2dc937aa48335046cc8121198948fe118923f126209844994b05a47e23dc47f88ed121a06bc582523f8b7e08c48368933128606b458247818f0223fc1ee89008f0316fc118878120d948f629a94dd00a548e608a8cfea46749c407a4c41804a3102904c907046224f2901c05923d70dcc19891989c1f383c0c58e20a3c7037ca8350d98ca61162757ceb925f6428c00b932c9d3733e46bd81151909318e18b893298bf317c09381110246319a62fc79d021e04346384977905a25dc086811318f5086e10d90be905b317c4bb882c98bf31fc678812f1b05316e62f8e9b18c60e9c62d46cd8d9a188c082869e9d370ea41d68e9a98bf3a5c62f83af1d5d3af6a7083cf0796337a6fec191032637f261bc37300052ba65748c371d7920f671b8e071cce20f4741420982ca12ac1ab82089a4305940678d20960b2c1416e4ec581d63e4c77890d91d8912163218401092e1212232c0eb08c9476626984cf23af0314a274fc58362183e27085910ad9182e307860a8bcf06b42f34d61872216846b04209812616bc7e282090e9e153498651c38bfe184420f51bf89f24af491950e78cf2439a4bbc10f12ed44be39b912e990332046ba811519e546f60098268a33b097413089548efb1df42ab928888d30ddc234516f89f247628afc02d005e0aa28a4cedf2905451e017819b00a5440e0a2815ea1eb06b491c50db81261e22864c261035a200285bc6492745091e2ac8551048d30d600f801d003630d2783cf07029542366818115191941c610d90370ad9205e30f82f9102d3bde07892029c6b035c6ad417d813a026c009804d02f920560c98f38884718d47aa87b9102a13fc211865c8cc30ae431b86609bab19f499d4b018b7206ec18f817b22764cdc033822c86170c2c580483f84ba2a4a41ec1cd04e223ba2b4c1b3255d0ed632b86551ded0c160fe91e285af073c92a41c785f20b5a0e2c5710c32136441f883d126e16840e389470cf618c4182893b072251bc251881f229e51ac5ac87c10fb2038c27584ed28522ac41ba818f038a0f848384305838e251c31889370c56102418289351aba1f943b887b9282d0c1618281c7128e24dc85d8593072e464449c84c11eca0efc9a0881e860b071c4a38937216e486424d893527d63d7c6ae41c78d9e42bc49d84e9038e24d42b8867d126e0e442d0892d1ec613649d38305126623b40d68568838f24f42b8867d09b20e3c0e38497128a51047c88303125a23b4499911d035a1ef43e985a1126d071e49e8619038e25147c288110f82357449b41c7927a15c42df86191fb61654476824f211a126c0e383b50f030f7449b43b58c560e3c3c0833b083e0ffc23f87ad16b2447449641c789360e3c2b8867d09b212ec2358939080211fc49b87ad0b420f746ea8e35038e0ed2846c93d071e4234235893920e6251c85a8937127e12741ee8b40a11b3e4408284d2a0e7)) (q (ReplayFast.packedGroup 6 0x15ac81892589a5b3d6c7af8ab098bb037c06c8d3e988f311c1d683af1ca931666968c59074e3172696c3ad075e3a5210dd2f306590326064821a847f090411f8052886b18ec3538f87086934667b8928889e715c42bb890684d309a46c28d19024a37da14dc0bb20fd09a6134810d022635ca04bc5bf0006025c85a84731e16000c04b84f301aa45c469680fd053534b608184f388e6000c04b90b50b7e36b42df8003012e42d42398d2d083211cc0018097216a16fc264810501ee49e40ef81ed09e534b61c48b451a590f461e88e9c9e2703f46df4f0d9276125c4a24f0b87123d1a75ec11d023231f26f6c4a113d535e675e94e329c113ee0ab84fa8b2b16548e64d2d87fa1352670cd191bee04bc65144f189e214b2559d0711db1244e05580ad1c6d20f63288326903337b470c4781a4de4abc9a38d2c89e7316c574891287a30f44670429b905a25dc134cd05023236d210dd23500a5025e10d80fd012e106455940978436000c04b90690966517407f8818812f12cc2df8473012e1384918883c812f025c35f8f0a812f104c20d84190b7e11cc25d821b0eaa000c341861301fe12fc238829b24c61b041738af7267609a494087f5012e427c96790d31e8e1e0214dc4130d06106c30984190b7e077c0a2829b03423f742db84f3265a0b9c6bc4f0b8eaa12fc0018b849233316c57488fe922b52d46eb483d8712427a3c0c83d0f024c22489c91912263c3448a4e5b814602a46064ded84fe35926bcd45f01ea16446bc4209862e08226efd2991bd936be06a879c9b5b0e2429a81a1253507ce2cb81f2993710646d64c8b8aa2507a63bcc9b18ee043c91c4c779916043463b421b843612fc08580d522e2000c6df4d8d8d8215b2695c6230d3d32d66728daf024235b2601c401180531ce65a8d2b0242363261ecc991b0a34640918dde8437035425f85bf08e6000c10d904d0712447c84f804d06c2005404c8dbe843716fc23980030712106420d84131cb6086c02681a1013602648a08015060e4a0461e421b8d0614d429b8fdd0b6e3c3c639821b05c23c8c30783069cb7000c25f8ddb81aa36fa64ccc991b4e045c6824c998222425a639cfdd0c9a3c3c28682e104d1319664c8c65021e04346394dbfa57236fc64781151a0937660d090a89b7f043c0868c7c99033204688cd11021e04346354d11992204846834c9b99363442240c401090136e695e8d8e9aff376468881231afd35d66de81231ae9304e1d68c129b5b04241e04d93873201c26c5cee11ed2486c68f43bf8aa6158c1df4d898c6a18cc4ff4d81841e0952582c06f16091c260d287089a2b34546ed81231b0135e6009815c9ac33c2c158418185420602455c55721bd1fbe2a893ce8ccf186c3f788aa86fb0df41b346658cca17843334d29835a492a693cd27121924f62b8861923ce4c820e2c1c51279349e479853d11ed33ce92d890c94b3167c52c40038996000a643c1ad05f63582634c2fd11fd318e1868c62986b16ec1134c298642450a610c0eb20dd307e498823111e5303e4a982fd11e52b0e2ab9378948315cc2b88a1a8d73188427593f70f79166670f8d87025232c22b2d02113ed000e00184e788d603520cfc57323f2001630f94ba800711cc0018005033e0b42002c4bd000907ae00980f4800b000c23985bf000a466c0efc3891f65001620c8003000a11cc34186b50836104c235847103be139c0f592510536184a0f5c68300061ad420d841308e6001420c846b08e2077c2738f3f05fe07ac157829b834246220f5c68319f5077e36786b50d721a0c2df84e10c2605140ef810b09e6068429a806d29ba422a0efc6830d6a138430986b91b160c1c0ef81eb24e6183c99a829b1a3d000e25e800285170a2c30985651af10f8e6d68c2886170c2c088810d1a4d0c2e6c4811719e502868199288800711cc9218002812f106c2098288800711cc2df830b0006466c29640038d9e11c4263846b0616001423986830b7e1ae420d841308320f046df8097000603fc0f685990a6e14b484f804909c63c3c0368c1e80071b3c1e08a41186a0c242df810b0a6e14b40c384e31b72362c0e18c870006036406f8e9a80070f04001837307c6303c39f89b112ba4bac4f340039b5a028456180031842044c6264ac39b26043469a40a19b5a0f046348ac311120282607cc0f1a5131a639f8f3910f6215497588a6812f36fc00284c708320f04209841b0d6a1ae4367847108d60c2c23986830b7e31a4309809701fe07b42cc806d0a6e427c0248c1f983e422a04bc473061631a4209841b08e211ac002810b1b16025a634c5bf27c9025e35a85bf0a6e427c026882d0d060d8400a8c690b8a025a6dfc471061611cc2df92cc800f0ebc0034dad815e36fa659c04d20b530a66df80b3015630a2582c39f15ef005407a426982920a6c134430b800a11cc2df862d1dc22c148cd84c708e21b3c20c84fb21a63d1c29a85510aae15642b7819b0a5e1b2c7ec82250c0e0c2c17980ff05d50c2e2df83070216039457b8ac3207a53a4809923f092e23dc47688f3061623ba57bc93513ce26444d88af712b92c16770862d09c2001423986830b7e1ad436784130832184c27d90d304b2155c6dc8fd9021603941738dad0b8a093c07a8067160a32cc9374dad85ce4cea582d03d20262c126bcc2291ef9) (ReplayFast.packedGroup 6 0x31b668a9311021e043463647199a8633dc38c8d0a9ba7470c1574d9ba432425267bc117022233da6a1cdd31a8604346cd50a9a342177a84ac62b209a4252846d0c9215242346e5533b8cae0aba98ed33905c9382e98e895c8e7b28b44b682b9134102960c581ff014a05a4394873c99fb33f47148e0b040a32e27fbc5591fed332622c8179083d0ee61dc8cc8a67318c431e899e9f6b4cb44ab4cdb880e11625a2ccf3144d17f62fb85fd08ad11164988fb5128510ee222843a87a30f441e583cf19b5124e249850916894cd60e78152a19303848644f07936627d429e899283e33c1c0f8532f83420562996c9bf0572262298ec9e5057226427c3c3770de53a1e7c389f488cf0ddc23346738ce60b426a6ce87085635320a1c5970285457e02482d122bd4a660d6867f26c145661be929897832f048ac52f3943e05944a046618c3619827bdc67b0b5a06ac7bd52bd89364faa95dd4e914193526213842f1a9130fe2b88c3ea107100484152b993da0f744ee4a47a572128c24f8a46a573293c2548a62a48f0acc2518f1d893e27aa159d40913d90ab615982ad248e3c72959c4db0b52400a957c963132e0ae450749a78c76269a94dc643156d4a667f18368a5231604790528187e616241e14f538b4e0d5c3c387cd07ae4f6c7a952738afe23fa937c2430b6a1d5a931ceef1f1d3f5631384731dc20d347ea49a78c7a269a0e2c1c51281497e1188938838b07144a1522d8b0e1b6c34d508ba45a4b427b3c4db1ecd4216842936a837306e4845525b893e453a928c6170cb9269e31889a6a47f18ec31f8a24a4730c3c4cb52379dc2508c0ab8082a46b18c49d95231a8561d6a1f0c7c108f50d4e2b986170c6652ec0ad8811101e1f343e087b90a0213fc2e0936b0cba062c1a983e11cf7038c3794d459cfa39ec2148d448ccf0974333522b8b7205dc28640838b2e020a8fcc7b90c3615c49ee8a928f231e449bb4337866e38aa8f3c163259d46f62c791bc880713742019006a39b181c33b4f4d87223d3483051c58c3e294286ac40b21a946fe31590aca37b0d34316932ca3573a246a784291d19439e2ba8b248f970d5c3e542df84ba0b7a7f8d01b1fe21a42815c61f21cd3d2e0dd93fa9e1716d412193248fe70c4c78587f29dbf187c96c41bfa0563b7c7a5414b837e099c0a55117840208147044da59b4a445c6ee4cf1a23e35ec0988cf09bcb457c6f25173831a064c705449386fe451a244c489092535fe0d2933899ff33fc6bf515b940a26d417c8960a12f425c66a812318f53f167e281b124551486291852100a536866d08c9280bf016402f8c0ca12f049c66a4da5a22e425a66accd51b4a04846ac4f23a1463c8c92f46a18b0e1a828abc383228d452618a89b0a287082c1954547a28604442a351439b4a046c6465117a22e440c681811f19f1447e092812b1a1936866bb81271b8933fe67f8111021a354a67fcda1022e33fa88bc111021a356287eccd51ab204546ee50df83161cfa27dc59109f51d2613c87490d21434e2bc861d297d432606e80e31a1142a606f80d91a75425e6c181231a2d0aa698e82a89f7f181420f4f4b86263d2a0dbc59711561e9c1e281b703663efa4ebd09713ad19a633686690c25427e027944293af275c4ce495b91f60bf44ad4c6198c20f1a84bc31b1339423606d8d128d5f058c3574e178b02385a845c177044d05c60dc81708ff718c43fd865ea107167c9f48486907f19fc41f507f8c4e42b2837c62721a941161c89045280d41264b182fd1209408630f8956a0230be44b15009994204b468b4ff58aae157c2ef4fb3858a3fec2ef4fad944e267415c89689b470b944db899702aa283a6b7c5b32649355e6b7937f1b61345667a8c83022a35da680cd151a02045c0868da29a0334040888d5682e305c41134fa5937a14f44ce4f8793260ae44af4f7d9fa24aca7bac2452a113dc61248ff49ed30c544e04f678cf618e48418fca900b039469446939eea1a4c4048f931d8620127a3c3151bed3c2e76f902a9d7b207c7c74e178af2241a6fbc5ab0b0606b48e891171fa217a4824420d9f4a1a6a05cc0b92066083210bc2171e85085610a820f0a1933ae2b98fac8417082c10a856c993f327c6fb8d6f022a33aa682c129192d33f670b81fd040232ba644cc8919fa048c0938c7c99fb323c0968d049913335c6ad81211b4d31d63b9835a98bf317c644811519f9317e087810d18e920b64bb882d211a046462f4ce199c23af4a254de5a77e0ab261bc0ad186d36162cf8de4992b31bc64a46f78cfa1bda6c0c22f1b091a76056869c832f065c6c0497781ca25da232c30f08c93b5e2bc915688d303842344ead894a43f274ec30d21913a662bb90089d2b128ca0440a583160292731c63f265d39560c491728e1f12943874c298ca230a2725c1a1237d34762378ed6866b138419a45458b6a34720ecc54503b12cb62c88b2c8f97169c3e542198c3e0862351c61b0d45389e329933c9a7334e47254c6b9c52363c0958e3c95df4ee45778c6b022e32426dbc3151b6d37de08c811d18f136f68f980d28e071c0c3808311138536b66d68e269b6f452416c4dad9cc636f22aac5550ace0f12630c1a1029531662cb8ac3078930fe8e284ec875331647568c6107523a6247ecc3f1b6e06446dd48f591fa14f447a4d858abe))) (q (q (ReplayFast.packedGroup 6 0x28749108c9b0c561a6c36789e925c628ac4b790cb122211cc517861b08d6281c31a857708ba197440187c1264e27e234dc62b0d3e1a6c2ab876101fe4a223e9c67f09b22e8497289e9122227e43de81ad071a16843e94f4b937226fc5d089c28ec318ac34f83032432413486592e308e611ac80180970ec226c44db89b9137e26d483989c28ec311ac23992e30c56432c90c869f0606400c04b869b0ade413433f8761145e24344b589e51406283c50c859f035a09741c7863b080213647a5476188d611cc971862b2196486434f83032006025c826876112c225bc4ae896320e625923b0c46b08e64b8c31590cb0d3e0c0c801809705ea41348098a09143a18c42cf8760a02711ac23992e30c56432c90c869f0606400c04b901311fe241448890731205404e315869f04ba0bd415b50038d3e0bd45138969137a502c4858a0d1402097430d867f09b2054420086350f761d0c13c4fd585120b2a7abc15112793d2e31087c49e8b518c7f243f787ee427a1dbc3bb076e15b2214c42b0852397a796c0d3077d3c764db89b5208226c274ac9b705f624126d2c58124e535d67378dd10232350268ac74d1bc5151e1c48d12877f36942a383be949735d468a42b394960acc5258e951e392d462c58b509ac30c9c785916295670c9c17a90130b16090c5e18ab31ac2114a76cced911dd3c7e17c89889e33129c9144b498b0a2d22781c31528d93ba691c89b69db3257c496949112c9383e7858df9978640dc7f649178b0215fc48b47e18aea251451189f7138206bc95b87e09bef0bdc6fb4df3863a24ea6f1c6372261377618e89349b7b15d42c1890a8c2b18543d54d8d93660f744de46158c8a18526a6c941255226726a4c1af221e17c48014d459a8a35246a64d83880e4e426bdc0cf134118fe31f87ca969306a42b6436387f2195c8fb8b4906c52c1e58390069aef0c7486d45d79e96175a6bac4ad095e27aa675cffb044233aa6a1c29b19c13456a4f8a069a174b1406a8ce09a0b03ac781406180c2342a174c06105d1173603085cc99eb01849c7443b80c210ea152c061054933c603091428cd30184334420b80c2082a559c061156533ae030907096cb01845b24c7f80c251d263ac061230131960308df88daf018436b4c5f80c25342620c0611dd1301e03094e697fb0184a694bf980c24d922a2c0610a8901b6030806c97eb01849d54bf180c24ea25f5c0611be52f0e03092fc977f01848cb428980c20a222ebc0610bad112e030844a977701848914b9380c247ca208c06108212de6030914c96af018476c47f980c21fe221cc06108712d460308f1e8adb01842b6461380c2184a5a7c57328512d2628d9004968f018420386271b7a42da59ec31713452ce60d79052966b0ae47964a3381660b0a4b8c1311a110c6649d8319132d11660308649204e2d949338458929b0c6c8dc42c78be60b1a498c11b1a6524ae9358a048fbb28b44d0853d1381154e3559113226e154a3ccc0d717091c6619487188f23187c30e89648f1f187c30e89708a9f0e3c2b986790a9e3d1487188108ecb129c145473984f6033c06b8d168e0f18cc3c894a28dc74214301466f8b3e1ce453346038c66180a331c4a719d5183684794c281733d0c03080b88c07167427f45e78542114c19545c9863626822b1c4af2059156e92f8902877f36941df8cf1220633e22a9c63b1299151e08f8cf0824f154c093812b023e04cc63f41278aa6151c6c181271941154e2a9855b1a0a35ea2adc113023a32122a9c5471bb9139603082a50651138e2ff91cc89c30c6c498448d893e420a244c5971fa9102e072909687d7122440543bf8226447a1dcc40b20dd019603283b8837316e40dc428b892e3d747d485e1071e17ac833847e8333066414543658c861f721acc61b0cc50d0600d8bf4860b062c18242c78c7e1e620f2c371188103062c79452817b0c342e4407d8b02179a030c341167a018426584c9071202f2031cc750dc501861a081e5098e2d5c0f28b3d01820d0426382c70e0e53c40d0855b0cde180c25d86c300c6158c306848d08d6491c030807d17e22de45e1836d23c507961f5807d06760efc1a08b3d003e156c2b1860d09c2154c271924d0a5a0e242ef8b390b7e1b549349169097a018c0c3819b091a07945a48b51166a0dcc1d38c5f004e1e3c3b286f112560d945a3833107960d6424f8a3283cb0d0427184e503ca2cf41a0838922d2066c0c3855b09c613842968553249a177c36a8063097a49a42df8b3907d601f400f8beb0e0e11ac5a783a718be1e3c3b586f1067e037c1988bba969f158c306848d248e2ff21f5c341169e01f45fc837300c22cf400f855b09c2154c271924d0a5a0e242ef85bf0daa49a48b484bd00c62efc0c3819b180e037c5c98027095e0faa62fc3a707d92fae03e836d06e62faa41cc63f10712cf62398340967301845a480b316712bce43e885705f222a2145c28f05152b9e8ec867683c7078c8f2423b98be32046368c65032633d400f823a925724ac59e80db15cd24ae06c80df15e523d647a892a9a2716cc85445cd8b9a51e262fcc6506ea0db462f8de299eb037c67a4d0b8d0a3c62683d1731c1d0ba634382e91b1933de3f781ed115605767ab815c99eb036c0718d12824733d409181171aed33d6684811119e90c2e1858d751a0d) (ReplayFast.packedGroup 6 0xdc40f286f31a5e0fa621080d4852733b466c8ce506e60a4a1e7ce67189e39641f48cc487970f2c6618e65079a397a1e5c3cf197a0f2c65f43cf879e38ba214c4291cb91f7e5bf8c7a8c1f183c0da82ff0fbe051417f81b50fbe3e540ce808b160a171c782834907812c1618082ff036a1f7c7ca819d01161a1c78283c1069210645df823f1ee2134426b86b30dbe192c987460f836a0bfc04593b522cd0e4e7bc896f0fb62584252943f208218744b5851f12c907ee4ae8f7912de125c4b483dd0726129430780eb12ae07ec4b0864f096a3e6489380d283f712941ee85a11ef225bca1f904128fe178c4b587ad17ce1b4c80b87870f8207ec496460f9b6236ac2608db28727257407289690b423de44b78683092e15fc1c784750726129430694c312ae2c1486b85e50bc61eb4a0d8d2312ca3754477892d035216ec307439381ca25a40768393169a257424b866312de1b4c80b895f125a41a49f14b4d88e61a1c2b988571f821a6c4b0895f0f7e128433e85a107221234905896f0f5a1b4c80b87c121ca3b623dfc51116990e4e07680e512d219f442b896b0c2e257c3068391094a125c4ae839312de1efc07e80c08f7f25a44af85a112d6185c2b989650eda1f8c2e1822f1f2a23bc118892d0b760c8c0dd8229213e02623b6c4d90f7e1b9476484ed18ae406a1c9c95d091a4fac4b0881b20be3dcc4b283931742453c3b6946a954f2a9c4774c5785ea06a40a681c90fbe23ba2cac81f103a1f043dc85c1291e1972155c95f12ba25942b885a107ba18ac10382ab12c216544b7942909523d7ca0a459587ba0e3434486cf215e16547c8896311de0bd4200849d1682259c62b8fdd12ae0c2482c42ab92ca426419d82aa9a8f0f744af4c57860625b22efc5b5200a3dd42ef4b4d92ce1cb44af46b987f644ca220c4a113b510c628f846f03461b742188627080e11040bc845916991106313846f2131068e36e8c570206068c36e83f325023fd422090751fa5110636e83f308e6133c9c484410ceb2e3425c44418dba0fcc23984cf231e162422094868347068c294852b0dba171c62b41a39a8e192c28f86dd07e6145c83e800f008e3a5433a92272502133c9c483c1234e3fd45c6833b1e1212e43fb87f5178a068c18487df05ea2274420887d10ae15e435c4e958c961b74a344d478dba040c62b41e3817e078a62bc3f328651bde0d586f68d8b16ec3624c139a8e304c6a5465b995e09fc63e4433896a134a141c2830cb610ca601c0cf1bc52c2e06b89148f5312846014735a1d20e443d4873493ab025c2694441961611024c1ce9513aa249417b89828e6719e494841d78b020d9439981d6985b00b48144c23985a308c0888c5686f311ac5a684070c4e3f8c20f837924c93b3e83b8ecf1da13b161ea8787290936f60598c9b85823e1a5e0c34d21312b562ba9326938f169c26d83910cfe16040d68d2925321f144048479138d1f0e9109413120d0c4ea2088ff0f862b544f292e313c60c4c9cb8b9b20da277c6ee91ba86274b8c4f1895d0f862b544f2944111fe18ac4d893d3062624d415b89df0b1a276c4ec8eaf1e92278215bc25d05ee0ada56ac7c313221a944f2853d13620c0ca20922111fe277c8e0895c8f871f0c4c8944713c6167ca2088ff15aa277c5cd922113620bd49654ad592ba510447f8ad5060626c4187872e8f870bbc4d8864b288223fc4ae82f704ba1b6481c946913be0ad43e142ef86062b5210dc21b05dd20163e093028ec3185c31891de8d3719243138667880e184a330c809297513ce20084a11d890d962c0869086b321f445482fb1055081e23592e30c56432c34d84c70ec20764485820724422e6c17a8969137a326c4f194d91e8e27ca103c76108e64b8c0ec862b08d62804865890b0d3612f422e87f1141a25a42008a27142e18642be84d90c6219ec10386671379081e24f867b06064b844f1838f1ef625049cb899d04b60d920ecc7610d3612f431590cb08e611ac22e83590fe207644828903121a496c48341d98d3612f41ac87f10c56432c27987610cf611cc235820712d6280c50c8a0f0c7613640a893e70802127c40f881d27e61cc43e0929b137e267c181939725c2250c4f281d91ef5081e34d84bd06b21fc43b0867b0d9e132c31590cb25c611cc235845d0c6236f410382cb100a3d5c4b289fd1412186c15c866104b6100424f8bc09eaf18c48a7893d02a2258424f8962840f081c159914e840f19ec4fe8a0913724f9c1819397103e4b840e2824f13be0c741c782069b7b1d84318835908ba400c40e87b92642259430d865c900b26647ab895286b31d842cf869b0d9e18ac865847308d611749108b9b05ea201498e8d271b7a404c4ab89b5265a0d6440e8f651365404e29e89531dcb0c549e94dbd937e4b2c4cf4805a4420bd42c68b9b0ec21a6c25e84c70c56432c239846b193636f4486896b13ca280c4df825d0c7645ac4a1880509b63abc5104805835a15dc2cf8ee5141e3f6493c838b100936f634d84c72442326c5cd87610c6218ac86592e308ba404c4d889571b7a186c32e88030f824c9c4d950138ec218c431590cb25c61174801881f103a1f043dc865d0c3625746de932712bd400e3b08631062a3d6a3b0c69b0d9e131c31590cb08e611ac22e8911140e28bc31a896f0c3619744018b59223a)) (q (ReplayFast.packedGroup 6 0xbd4075920b0f5a1ec439b87870e26050c4b4839312ba4e6c49681af062216bc04987350e1e43748838eac828716fc0fd9163011610044ab88570ae619e417a895f01d612841c885a124161eb43d586e70f821ee44098821288a25bc283868b028625ac31a923712ca136416a93c88287191436994690f7e069c8e781428a0f215c90090c10c2e2594244896a89cf11542fe8407281e426222cc0df015e2052228c3ed0652034c35a8f98889f45244f44449a5c248841a7420d880e18ac340864f041a000c84c939108ae034c152919b1e81111e5078a131742282221fca1912ca0ae44cc433d8326170a155c2ab17360aac103862b06063bac97092b50c0e0cf2155c62b040e426419d84b5093647a42038681055641f47f392c90b260d3486a84c1098a0bd421f8449288204249ff91a70786463c1f6838b01a6111c317865314b2113c29e845117422662228c53d233a26b447a8bed12a9113e17286a71e06207c2a5941b1a4d11268f484b5055610fc83e849b0c56081c84c833b069a12d47a544478652184c5709337013a1e721f6c65715723102155c4b523d20fb4155843f8c5648b44de9441145628344b490e112150fb631582072132101c34086d908b10aae315820721320cec25a849b23d20fb421f84470892126c9f5881b1dba4f7c4b182ab208e0bd4910444987da18ac103909906762e843e182f528823bd44824447893647a425a862b040e426419d843f27d6207c3e08447288223da223c57713664c9c4d8443f9386284c4fc89e9288224441ee85a1071e15d4075849b12de1f4c12e82f7143a34a482684c1164d0fb651789bf087e28d451d839107d910fe507838f07db167c18a80eb28824464a418487103e17bca0d890c867f2d1402a433d80b60a72198c30d13790cbe18192b4853b101c664429388da025a0f4caf90d210626981817b0b723f340de8e26827f0e3c246405f8bee3efa01dc03b199603fc01d8ccb020a323c0168c7d021a328a01dc03b1946040c02f407ba07a015202fc03b194600c466f802f195e00b463e800f00922b7c606801b01ee323c676805f0196062466c836d06620ebc19f87670ed61b8437e813f00f6462c6534189805a31f401d8ca301ee323c06581e9198a00c466f804905261064674842b0c1100ee0c48ca7053a303472d8d7d09d201240078159038600b463e80d9007613e466c403b8062337c149801b15be0cc45b087690dda0cbc01d418983120a760168c7d01fa0cf20c4c29d19b200bc6578189003a00b463e80d90062337c56f8e5b052610643d18ce8853b00bc6578189005a31f406c803119be2b7c1b6829d181a396c0e98bdf065f0ebc676429d827200b4789429386da0dc414e8cd883d3215c149802f005a196c0078049065e329c6be815907da07a46658efd087d0fb66068049001e0cbc653815903860a4c017802d0cb631f406d8ced07da328c07b8c8f024a032c67780d10e163fcc34e84c319c90fb6024800f065e329c0ac94411afa0a4c017802d0cb60fb4665843f95e62194a75889287db00b463e80ff067b0434647432f805a09c4665810501fe36fa149c02d18fa00c466f842f19de10ac67484bb065e33640168c7d0062337c2178cef085633a40178caf031a2b7c67284bf0526328c3b48b5c865f00b463e803119be10ac14ec41919d101de1bb80e30ddd01760f687ef11563f1202dc29d01a5015602a8d2f00ba01dc71c80e11b86038c710929f00b6363c5d8832f09864a845b28e371c6610740818e312406310a197c05b18d501de02a84e71a5d016e02d80f71b85017602e8e39065e01dc02a8d2f0976503406a432f80ee017471c80551a5e1d5426a407780ee0154697805d1c720cbc2238e33084212fc71e84c91c6e38ec0948cb924ea2d3202ec0551a5e035402a8d2f00ba03dc22e84211c76363c19e8e3d08ee133c1f6846306d60dd41b88fff1c6238cc0d08415083a11441998d9b00aa34bc07b91e901a6040c0828bbb03da260c71243ed80aa34bc5d880f71c76363c71e84770f3e1ecc24c80d31e6a040c62183af1c622efc14e8c6a867b0154697805d01ee363c71d80d50986108471b83770206118c621879f075a244c94e432f80aa03546974181870e451a02ac05d03020154489833c80ab060407b8e3b1c6e0334197930d22e24a0c6218055251d0cbe0c080f707da38e41978e3706ee03742fd432f9c6e363c210842b1c66040c6218059214638c48cc832f25250fb607b8d8f097e049471e433d8206310a0c0c4c31c7a049403bc0f71b1d01766e1805b827206046dc93091a5e046471e92c51c6e10fc033833d18f62ebc5d58e3b089204ec62187170e360eb47f98777221201dc1f383ed0aee017402d879b0b424ca2224c181027245c4984443f86ee0dbc1b98e391c6638c421f90a2830304e465e84d3197a38e406a8421089a38cc0c08d8f005231ec07e8c43003602a48d28b04830332f471c80d5089a38cc1b88029089e11242108c7b1762043c0888cb91c524a7c0c080d3054a1074718801f16fe1bca0c0ce21030e341c6fe8141030208741508507242536c61999176997b32f47148bb11b57034c65fcf35053a1b5a65ec11f0eaa38f263dcbb101c2037c06c8e391c4234bc62bc0d3087b035414c828d083610f43094b7f81522d368b88c42960b) (ReplayFast.packedGroup 6 0x4346cb423b8f7219920ebc14d03ad07a6975823b03d10a8e4b089950572280a0fdc4b301421a1420781fb216a4e841b4837b13ee28142b282b1012e28a47ac94771f1a17dc30286511faa1cf415142b18562134a1bdc4b30922123c2af860523b50ac606a80fb1a890a8e2558e5e845b3984737842f1a8107ee259840f1fb20e2c1ce84b324f203948c884090da602844b689c1260228b44f3861b03f6268439e822d14461b8c1a8856508d64dba116c25d23360c2491882d883f7270433f89f7115217149df89450fc23c3c56d862d143502861588af3045a4d3c00984b322c60bd405093a123fa1b4c235845126dd0286151805d12da097405089e7056228a4579822d269e12cc207867f22b6025c4fb84ab06f628b4369864503f50dee1c683dd012e186c31a8b411446466c2fd835106c22c8c1bd878501aa2fec75490b91ad50ac657983b3045b0174579916305ea08b4a8c830906560ca40d882b1145216d496b824322e227dc2bd82272632058c0bd84b1144637d48ad42b180ba54642cf822d06520cac18480a115e6458c4fb84af13ce0f74158915b2996207c3c38b2306a23ae42b242b186121a1420684b1263230e498f8157143649143138a2c81430174579916305ea4e3415880a104590f562d694ca87a7462433442a39382017602e951704760be415189bd15e60ece8b182f5269e12cc36a94770af620f47c642a380ba545c579916305ea16fc15182b11c590a8e11d82f9054626ca158c2b103664d3a151c3dd071a0174a8b823b05f2187c579916305ea4d3c259801700260ecc8ad84ab054626fc9498b410bfa26ea1d9c013096616842df840d0c9e3dfc9d091fd0aae1b4c4df83b30fca3d543dc91ff0cb626ea1d9c1b308f63574117935113710ac65f882b0875716841c683dd07a90ac604590cf07ea1e9c87f90ec85471b4c82b8933013a1f5202ec23b05f226cc1518e2d0afe01744de82b1164a207a158c23b05f226cc1518e2d00ba26f425782b116460d44a22941522b634744df42b184760be44d982a300ba26f42578787103e5114a0a915b137e12c41bc4241895e16ac0498ec480bb26cc3528af300ba24cc19586090481017617a916300ba26cc579868517864b5c12185b50af60ac48b884532632058c79f84b10a1e456c6fa89ba80bb0c24380805d1fd90a8e11d82f915e6458c17a808b219e0eac4de83b305450eae8b1823b05f2433c1cb89b30b561a9457982f50ae63dfc050915b28ca207c3e083ab12663fec38080930a0e09021d5d0cf08b64e62116d16313820eac0d882f5115228c47b4805d13ee3fb42578a29045a456c20690bb1efe12c424a89e70abe4c6499b83dd02ea05dc74887dd206a3472116c05d1fda28a44fb84af0b5606c421092d1103e207440d87870e9a3b741e989e716460d442b285b91d7208b435789a087a727dc4b68397219e3c5c94483d90aca03941e9854d20a50eae11d89c1201a458c17a951904ba22a44a289f7095e0904258915b25a218ec40f81bf01ca0eac8b88676875722a44a28241096212bc1d58daf0986433a120d3190026173a050c32b0d0a0e5c2cb8cf127310176342917100ba090482e80a08c13458c17a86090d7306c412192d722e23faa304c2f50c1245c48348677a296042a304c703047654648b1938d0962126c304915b25a218ec1d5881e8c1316ac8b1938d0b1612c424d82f91c5a24cc8ad838d01264b44568881f17ce1e1c66b81a907ae13141ab8daf137616c403043ab9382279c4a2838d01260eaa2e7c09d17c915ee0d992d70b6a45c42bd43ab99a61e2456883ab283915ee2c5824308a605040f745078982335a1d9c5cf0fdd08ee283814312c61a144b69163047625bc2d984b328ee1b547c686510c9a1ae45598d6085473d145f5423b92be141c0a1896312da19e44ab916305ea0c54257938d1c5a15fc1518ebd07b20e3425785ab0d4a16fc342885510ae1dfc3c3857b07be0f4c1ea892d06a2023c5e1824325ae16d46fc839b056201cc22983290766050481f828f05420cec90f84c3097608ea151c95f12da458c0a189630a0e4e34716838d0afe12bc4ab83150d0a19e442b82f50c1225ac0aa913712a6207c204857b125a2f0c12192d70b6a0e741cd82b122e2114c88593bf054613dc309457b871a255c0d7857b26ce259428789668c130c5436e85171e16259c49684db292e407a283c50712bd0a2614486768a0f050c4b1896912ae25b428393f10ae6215c8b182f5062a12bc7c7881f16b22c944ae94252626165c0458f4512ca0cec0fa861d2095141e4af814312c625a425985070da6103c42b934f12da1824a2c814312c647f44b484b30a0e1b4c42b934f0026458c17a865b8bf6000c228c40d081e1a14228934d0c5a51ea304c96b096619e44ab8961095618249498bef1fb246441c58e2d07ba1e0c5a081af12ce24b4326922a8bf719342fd460986a20d5c4b385fd8c9a466c2fdd22b298e0c9a283c40f274242d44af896106d23d844b341fba86a2b9a0a1c95f12da050c4b0850712de1f6c283896f12da050c4b0896903f615cc3278957096a417c7cc896509b23bfc496854b8b8a034a283c96d02862584252839112ae03ac33c83151ef216ac88c8f8f12ba4b4c40d905f0d161a343b68964828712741c8840112ae214c42a91630386))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac46284a102da22ea004c88d0012029c1e482d5005600ec0188d790d7e008404983ed1f02213a1e4c02111d5029e00482d5005600ec02380110092012c05383c9118a024c4288f0b0346147c27488b68793029c16a83c911190fb6015803b008e00c40168049009612cc9198cb5079a35940908da88793147c3688517005600ec1e4887d0126405c42043c98d1200ac01d82d3113e2274049861d10821fd478584b310ca20ac1ac889904c219044e34203805600ec018802f1c320f3470d40a7801222bc16a80a702db2234018802b096635e2053c7db014d059e0158031212600ec0168ddf022a0f346b240a7911a0b54024804b29ba344c44980a729ba0124023816702da1fd4126808b16d20f020b6c86d0e5a21c20b3c02b007600c4017802d009209ec167853710320d5c44f40a78092012ca6e8d130d0619e40068011073e029c46688b913b6231c4648617071a15fc7c2881126ce06a42e640a7a9ba00ac01d8031005a029c45888b506ae359404980cf10861fd443340a7801a00441cf94dd005600ec018802d014e22ec46983571aca024c06788490fea21b2053c5b329ba1a0c82090231fbe230446f85e30c3a1eb42d38be716922362004c00900430b54115400988b60b54015803b061200bc0168049009622347c7881f103a206c3e687b900120fb40b38021014e0f346b68e1b04fe21d41fa8532814f00c4017802d10321fb443a83f511c1008631885ab0cf60b54015803b006200bc01680490096141c299925107ea16c45d180a7079a0ddc5f98e191032063443788250af20082053c031005e00b47508d6d1c3610ac51e4021805600ec018802f004200b405383cd0792359470c88191d92036c101816c8a0f012402584fd0a6513a61a7927118b50fb61848f8f103a1ee42d588a30c620fb430b87fa87db41e446d40099152143c44f845b0012228a0b3c45b114500261848f8f103a1ee440f87cd08b60b54015803b008e012430b850701a200240fc824d00aa07fc3ff40d18b561fea004c2d520ca0ad418486390a1e13a4015803b005a3d248a992510ffe0f3422e80e317fe35b41f6827f02ce381c94b8e9700121d9c5b040098bf21c9400480d082cf49848ba81668a0f0b547858507108114de73383cd1cc1141e015847b812600ea22dc30905aa00c4015851708f635e4758845b103e206c5ac86e50a3e22f411588c3218218742bc84eb074e068c458447b834611ea24ac47316de316a23dc6a5086212e4008804b08e641fc28f834e88b73f2c7c788be885f098c687442d880e2ae21f0ccab1c260f3470a42d585aa10bc45086db11510b5621782d507c210b422d849b1f9620743dc84bd0092228c23d82d1092a3d2444644958d02215c1f6c031005e0034008802d25d2224c4328b91267618441f6447b9f9620743dc881f0f9a00bc01688c310be21dc30d92e9119e51ac43a82b52676195c3088ab8885f22341f082d5085a1a9423d8475085e10b416a83e108b6228c16a83e1085a11ec7bc82d507c210b424d8fcb103e2d6425e8031005a224c44584071722417c20f889d067615e4844447b9e922264258889288b71b6436e88a11152126c7e5881f0f9a11ec44c8b8d11263d2422d447b8962223443b8892885b10b436988ae885b0f84216804909fa11460258534885b1b5445743e1911a0b5425e849b006200bc1f086db0daa1b7444f85b10a1e143431788af1152228c44e85ab0d4e15e440f8b5900be0cec84443e185aa0f8436986d90936011c018802f00922e3423d88cb11ba239447184510c8e3d9412a850d103e206c2a885610a222d6437288d72636406c216814d05ea07bc41b447b88f6215c2d08047006200bc02488af1152227c31d85730c3e1144323920504aa143417a82fd0aa21584288882b1afa07ba23dcb8d11250f8616a84bd07c211ec36f88930c5600440259099055603fc224447ba9ba12d446443e187c22282216cedb10b90f8616a842d084212f4008804b085e102436f862b288242b422488af01fe3d949448ee7103e36041f08312885f108425c442da9ba227a16ac2d50767011c02486d500961b4c91e42d585aa103444942d585aa2234018802b005a12743ef88af09460e44018802b005a3d94200881b1ee6121c4bb812109964ac216ac42f111a00c4017802b005a0b5447588d524f23f6421680f10abe132c239846b095e220c5b988e7119e1f7c0aa811510ea3374967835711c10b5620688990062223401583b3232249e4078842d099621f416a88091d8600c4015802d092222dc46884ab08f61f7c5b983ad022a03f460542d5a4f203c4216887d08e6117444682d50ffa206c24888d111d218d49284491862a516a16ad27901e221f48c8888d05aa22dc2bf91b710c10b5693c80f1085a21f47ec838b01ca00c401583b300d60c5416a81c710b510b6a2b927885ab3d9440e863b005600c401687df0b5619e4265887d16e60c543ac81150d161a3456e8cdd1d9210b416a447b805600c401687df19c63a7c382842b29263a8a22dc59f001e4f9c550881b11621b9442c8edb254e0014418887f05ea022c0da83c1069a459a228c647249d10be36c86db040e1344024804b020a488429b440d88d630b21fac031005e16c496743d181e249e21d9c3d11d490da631891ed20750ac69a58e9b0232) (ReplayFast.packedGroup 6 0x24129401980120062018c00900a500be2d08352805b04b4681402b8232325a008c5b30ad9003e0a684ee801b3acca678ea68013003401880110056002444683f31116215c016887d1152187c0178893095218ec2bf85ab0d4a4814007806b1d9d00b6454802f112615fc2d5861f05f200b2017d1e91ef22262015c011001a00ac16988a9114215cc2cf83ed10ae2bcc40b802d10ca224c32b846b085900ae0158b8d002200c4006800907b222a443e88a1112615cc2cf83ed0c76215c016800f1da20c248e3402d8c7612b4902402b802200343528047005e00ac02486df1152228c45086170ae618c42cf82d110ae00b412b800f00aa42ac92c8309044500b643e803120ee098c43282b9005600ec0168d9902423502008c031040e004443e92e32882059c01882070022012c8af8309001a228c42b882b27a62282025c0a700190046315801100960c0c95a84492385059e36c8166814f219443e8155114501ae0d882430b6a40c2018c0a701ca003400480311152060c206889300d6226424b888b07e60954450406b801a060c20688930c7600c445480e500120f64023802f0056012c0788fd9232221f41c5856b0abe223403583fd062a306c3c4881b01263b7442087e71076089a0c1c183171a00c4454849b0306080c4508573001a167c35288570c3e224c31d920515e603c425c4203801a00241ec83f30862145c446888b1126227c1c6863b0f95060e00680311146126c4548009030622841f9888d111616ac7bc857f11324a9407880a0830700c445488a30c2e003431880090986130424d859f0ae616549f5403181ca0034004803109824b54826820310ae20ac44e887d05ee13642be888d04ba16ac694838d2432222a018c0e5001a00c40168207048e115436c86db1126228442b81831132095624683911119060e006863b1146039401880f108a221f4256815504ba06fc0c142478012081c023804b09a603ec3508f6307f9080e1818f908307219475c8840814f029c00484c3014e0024015802d09822e9a053c02b005a327c0068009006200b42648455099a01ac75a400d915e0ecc006400f85fa20aa006c8af001a003c0238049014e095412394dd001200bc015889f11422194420816503063e544469259012632a20c1c04700960ff2053c3230305003e0068203001e0bd418380a729ba00bc01588a9113e228443e886510ae136c2ce83ed15f621042dd905508a6224c11780bd02b62264a7288a2814f1fd4015884108f62232007c00d0406003c57987f529ba22a444f88a110fa210444684db014e15cc77f8898814f00ac01684b32739003e0068f1b040600245798049059200ac016800f10e621ac04b91ab09862c2a007c02f005a353c708827f1c8d00363ed8009014e003425980f71a15003605387db0b6600241f982030d06011c006801100920e7c07a85d716a21fdc17482d5001d0ba6017802b0646088a16ac00920321b442e882e8814f1f6c2d9800907e6080c00680110092029c3fb914106f60e7c5a8800f043f0b247e940a78fb600241f9820305aa087c1bd8fa70ca23e3419394dd0d060034008839f1786228c7848617069e231c05389da869f185c44c888b111a0d647cf421f8012130c10f42d5801200ac01686d1098636fa10fc02b005a36fa007d4dd05aa003c47088c3119e087c731400fa9ba0d3c45a89db105e22c400788430b021bda1a7c57f092e0f1c1fa834f108a22e495987ad28fd0d3e26d84970afe19f42d384a51e9a0d3c1d1886a87eb19f4015802d117e2324438884b019e16bc0498abd1e990f1e1e38845035620c21e3c02b094a11ec1a7c8472082213216ac8d511a620d445d88b3122e21b4424867903560e8a101c2030012011c025921907f9080e8b694dd0092012ca23853282cf00c4017804900964514115904d0aa20f1a007c9db019e219a004c2d50012080c450800f115e10bc454834f02ce222c1e4c34d218a46f20b3c03100560fd444c888d1af20f241ee84b11d42224c0b3842b097e3aaa1facf7911190d3e42b88a1113a35f41fa842f115222bc01880110056012c4468d7909361a8c451845b11160d3c24a445ba19e19d21fac02b007600c41fa882a885f00ac01d803125aa413442b8d7d105622741fac1511c0a381c1e6888c87db187c42b421f843e213a1f0d12f103d080e44682d50012080a10fc8e102ca21d2101c21f04060fb210fc031005635e2101c21f29ba00bc0168247085e080c0c1840508b60f8445f8d2111710f86015802d07c2024c1fa80cf18e1116e018802d1096211c4228357019e3542101c323108210bca6e889f04062232217c865048f1944190842e843f091c10f94dd08b61146024845088b70c240158645085e0c5c23d88688407059410142478612087c0c18247109a43dc22d84b5108d116e184821f03062114a6e884b005600b4396884901e23222123d4dd0092012c32c85348307060c1238bf4843f087c420831110f9087e1848683008e00bc01580490446060c12385bb043e15b21fac86b02ca2322004c00911190f86018802f00560f821e4c02b007600c401683f48013002416a8031005600b401d83c9025a0fd6a2a8d6487933a4c1e68e8e82db125c68240a7892e220441992c110d500860d592b280130b5400480310056126c6bc840d1172)) (q (ReplayFast.packedGroup 6 0x9401985e90a8615242f1801b075a011440a87930ef61e941f3814108ce0f5c32f87b90f09050626e84db08560d6a01bc421085600da021c14109ba13641a184df09b2010c1b9836d179e2f341018b99028e2cfc0b580c50e4e49f438f8b6702a6073c3814147800e2bd4086811516364b145664141800e2bd43b7872b028e2cfc0a0836b00860dcc5e7816f01760454566416f800e2bd426f84db073e451c5d994cd170505060a38b3f0ec6007c022c00715ea0094019810d022a045c58d8acd178e06145cc80af008a064c0c5818f17662e0c5b38141051e0874848416b800e2bd426d837306da2f3c5e680c50302122493e8b83176639545b341478ece007c09dc00715ea009426f84dd020603dc5528b1b00ef016406586e0800f001c069406389ba136c1b88062807f0ccc28291a9252a14240a390350ad900de8518bcc800f001c5e5807705320a345438bbe800f01dc1488bc7000e2e0c01b8bd104f6137c26e84db09b20dd401f818b17320d0c3b787670e561dcc0b78205159a1c241bf8bcd07d20d6a03bcbb304f6137c26d8007170606340b587250e2a1c9c7f9803f17960e0c09d8b3f01ee040c58d8aa5003601dc0d281a1173229945b3407784f6137c26d8007170606340b5872b004e00dc5e880311ffe027c03b8bce827700cc11e813b1732027c020c1a502cd00fe13d84df09b6001c5c1816b0e4e1da401b8bd109ba13641ba8342800f2a1c14f82a7000e13dc309840701a9001e01b8bd1052a2ecc26c84dd053e0a9c5438bbf17960dd41a187690ec6007c1508bc700662d9c0c88007167e00fc04f80450052047c06a8bcd089a2f5201fc19b1e2206045e68bcf00522d72003c03302062f4c5528007186e027c0c08bce806f010401b8bb3150e063401f8b82808309ec54384df09b6136420c8bcb007e2e0c0b587270ed22d848c28bcc807f0a7c15386d6806f2a1c62b4033950e00cc59f80e101be03645e88bb315ea10f40198b3f01b22bd40708bd10082137426d84d901ae48742108419179a1dd45e5403381ee2c6c01f8039006e00cc26f84dd02062f4c552805901a62bd406e80cb0e162f4201fc039007e137c26d827b0de62f4406e80e315ea2ecc07b828d052a0a6458d8b8302d61c9c7f98a8702062f4c552805924da2efc5e546f38de62bd401c80370066137c26e80f702062f4c58d8aa501960164385c6e10df249b4382c41917951c0e0818aa48def03dc58d46f3808200fc54384dd09b603548c28f3508422f341ad87790e561bb45c1829f0dad1bb626f84db02d609ec06946d199aa1b44094812518e11b46642812f19f11a863138b65204d04466d081110236320a346c2a5064d0f1e9c98589078d1a262cf85a113f10b1e58687eb1d31082610480cf09560d5c1634677a1323d0466d4675896a3cda332cc1d181a0454617465b862a37da320c311072212940758eff0bde178c2f485f126a501f618a807c8c1f1344305c103078118262588b1d23d1147608183c482eb31fc60a81bb0b6a0c7c1cc81750031127625094a6859305445eb8c3f127a038c15f941884574f7c18a8f7c80bb017436786d30939017602e822b1376147432287f5059251a2115c6090b7601743fa89b329ca108427e919301ae0d5c6b280cf0e5a263202ec60b138201743fa904d288226fc304822b1f220bd44dc89570c82183c47c46419312100433e84d917c21d0c56b88f68c1f4abc5f489d28c171a2424e4609a0aa26d224ec177138201744df83a10939152e30f861712d512764d98f1d136a12744db4177880e11ac32784b50a96115a02ec05d02ed12de315869f01fe1df20bbd0af03f501764d9860902ee12cc2e28353139e01744c5435388d6034c25b405d92ae0ae412d86170d120174a264177895605dc21084b328ee1b542fb864d22b23e8c4dd41778c12182c4de84ab08420e341ee84b306a63f6406b817713763adc1ab8b411ac6033c4c741778c9a05dc68f460b89661712304c5bb29c917f623880308bf7021c01845f98802127c7b3417382ae15a498a81731da5177e18a89be8baf0aac25c449181ea042a107c49113d9053e30c85710c62207c40e8b590f821ee441f92e509da50a4558932120f210041ba814f162107be10781ee8b9f129c50641959e5206540fa4313862627a22e6c0cf1a81171e075825d05f2488c90545af8b8a13143fa45a789360bd4952457b848e42a22a6c24f00a914d630d8631209d14ce05d8b568a430f6476192bd099d147e1a380188a2f2c741bd4009801248da283c0090c1d13a600485de895300247a2449580123f921b1c00906c5122600491d688f70024290445b80121222229c00920010fae00483ea836f00240db445180123dd2224c0091ee108fe004823e885f002468c40c980120322216c0092661103600485c687eb00248ec43ed80123bda041c00901050f1e004860a870b00241c243b380122ed21d1c009289d0e7e004928a86b300248d7435380124d3a1a7c0091881030600480c084eb002413a42e980124ed216ac00928090b4600493be84ff002498b425780124dca12ac0091e09094e0049318848f0024802422780124342111c009243d080e0048ef88307002485e416780123eea053c0090fd101ae0048fe080a7002475d404b80123f02024c0091f6d011e0048f6e8077) (ReplayFast.packedGroup 6 0xf401c8462806f04ac73a403381a6002c7468bd9197e03dc73a812b1b3d002e3aa8037001600cc62a80ad09863a0a019c103006d002e01b8057006600fc00580d50842018a005c0451b3e016401f8e470326002c712804304063a0a031ce8906e200a400d8e7b1c8d015e0818c54808b03dc01b403f807e0352021d1eb1cf100fe5ec86a1248500de01b80d48017391c0c8800b1c0500de221844d1cfe375c00e8e8906e2375c07084212345007605480a3003a3152019d2a11cfd00768b88cca8017391c0c693811c21000601b8007054a000400e820300162e5c54281a7258e2efc14692248017007401f8aa3028e00cc56580bb02ce06845b1800b00f100ce02280ab09be136c02b80750dfa1c84394803316c64e040218b808067137c26c8032808b070c0e7916f16c500fe1c380ff073e12240d380bb007e3cf40228b1f02362afa022c415083a489463a810f14f900fe20a841d150231d4166867116a900761c3801d007e011407f839f09122c3c05d81211581011602284df09b613645518b3b018a06040b38b81030e06845b181cf02a61c74392807702d22c640fc81ff241a2b2a022c0450912080c59b403f803a00fc09c8387008a03fc1cf820301763202022c203172d00fe26f84d9015e00fc0c78045039e002c0a987210dfa018c03cc0ff1631018e1c380ff073e02ec052404581fe0434548403f870e00fc53d8aa315320e7c27c917b028a005c5df91d50cd60fda01fc0ff007e070c086916f162500fe07f8387007e2c645898045073e13e48bd87270176005c7f98abf23aa0e8403c4045870e137c26d8b1916260e7c9c080bb162a2afc021c18b008500fe03b86f924a900761c38af101fe0e7c2448ae301762b940878abc8017137c26c818f039e45fc16b4001854a00040058203003a041459b401d89be13640c9813b020a0a5406580e3007e00740e781530e4622b201fc38709be136c0d084f922f64e048b78031002e2ccc0e180bb23aa009c1a08ac1074245e200ec105165d002e06f800b151e080c54f801d00c62a748ab80bb151a03fc0878a90803b1c9438a823c8017037c00d80a90016007401f8203018e2df40c68045173e36c45d480ff02262c5a063c0df047a1c5438b87251fe6018c07f8b150df60b5c59481c316b60e84725406383261bb2022c02709be136c1b880630dde1084395918301ad00fe0058aeb04062bb40c68a7f0036037c26f84db047a0a4438a8afd0e4a0ccc2828169235207e40ff8533157900769c0801d0152137c26c820322ae02ec01f80ff008a073c0a987210dfa4954052c885157d0116563810f162d00fe8ab80bb27022b140878044803b080c0a0400b8016061c0c8818d018e4e040a0838516e9002e00582052702106405484df09b22dd41019157174a02ec0e78ad902a6015c8be400b89be136c20e841508322c0c1018ba501fe2cac02c800b034245bc0b381c30176029456c400b974a2a2c5ba816f039e0c145ee4001854a002c00e8001007d031e0c8819316b62df40f0916e807f043407f8b1480030a94000801d007e036c9c080c70282043408a817f02d608f20bfcb17258a2b1a0b5c7170e3e03fc26f84d906da2c5a063c0c70bba065a022c0ff162500fe9c08001003a080c8ab814101760d6c01f811716d500fe054801b019a0ad426f84d9039e054c38e871f00ee1cec11c816b022e0114544803e82d705ac100841915b105ae07f8b1e808b036c022811717b505060c8819316bd00fe01f8b1e803b002c000810516664e045978191003900fe1998505007e46a403683b51bc900769c08b2f09be13641018b37039e054c38e8077019500060058387153a066c0008a95018a00c2000c29f0272002c54e93811532064400e8a7b01b605ac54f80c70bba065c554827d000200f40518a8d02fe079c0ee850b0e3a2abc3b9814082d729ec06d80af008a0004557827b007d000626e84db02d62abc1b8804508560004386416b86661424529400b81b60a9c392871502d6002c082823d1529002e153872b06d6002c065436da66a2c4a065c0ff020a2c3a005c01b004a137c26e80590196002a1b5c2a70e4a1c5406d823c82d7080c54f816b06b62cda0b5c01b070e031401881a116be03dc0b58b1686b7043407f8b1683bb177406384df09b2070c0ee81e102a62a645978a83003602a40228b7106663ccc28283b6854b2aac152820317390a9e0c6835a854b0a9c152435b89be136ca6642a7854e0d6c5dc836d0e2a1c5c3928ff306d50db606f823c86d70d6c5dc819301560e1c26f84db05ae494c5b681c30342486c0188b89017605a40ff8ad286b70e1c07f839f09122c8405d8b43021e2b4a153c0ff16410a960828b42853f106455a42998c9e3e6214ac10508322d2a148c02906e21162102c419171d05be15280d282d7016401384df09ba136c72a80cb26d101de012801b09be137403b4147820a2cea09dc10515290116012842b00c5010e0ff8168806f04240034033831e054a003c033006e1bdc019800715ea043459f812509862f5201bc147167d00ce0198bd100861c12019cbcf008a2cfc01b816b06ee00cc09d83bc82d7006c3814045979e001c57a810d16362f4c07e8aa5008a00de0218bcb000e00dc57a4045800e2bd408b8bc7021a2c6c08a8acd030a2e6408c80b106ee))) (q (q (ReplayFast.packedGroup 6 0x42341f181dd052a04a469c81e51a7634f46088d3706ee006c0148f390066063c69a91871a35079608b8e4f188a3934724801b075a079421589db031e0f048c38dfe852b0f8c6e68d091b8e37246138dcb0856006c1d681e513b623f48bd83c083bb03fc90a41299a4a045c70e4123868a0f0208dd101011a000c89d80d70203048c6c893491b8902363698003011a12d416582630ca2492406a82ac811b1b4c165933305fe1b4c165912726660bd4072800324923e84080905b0da61b547de82cb0a5e166c2af85510b8a1b3c04681291b5a046c099811f1921046e65b811b1b8104a695d8cf3207a185c2b994bb1022203c3e087b926d6402c528925d07860f642e0408d8da61b547de82cb0a5e166c8cd85c50d9e023495d903d0cfa250450f89f3121625a426d8391035616043d78eda811b1b4c16586d50b8a2bbc6d69287141a25044f984a503b900d661281151261000e35d8321006a023400180d30da60b2c158400386421b543698fad00060c84046803506461aec26880d31ff620b2046c32322960232092cd871c3e0494692408d806a0c8c19086bb0daa1b3c3698299011a04a4148c24f0596166481e925d0522125c93c92ba825304f41918128811b04f419186bb0daa0234094c2ff232a051a046c0350d76023493c83210da64aba046c299006a0c8c19086bb0daa1b3c3698295207a497424b8fad01a6355c0468125025231e214ac2950642034a14ac6d50646093c14c803506421b3c369829518e50a6626584cd006a1ad408182988537093c2cc92bb00ee12846cb8cc3024234fa14cd1a70782364c341804b177d00d607b8034811b1b4c367873d0072152c22285a31c16125c973854f0356240a01ac6d506460a6407886830d760c84069824f0da61ad4173829b0f024aec01c8077094200d41278781168a0b2c96e8fad088a064c7438003011a08c46738093211a209c22f8f3919410a6e14d86d709a10a6617380f106460c8428386b50d761a0c36b86cf0da6134414d80d3052f0b2c64f92dd255e0a5639e84971c150a466608d94851b36548958e6a85034bcc4ce427d863a2cf211ec4e1128d08e62cf861b223a05443de8521187d08d60d6825d05ee08dc16e8a550eba0e342d08234846f097488e81ad05ee4f6211ac2f7000e506a102c39d0031080636a85b30966145c7ec92790d9211c41ce82e3003a0c9a0ffcedb120d05ee75c817b18924a8499541fda166022c56141f18b063b320f3cd7b1409077688b8cad03fa32da0dcc4c719c106de2249324835f0b445df41a7880e31920cdc40716f2034a0ccc6310c3615dc2fc937726d650a432e8237046a326a0cbc2e10ff1007636a856b0aae13a4228804d0132007461a41919f7203fc970418d88d612c48f4840f006e03dc069836309a1061e12d828080a703c40294181894a129c4fc417f86523f2419541478206051a0b7d2af079627b20a9ce87094a4aba0a3c15308e6051c268816f02a607b48f8817f01ee060a0b7c4cf028f1a1c0a991f103da06841c381b5279614c432381f3028e05bc269866d02fe184417586710fde3cfc67b8c6104a206e419682af089603520bfc1a10d0e0f4a0b7c387034210320b6c193031a38220b5ca2b29aa173a09dc13b088228fa0a9c1b5279607b48f881530fde3cfc0d0918728f62eb402f415383da06d49e587ef23e23cfc0a94169940227cc506872d143d051e0a381b50c9a19149e591f10a59051e0da93cb028e47c40f687ef272a3e5c8e58153a95a14b20a3c7ef0da61b0a008c683002105064ed84ab146d04ee25689da825714ac12386dd0a5204aca19413985c636fa095c52b0819044e2d983c681970e5c22940c78daa1d5a062c1a51ed6521c126840d01160e0ca28407b8fea25144fb8651018a2f14184849b096a01ec4f3838f138216cc50286410ade06bc0758401093a4aac39a40c5896a01ec4f3838f0fea03140638a5b1296272c2ba85a3093a1eb43d88fd11a91031e3fa894513ce01ec51485750c822702062ca6b1492253c4e885750c8101ee3fa93070fee0bfc127807a815f0c1c8b1800a815b4a4c28640ab9ade12e2054c20b049d02964cb80cf13f5028e13081af0b52059480e87d70ea21f4409086e880f315fc1c7816c80ef156c5004075819a10a2031c27b1f59015e04581b6808b06cc0f840438ee247e201fc2970331009e0138340807b0ecc10184ce807312d414c403788d6139a012c4a31dd100761c491468017007401b801d004a3a0c0058d4f024a130c7464025803a002c6a7803d1b3e009405b812119950096012803f097e0072012ce8906ee002c6a780dd007a367c0128e8b0072315400d83ad015a4a3437e8a6f0de2061c018846308560dfc73f403f803a00dc746800b024a353a01ec0f7003900e6081801c806702a493b401d8066002c6a78dd701b20074745803918aa00f420c84bb1cf249fc741403d9bae002c6a784d7007e4b1401e403f8016245201ec10d1b3d00e601c8dd7001604346a7403981fa367a019c00b1a9e375c08c8e8c80170354019800b281900ce019803781ee367a019c00b01aa039479b8e8b0066002c746847717b2040c62a8f35006e2efc73c83af13b900de0058e8d00b600da019c3a100163a340198e8901aa3a2c23b842109321ed43db8a6f0dfe00e494680568073) (ReplayFast.packedGroup 6 0x21dc184919b1335019e7c98401093a15243dd4039805a006c00186d300de04041868261021e046c0338039019a01d4046896280cf27ec0758066823700b43698003003601bc080810f04c20c3493c835301ca019a046c6d5021e023401686d30d9e000c00d806f02020984186861701d6050c850408d8afe15cc2bc808d1401043e3698003003600b40378101061a18dc30b8679019e01d40878f2712c600be130830d005d043e01686d30006006c0378101061a033c03a895d005a0c34067807504c2185c00186cf0afe12144b1927901ca02848504101820226dc793835301ae26c44d989b500ba12ac067832718c63562080c095136a128406780d30596255c15c8d3e812b034c01c406f805a18dc33c801b00061b5436786d30936130426286bb0d6612d435b84b300de26f44db89b3136a15cc2d080cf208210044d8872d13760b2c4ab82b904b602546318101050a058c68f80ad21662bdc18380348203255c3a7874b0f8237ac7e683c91371025612d82b90c6e185c33c8de3176e17d2037c4b3096a00b400d830d00de02944b18075838e1d2c6f1406f84c20c3425a802d0c6e185c33c80eb00ce00be20093ef005d019e016861700061b3c8c6857322b64282017c49d08024fb2016c01b00061b5436786d3133e28b44df802d096600ba016c6d3000626fc3678a2d0036267c36a8a270d0627d403389e507ba0c340168a0f24f23f641a980d70aae280c25580cf1ab235ac67584cd0e7203fc0508c6e80cf1b4c3678a2d000626fc00d899f0daa3c9c017ca0f005b09845138573061a03ac2a590a512d5006e03380030daa1b4c0168a27260226f450086170c6a00bc03789410b8a12f400d816880df00bc50687a904ba25a2017c4b31e4e17144f1894112d215fc9e3402d8ca2000c36786d30d0602542b9802d0966103c93c84091fb23c9c2e280e50abe01bc050852f05a20c24309854b0c5a52ec40888090f823bc401789b3136235744dc402fa142523412e892c805b019c04a86d30d9e1b540018573021e01d401689b7278e258a016c5a30ae619e404b865104f61a0c08089b5136618d4250840120820e4401789b10b6e255c01689b925de010c08888f70fca203c0d485970116170c002856d045e0bd4455402d8c5a0d34770858f21aa48440568255005a486a088c4d900861bd2080c573278e040203aca0f00ea26fa087c5730cf2025c0878a0f1406250c4df89f5094216ec19285c5003616841c88a21093a136c3d687d903523d4a087c09704f6043c2e2801b005d043e49b8933127224ec1c8849d0dce043c496402f805e26ec4ff89f114160e4424e86e712ce043e40992a6805f185c2b9859d005e26dc44b889513f627b443b908706ae1f247aa845f0dc61b943f2833d254e4ddc51985c0805f36240878891111e27ac8ad802e821f136c2b9872d080226cc815895e812b019c04b86d50d9e1b4c04a89450b8a12cc00d892a812b1b3c0338a0500061b4c5168635138225b40fd825d0c361ea4508406780061b5436786d3096a1714033846b1b060d4404a810f128a25b40fd825d1422443c3ae87871d5a27da087c4b508d6360c1a8810f128624b412e92a705f2204440487cd1de2180c49f919b06120b6407280eb0cea24ea087c57306222bfc4b5861703d209640d3862d12ca043c4ae8adb12bd043e7938963020319044af40958da61b3c36a800300ce12d42e29301128225a49e3857f0af202364f1905f142d01d632089f480cf12d42e28933137e26f44e0895700ce08bc119823111ee01d425a846b1b060d4430b85a30ae610844dd94590c66180c37189b70f921f3c7aa87cd05821b947eb87e510063e1475685c1012a197203ac039096a11ac6c184070b8a194434185b706be466c24a868d054218b4a56909f262a026c00c807f158607b407f92a280cf12d42358d8306a200e43418957080e171449989bd0b4615cc4df86510e0e26ec2db835d233626cc346929f0542024c31694ad213e4b340ad809b196209c465240359e2a36ba016d0b301160f041cc8395035d006e97d8eb902f618b47f140038006006c15a8c29159e000c03a9126800700b400d80030d9e1b4c0698035275a019c95783bf09821e7468091710e7a125c705810b07920f0417a843f06763b5a033c4b3101500d601a86d30d9e1b54001801b0936130425a84b301ca3eb439e8e87255e0e44151920b0dce204c033896b0c3e001417e92e7121a141c7054067a55e0a8c39e90411c1603b407e80ff242a048c00c403581a600b400d80030daa1b3c3698fa11f5a00e404b84d1258a466c07e8297018214b2016c0d30006131400d86d301ee202c01a815308161b440168c8c8037006c2628067224e03ec999406781a6006c36982cb0006131426586d501ee3e6c405803500ce158435882f30c22115c768829a80cf202c7cd86cb276e193c0da829a806b3e6c8a5401b811a006c01a806725ba034c03ac0ff266500d600d808d000612d401a8c931b8a04b406a8d08806b12d406a803480cf006c04680031b4204446c8810f1975006e04680030036019c25a80d520d20402033c00300ce449c7964067a0d2006e00d8f9701fe046a019c0751cba34fc2138d3680530e241c384d08037023425e910102360354260917120ba06ec00185bb00ce4cdc36a86d30926)) (q (ReplayFast.packedGroup 6 0x3a6012801f0002039c072813f0b3e405440e84010c7619ec31580430606488496489de81cf18ac131832e8003049c08889b1288223dc315816b136e0e3c01285750db226fc4ab861b0006270c318859f0cf621e443d801f094e4fac40f881d16b21f343e087450f7244744dc858d2442053c4da813f01ce03a400085f104be3dec49981551d5e26ea0aac61b0c62180c280937726d650a432e835503160b047a8400182d6049c4db80031386009408889b1003e255c33d859f0db226fc30d838f288223dc25393eb103e20743a28b59223a26e4910814f136a04fc07480e70802081c318887910f6100c80384df0dc21d9c25c82f51802117c1a18001020a13420a7c2f50c56081c00186810cae101c84c810501fe0424309833b055609648a88f8304f2139400081cb1845049e36c800302d65104093858d02f6053c4b58a0f21c224320a7c02500065104093858d02f6167c2b7867f022205ac0a7895d12ca23bc4b1831509b206b41c78ecb2075053e00180252882049c34c858d02f605ac315818f1052209c48287c3029e05520c7d3d3056e51ca0bdc96f12220adc50e412782223b040c78003288224440d6896f04ba1b64517861b02d6284c17a862b040e19fc00f86db0d0244143ad875f0dce05ec5038657080e426408280ff177e0aac8a88f831e6213941288126831f3b0417a944102d6009436c818e822304440128003288223dc2bb92e112ae1b644df861b138618c42cf816b136e129c9f5881f103a2d643e087b9223a26e482f84b9020a5002088c025288205ac36c92e105ea04440c7c3151dea258c50793d31209044633f8003288205ac4b78911142609740d680eb046e287482f816b0006284c50384010db228bc31a8025288224442bb861b25c20bd434489f907221f1408884db143a28941a68629031e0534163418f8c561b6c10390d5003e51042c986d90caa4bec0e2834d242209546c5416b800605ac0c781910625063e25887f082d705ac0c780250db6000c36c8193067615d413a9441085e039411180ff068e3d2c108859f033207ea108c96f046a24420fdc59f062a46c4a414193803e1a041328bbf0fe212c426084c5031e0e8413a9441004a007c36d80030db218bc32a8a5901aa064c944838b033231dc047821119fe0c240fd4211945e281c5128b4113f107ee3c489f512be26cc9e98900833336341ee89f912be08ac4804193802e03fc91091d4831f126c3f8416b840e46fa0aac6311eb64f3418a89b2804b1b6c4b486db2882242c01289bd000628ac18a93df1fa2208ca2d89f2804b1b6c0018a2b0db2289c318801f04f6510418182751736242c6a68a0d142e4f840d584d90afa207c5f189f2803f1b6c00186d905ca007c0aa8025031e289c50082d312d205ac18d87c7019e345440e418f803e2e6c36c8003263a064c40e818f0f72286421f81290cbd064e00186d905ca009498e831b1eb5063e0128155003e000c36c82e5263a09d440e87b90f2e207c3e08b59103615c433d81930c324b9497a84ed156250a483c896312c2063c05982bd0566100483980cf177a10da0c9c96b1406283c2008dea804b000c36c82e50db626742cf8155132a267c00f867b263a254c012899904ea265c80a8401008620720aac01f02aa064c5cd89988327055400186d905ca1b6c4ce899f12a600dc4cb8193094e4faa0c9c5710c36207c5ac84eb040e18ac84d4179842246ec92292f1057e36f20aac0030db20b9418d8025006e007c36d8303040e18ac203909925c23b040cd833b02f215bc22a90d909360aac3e380e5103e207440d8b590f821d343dc8f7302aa289c974896882ab4c74172844729da121c2f285f309d60a1c44d8a190f8625940cc8a14804b2e6c00fc6d900060b9436d801f24420bd40c98fa503f60554012881d0e8a255c30d82b904b609da012c2e502aa4fac81d8f071eca009401b89b483f7254c36c80030db6007c91082f503263e94a2089891a4e3b94172419385ca26fc4cf8a270b3e4b2c119401f80061b6417286db003e26fc4cf8a19144e0c3ca5e84d90b3e207c40d8edd032607ec119d441121907ee1ff941b21ea0e2c23e80e5245d064e00186d905ca007c4df86db144e267ca5e881d1432098433d931d152625aa00fc0030db20b9433d931d0db63e940fd8abb042240ec8dd924525e2207c40e819307b20ddc059845d16b24b9419d801f0c5642b484c841f1b460ffc021823304fe05544da9073136109fe43182c28467000c25c860e83f726e429e899883d32c0451041e58c960a220eec0030dbd06ce18a80eb05bd06be18e83e107a9069e8fd84d682f718d42009357093905ce18883570126333a0b4c61b04ba1ea20adc03709662752094c6190c362592091c61104ca09fa08dceef2995043e0b18e62820316ec87f8b08811b06cc04640958c5a006401d8347083e48442fe408d84ca05ca03acd331b8a046472840378962034c01b406f8a5a1934a56403980ee0152016c65717f1006e02e8932800700b400d80030d9e00e44e089a10cfe18dc4b681fb0c36284401780951409019e2358096807300b400d80030daa00e44c4899d012a265403384b31326265c1c8849d0dce204c953895280cf02544ca89530c6a15cc4c486170cf23c7c953825d102220243e68067132e49e407289932142) (ReplayFast.packedGroup 6 0x194400182250d7e0c8c00680d709aa350c134400d805a0894328864f01ae1afc00182ed0c9a1914108815507f213241b3800d0596054c0194155844a194432780d706461afc00182ed0c9a19140aa920d0596133c1be8d791d0e08b20aac211044a0c8c35f80030ca21934322864f0596133c8a5837d02de35e47438154805b03dc01640a5859626747d685cc805b084411286510c9e035c19186bf00060bb4326860705e6025c01680a5094236d4006812119de1d0426742f3933a033c016cd73094241dc0164229933a250450f816513e50896179800305da1934322864f06be16ec0dd8faf09660d6c112822902c64b1482d822b009a025c2a38363943e27cc7318a0c86bf0bcc00186510c9e035c83480f717090d767298d41022e37421adc0030c9e194406b86072726417407d8b84825b394c662812d1a810bce00186510c9e181c89c82f306ab035c644435381e208121a0c1dd03890ce6896812e862f125c4fd42f3867241a417942ed85da194432686450c9e26544ff8939062e280c4ca8b3512c10bb6303913901fe4e4a01cc1dd00710b5e348901b0c3e256214dc0bb19d60eec1c04209808e0f120b2c1650b52082213ac40d1b7d007e00f803681cf192431380e6815335a460c8d5e800311cc081810501ee106426483c1099612fc1a0927908e209d416b913d0002051c83b83430152181c3614001899603dc8a09307012e106c20982ed01aa12fc93c829b0c0e0ecc000429ba9563eb48a5829a8003132c07b9141227a4c1c34384c9097e1b5c17886bd0ab23fdc67a8fad00010b5e238840d097e0b5c1d9835285db1a1c1658fd504c60bb21a9c4c90782132c0d0891885af051c11f8ece84eb13241e084cb097e0b5c17784c90782132c04b834318b638b413a43438b6606da16bc313248e316c6da8e2d05ad0d06265800a867f303c156433d844e0282166c1ed18b62ba448d412f859a1532015c12f00550ce60dd90be866716845ac87c109da17043cd814d07b208bc0fe432fa066416c94442918cf243ba000c0010521079e00081e680f7000403d431380025462050c0010141050e0008142861f000439e430780021722182c0010ac50c0e0008f688603000449542f780022982177c00122c50b7e000856485bb000478642d98002290216bc00113890b36000903c8593000481742c7800229da0eec00103b90b0e0008a1a857b000445242b78002243a158c00113cd0abe00088a6855b00044d042ab800226aa153c00112890a9600089ca854300044bd429f8002291214ec00114bd0a660008a74852f00045114295800226ba144c00113810a1e00089f6850b0004518427f800228a213ec001060d09de000896c84eb00045214265800225d212fc00112490956000891e840b4eb41f5839b040909467408e85075a314a10bd171042e1fba122c4c5028d09060008a10847b00045164239800612d43ed9437216a15442af846b1b063d0409e84cf0a3a3cca054c55f0aa21a0c05480c3020108de36486c70abe50e20d2c5b3034a031a11ac39121e220444048fab0e6508ce7fd914b09ad08ae96292ad09ad084600180f106f50836000950e815f0004057420787e651445b785b50eae1624122838909d107ee00087dc83b3000450241d3871a09020b8c5b508a205c20e7c1cf03a630ec0e68c3283a7074c0e88dfa839f380471181cf18a1072e0769076838b093c19f415182a218843a34039849e00e2010c583004106660ce9188832709f411e419196f6281a0c7d225204d05ee28d803082d3317c132842e821b0b4462f40e988da039e0cd829c80ef195c333403f8c36478488e402f8cfa00ba000c17b01ce00fc8b68001288242bc0c7805525c6289c07487f5005a418c0869437225201dc0e2863502d226f2086c001021903a600080e9021b15447ed40e98002039ca1b80d7007e000416592e302f63eb46a08f9101d203fc6e8810d1b31063e971817b01ce00fc00094411f7a093c3fa9055133a3eb406b90431a8105ee31581d90b7e00047f3869f020a135c0bd838707f905ee00081d90d3e05ec08280ff01aa135c05d8dbe82f7039c25a820c82d702b419c850c807f00048a285590aae1544695944701ce1914366862322da5104340820728ce50cc6bf80ff0212481c01f41559cde366423b8e6c81cf18ac000869f020a03fc10384d301ce11d42eb403f870e19ac91283a320f602ec98a8071003200ec7f1803f0a1903a600081051f21039e10380e902aa283ca2080e7000205ac1848963142628244828239141a161c9d2872f136d05ae0b580011dd9055607480e705de51040aa416ba88203a40738155942628244b189b7120a4f7c354875c829f12bc32d403d89aa00f47fa412780a201341fe4111988e312c72b40e9800212da073c001209900b612792bb00a900962f58f93090d007e2588123005900060b58025003e000c36c8001180e0c040738a2f122203a45cd8a1c81d3281c31a8a13080219f44b780430fca3a649cb894681cf000400f8c07004a1b640738a0301d2201c4ed40e98c620c04481888f112225842cf80e9173627f2074c61b0591039e012800102d60c0400f8c0700061b640738963141e24145cd8a09223a1ef476182b327d5039e00f800101ce039401286d9027e12341c8811101d227d2088c80712b9)))) (q (q (q (ReplayFast.packedGroup 6 0x2832065c0c11402022413d832913ae196406080cf019619c406b94db1ab2131425e908d1aaa3434a6d8d590982354c05887a108d1032e067827b1c69022604480c1941a42ec258846b0c120de40ee4089941a28044ce8089145627cc2d580c104c6317c51380cb06120fb2065c27f12d214d49e0890a818312b44de912504fe051c4b440898ca2021e00184b31e5e476a041c315028d01ce01689bc805300a40398389010501ce77080290342022406040299dc206840ac827f010e289c30b82e9029a032c23883870a26030407e810900e6040c8d684d7005208dc10b858106ca204440487310f9a3b0c0ed81ad139a126c0018320842f09fc11b827911f5032e77081a1042d021e174852501960c4452380871fa629ca188c45b04fe0c4448582fd12d10c46065851105d20c444918929123a1cb4490431181961444174831112fe26044c3872d12f10c4613f858104fe187c292851105d20c443e4881b010e3f4c1908a6d1f9629a2190c27f0642297441c8a56864321dc7b28a78810f0e7c04380c08623187c8fa42fb8b023b840a6861f04ba1d2213cc27f11e224a448e89210c3e097413c8c0910ed08de11b895a85d30bec0efc687080e3b843168bc105d211b40ef8dd921f10bee203862d0b1e3b841a68bc103420e2423681df0062194c04383c50aaa0e641ca834f19f50bce89d8ecf025d0bb6318863b14050b3e12082870c820a22166c241050e0a2432082a68553011c63f428184fa042a071c0df01c637c2134c21d268502d605a810a8497385c34742398eaa2e12054c23901510506256814084732e1c1d783a7182d08de17d890a840f16d410387570692114204ac08500fe0252116c56b27e908ae251941484530f442d38226844b48ec5b4860b09ad087e28785230af5085e2fd80c084030c8401941ef8966145a0f6c3f51f6107ae1a69451010e11ea0f1cee1069a081c0f19450838f16440da8267242a055c2b481ef261d06f61258ffc834f1034248418b856e23fc48290d7120d05ce0a1896282df44ec153415d927244ec4ca415381ae31f2044c0890061020e316834d09f6020c20f40b38ae619e4319859d0c3640ec3ff8d2d23922f241b4881d031602cc160826b08463e1a0a3c1c710360be48aa8fcf1da9049e0da85910a4e3d3c9854111892e089c50740a78b7e0d02051c20109663f6428b803d09924b1464a406f872216b46b8947c80730c8c019c03300061a0c01c8e0f0d8a08940574039800600cc36282250fea101406b8039133a0cc48218d5a8073000c01986c50bee1fd42028fdd0d06035c30285bb260a025c20f8039045630f405b9283206606f4278856c8067000c20280330b664e7c01c80d520d2452c61e4033814601bc0018fdd080a029c019815d14c62544538899d06ae024c9cf927b0222452c261802d028d0446088837d034d044666f8de701aa41a464c40a7814601bc0198a4e814701bc08880031fba01bc23a816f14ae25244e4831101d6054c6d3808f03d6028ca89899d19fa029c0938b8482df01bc4a08003080a3f74037809302a626ec39689cc82a70c440758cd720d2369a0a3c55113a6254452781470622024c851880d19a6334466683a71471051e4e98a6312a2293c0b98a70814f030c00184050ca22f1420b80d5014e0aa2093c003080a0352037c003080a025c119806f020303545c2406f800604049cf802d027a049c07d806e824f000c20280970466035464441018006101404b8233007101be07c80af02021fba01cc003080a0d5407b87988067000c2598236805b000c016930701fe44fa016c11102ca00340018f81005a00e40698032807300340a94033849e00e40e280550596418c60f80cf05723502016c11102ca025c016800d00063e04108850705fe035c019800b024e04f40a3816f020646540f691f1239601ba0a3c003001a3e0428382ff028e04440b28097099d051e2619481028d049e26984d7093608cc0938ba7059e1a2ca5482a3255e408c70540338a0e04440b28097000600cc26b8127043d00ce00680030222059404b80331f02141c10b82ff01f207b47ce8fd2806700cc83b4217a90242748ca416f85fe15443608ed101f2040481241658006055625a823928190446016800d00063e04108811129e650dc20284b50b6e0c244a089f3141a024c2cd85610aa20e442528a1f0502136c0b2890b05fe3c9410b8cac82230034108811102aa0c841318ebf02c60d8c5004165835635c4a10415d94c62544527816514e105560018111001a3e041148a008223057400185b7225200347c080d702220bfc0aa8fd3014a00e20aec0030b6e44a40068f812396347c05681a1002e05740ac415582a60b2a088c0030b6e44a44ce800d216a3e0406b81110a1a02b491290a3002a3f4c04e806302aa31b409e84c3020646541e082cc8223000c2db9129133a003485a8fdd1f02035c016817d250a3f4c0318155235a31b496f8f3b0986040c851800b03da04441e08c6912e5055603180f72951054e001922528d100ce91284e2805b00340018f81005a0c841318338805b00340018f81005a00cc0aa84d71ff6054a0aac003001a00b47c0914b0066054e06b828703ce52741534033800608e4219402d801a000c7c0802d286e12d411c812f05fe034c10b8ce0805b025c13f400d8c9e) (ReplayFast.packedGroup 6 0x22c030855d1612322c0cc8bbe80c3165c0fa84091dce4644254806083eb258c2838957025203d44b7850702623bd207ac05701ea0a4c1dc86450116030c341813b0b2e12540fa819d033200c45df81df87de0f0207ac29307721914283813b0116165c0858057092a07d48b3819900261fe407a41c982762592094c13b12ca141c09481dd0262002a094c57112d604ec094808b05ea077c84484ed067605341e08c5907b208bc29c87e30dca07220efc2f50ae21dc440781c98d2209da0c6cf3f075d04ee04585971dc20d340ab820881c70bdc923813b092e284a06fc0d301fa20b206dc0df01b6038c5a98dab1a2d05ee190817a82ab0b6c67541338056047c0998c66828706843c640cd891612cc066412f825e1fd415b82850b3e09dc057913b01ca2c040788297048218e425386a7103e206c5ac8f73223a0b0c0a194eb03b1050e9058391050d03361ad832a814707740c640978076147c20f407980e60ad47e940738096000c0aa805d255e1024259821102e2123c05080d7012e028a02ec04b0006055403c805d1c160a8c0198309061e152c0668fb5064e13cc330820680973a1c172833d076a4abc0ef830f0a9619e42d58f790722382c13a81eb046e10fc9ff84d90af24c743539205103e0bd403c814316b21f641af846b009601cc86388ef039213bc19d8b94876b0c3c2a582f3006e3a1c4d385ab240a15e42bf843f2162382a19ec2e5095e3a1a0efc2e50b3e0c3c2a5833d05e64c749578fa900f20a2c0a1881f1c16141c0ef8073087e2a9c4b5433da6722ab2179c2f5067900b62df802c83bf16fc0ef418d8b7e0bca014c18d005107ae0f58028843f087c01441ff83fe00a2103c2070051078e0f1802885530aa401441c58b7e07121a1c3430051049e2df812687671ae401440a3814600a20dec1bd005104be2df812e80a30144014417582ea00a20bdc17b005106960d28028807b00f40144011802200a21d7c5bf295904ae0958028803b007401441b7836e00a2063c0c7005102ae05580288747514401440c5818a00a2046c5bf01190e862bd8028873f4e3401441a3834600a21ccc43100510e5e23d8028872716fc6c6438b9e1600a21c4d28100510e1e9378028870b3c8c01443819fea00a21bfc44900510df6992802886f716fc4934335866a00a21acc35900510de696b802886eb52ac0144373a94200a216ac2d500510dc62a2802886db1f6c014436ba87a00a21b3d40300510d8e5f5802886bf46d4014435b978600a2123c24700510d562df8fc2869f3fb401443419f4e00a219cc50f00510cc6291802883bb16fc0ee43238a3600a2190c51900510c5636e80288623176c01442e98bb200a2171c5d500510b6e2e880288573172c014429b8b6a00a213fc5b3005109ee2d8802884f3162c01442758b1200a2139c5850051093e2df85bc849316fc1274243848600a211bc3f30051076e1fd802882ef0924014415387e200a2089c3f90051033601685b3006600e406381a5000616241f98fb300160b8c08981e3044a033428c8274822700b42d980330072000c2c48fb302a6111203cc2f5061e0a8c0a1807912d6185c0bb8e0b03b600b408984450b1216cc4a980cf0066000c7d981539d0e024c0a941db861e0a8c03c8953019e12840a1896b0c2e18d417a840108ea19e417287c70636207474384b903b60394863821784b2035c5834177a5ce0c3a03cc143061e187c039850725ce382a039c30f05fa243415c833e80bb0c3c02e802d0fb63a1c1518217287e09cc039405d828601743ed8079054501760a1803306120c3c24b805d1dc615fc014823714ce05dc4088e871a46111202ec03300ba0c9a0a1c30f02860be4996407980660c241878327094201e402e423785460c3c2a592e6842f0c3c2bf84971ef21a5417288090fb63e4c83082a283ff03143ab41cf8636073a0f8c947127624dc7bc89348033099c00c41ef92760a9c49a8939125e4b9a065c0eb0195076e251904482e712bc6bb4171800607ba046c591011904c60508172805704c4015405180a205c20adc00302b5031e2d980c682b3000ca1d41098006476a065cf0105b615049af40c1871e16b4356881b1ee611fc2f785eb03e1021e2f3832880e70e4c13b40638942171a014c073010e03ac060802904fe28ac03189690066059430f825d06122804850853f0b8d0306043827f00e60b4c17c814280e701cc0148a2a80c7021c25080291456059450040298052021c0318ef51379018e0149125010e129c23a827f137a051c0b9402980c609ec04384a704fe030440d8f5d0dca278c0148a1709b2406c17a8d4d0a0e242c03789f28183018c04384a722263f2c4a08b01143d02260668cda80c7267418d8087094e1a9413f80890f8e207c40d8f5d16b21b9491280c100c60774729832912d23b6c4f185071215030623586490c4e4264069833b0cee14444b4827f0c3e414450b4089933a021c253827f011228044f1913528fd02264ce8089010e26f42328a008113141c014899d0c7a021c253827f0f8e206c3728089080225a4052c6e50cf237ac0ff408984fe25fc76d8920810f0304500808904f6030406b808703ba0292043c087141a1a14060808904f6102423980d720fe032c102822705c204143349433053636fa065ca0d01e2021e0658645010e)) (q (ReplayFast.packedGroup 6 0x13c026801500560e82020c00d06da04ac00180392296080406b80f700f20b2c920400d86da000c019827f00be04f406a80010206041407b812b001a011c19382330ca202fc03684c305de09e41be817702f606540208fbd1ba5011e00186830fea0dc403c82cb05de390a006c36d008e0db4006807b13b60c5c0ec407b80be04f4081836d000204ac08280d5000600cc341807b064e01e4165837105de34c4720842b1c7e05ec8c9407b827a04ac01983090006003405f85af09860e5c055807b048102ae164854b00c6283c4ee89b7141224ec80889630c6a0944609825d222a13642128ef280c7125ca7689b100c62572036cd4b1b3a0484663405f80da0db406a805f000636fa02fc05f00660db40368003001a1a0c8b882c502aa042c055827c815b0be4098406d801a03f407f84910d0609fc036827900cb000c057405f86da000c00680bf01ae017ca2e8ce080bf000c05f836d01ae0d9c0198683105a0c9c109806506b64584140402b8c9a02b200ec02b00bd003606180330d6a1afc006865104fe1a0c93c81591fb201b401e811302e200741934035840a00d43ce827d013a02e45fb40c58aae02e403240c384fe042205fc6510681019681b8380808f000c0638047070e01940624047834a031c0018683046e068c079824d017e030c26b81e324760e241d1864d0822347c0a4804681e7031c0d2803300061a0c13a82370346082c1ca929301e6078c11240f38c9a0852015c133005631c408e8d0c81bf351c4ae40b3850e0f74158405f80be43f2051c49b00ea047c4b8408981a604b2032c47106fd00460da82ff014606f413c85070386019400892db001a095c03982cb0112000c1b68375198a035c6a094a90242130c6cc8343066e03e41c18537079d0226819801080cb022405980df0c62095c28382ff036a019407280f3022204dc03991dd061204fc24b82dd112e22544b185ad246a0b0415f881f0f0e27b4257813503a60f7c1ed8f38827f039431885071112221c49a89dd12ba48d416082bf103e1e1c4ec80b1a1ba04d475680b106de3ce209bc2ff0a0e02cc12b80df0112019407981110a9604dc09f893513ba16b40b3413f85fe06d48ee83090c620b748ae9234826f06d417f80a3037a026c12b850705960cb40c981f11976024c4ec849713d904462a5811100e60b2c19681931c9d04460728631036a47741848111248e154c7c490fb0afe2772088c1b523ba0c24a7581f1246a206c37282ba80cb028c83b826300c903ce05182ff06f24aa407940898166037c31882570a0e0bfc088826320ee03940da91dd06124aa412082b1054e129c1c793b310363dcc90581d901120a1a088c0b301be095c13b82ad04820c1c253942d226d03ce05180fd00c9037e11e82570166141c4f28a0f1ef227d2059c0b30509019612b81b505fe06f434390771d9e060c2ff824306b60de40329033083e0dc412284bd01bd02ce2a5814504ae28bc5098f85092e20247c980f304c641dc0728f8b04ae060450940a3805a02cc05181112781028e01680b31426141c051854b005a02cc09b80e513d2125c30689f8826f00b405990770223098c17240b38146152c2b985070b3e02cc088813706124c8c76880e5063626944d484a7092e1baa09bc2ff026e044601682ff04c64aa476789e502224f040728663141d04de4f281112186267a059c2ff0146152c05992a9033202cc17f92a906124c8ca4c93230146129c14581368167028c17f813f01660c2497f93230eca0c62059c13f0c62167c0d082ff0146152c2b9876125da40ec40d86e51f0a089c0ee8897112a28240598a0b0a2a144c2068594833301cc5e4413f85fe089c09b40a38a0e0ac417f81b50332477418481b704ae00b405180e5047a068430d8575048204fc5e491c906d20b0415f83e5057a0abc7c3419983320a540db863d0a0e0a7c12b82990b3e129c353881f0f822b5414e4199836e095c0d0861b00e606645e4831b055506de0168284834309dc4b58257026e00b417f81a106124bfc4b7831b12a506862a5802d034226147c2881121ce25f20d0d03b10361b947c28962829b167c2c882ff094e0c6c77d881b1ee6121c07291ad1a5a08bc04a91f0826f141c09b86170c36099209bc14d0a0e068413189dd094e257409b82b0834301cc28389dd029a06662cf8167894e1fea0a6c02d028b141c4f44137805a141c4f4912d0612072c2a58507026e01cca3541378ec24bb4444888713be02cc31689e1011a195401d8bba8113129c18492630cae0e4425380e506124aa424385eb280e207c41087870e220a9c2358ead01260d44044813682872adc16141299bbe19945d383ad25861a72064c1b704f20d6c1bf856120d2032206dc0f10655018606d8c5d1b9d017e5bb9008808b022c02280610676017a030c06105ea072476b827680bf080c1e0404580be011403082f502520724313813b0116165c0b38f3f0286322c1e28555242e143468f8145087642620a1c14d0676050a0b3c08b02cd017e045805f02cf31643c583450929050e869827680bf022c09d81a106f6050c0b381de808b04a432386450c96181c300808b0b2e11cc1dc805f069212540cc878b047e093c02283b708590666239805f0692191c09d814280c304a409d805708e60184323805f06920d52030c0570276) (ReplayFast.packedGroup 6 0x18742538079132201d449a8ddd2226361440d8f730dca009c0348ecf0c4e2e4c07283ff29da121a03cc05f13be277402c867b0c7a253440e881b0dca01a44ae8473156e039c20089da80eb0ac402f89df0c3a15cc2cf805925522c0417a94b313c1017e158805900be0c6c6ee895d1322187c954913b16020bd407889e113ba18e42538aac80bf016402f83d10936095c03a405f8562017c24d9483103e1f042b9805900ea0bfc2c88ab1045e4c2c8f88157012901d615880750c3e257203ac2b1004e3612034c2b10ae601a402c405f856215cc02c805f2906207c40d87c10dca01a415884730a4e14942069387169d01a600880270091016602c80618936007402fc4a713b901664d882b101062572027c0d32951009e4ae8c690561005e00b805f05de009c906947100d2086a013c01720d202d200bc2ef2552034c17781bb00b20bac10e9165004e3c540c2804f00c2052c00b822105e601d413983390ada4a5c8b883a31c5501d66598160809f0bbc02f92a9059601cc0138f1501da07e40ee8d071aea01546a08dd1093607dc172833f01b2135c3e3873f08ba207411d804e80c30bbc0dd805905d6017c95482cb00e6009c78a8185043a0bcc0fc82a922c2018424d8075265e2b240e881cd186101d648888f30f8e23fc4828f5d056d018617980730596017c03080751b76309c0e88911094e412412f407582324d1460881d105ca129c48240619b9e01846268e0d1c3e074486f405985de4aa41658073004e3c5407682e704ce0064051805900f2373c03a81171a7d01e6177833502be459402f92a9004e3c5415480ed01ca0bcc8b8807900f60b9419f81cf031501ee17180b880f307dc26b846b097101660ee835c804f0bbc95482cb00e6017c95690c704d24d0c06982f3235a084c013810305de4aa403982cb03f2313c6cc8d0700aa0164a13402783ba131426584cd05520a348a8916101c604946cb8e651cd234fc7068c4d03a203741bb802680bf0bbc02dc02d0019014649682a705fa23b2027c96b05fa08f2023c6c1006500de17681d4806312c400e402982560042011c1bb25520b2c025808901ee0bc402d9240803f003400e84b10046011c01b80290986035405080af00160e2c07d801e805300dc011801d006212ec3aa80291b7d00c60188037008e008c00e84b1001a135c06a8dbf170a091c1118051065500c601b8047004600742588685002e10bc05780cd020100a6072804f006e011c0118031003a12c424d847509ae08e406a8029061219940948ddf075a26c479582b0809f00dc011801d096203f46ed40378d0a008c0629289065e013c01b81db22e2032405780478046011c113801d097e12c434280f125120354062805e808f01e4078804680f3007401184b109ae076c19780d5004603c46df405f827208e2026c12b003a00c4258849b05da00446d2804d0b56152c1799204809b00446d289f50c2e0074258849b00f1008e018801d0962126c18a8023009a27d44ec86170afe017c4d9807981e208a417992890b5a169497c839b126e27c497d899280bf020c4af404d804600c400e84b1062a0bb42d593cd10361b9402680a10a961a442bf89b104322572026c01d006212c418a82ed279a206c37280230022369417980498a961a42011c28700620074258831505da126c00685ab279a207c40e87870e9a013401181d905620e341eb835105be01241538eb9060e0ab46018276809309ec2d5878707ae0d4433d804900220adca4883390585012614481fb23ce1d4a011c049003a126c2588031098212f418a82ed009a01e407080930122008c04793cd10363b7440e87b90e9a13140ec845f00bd01e608a85ab03b210d41e680d51acd012600e84b1097a131426080791bde01241584079803a024c0488023011e013401884b1062a0bb49e6881b1dba20743dc874d098a076422f846100bf0a9c15e801d09620764006827705e6186ca30805f06120d4c181405f84ee0a6c60182ad27620a248e8906b056e090c1a780871a21013618a823c809337a41d683a7185637848b890a31939011e0828048806f02dc19740318256003451782f3003a12c400689f9140e27a4142896f0c6a15fc76386790c2e20444078b590f9a1ee443b92510cbe289419c832106462874275911d26360cec488826d152603541238031084a0214054402981aa2e9a00fc32b19110076598801d006e195c34282531efe103c00f81230ad6157c014869b1f0611ac31691f714a6063498a40298052007606a804704a6004c02692bf003a20b4078805f09a6000c195405f808e094c009804d257e03540dc404d89aa000c02382530026035404e882d01b60072023c04704a6004c04c80bb09aa000c26880d524f210648c883d1081e004c04c804f06c202ec04f804d1f8e028433980ff22e2017c0368e451cee39f403c844f1ce501e610e806102da2ef2036c14113b5017e52583a8808f0354129882d003a03c402f931f008d017e06a903f105a03c40508c9504fa07841168fd8808f0ca40ad800c8083187c8534039894203ac200863504c200bc067830d22361d2c3ca8282802b0594507802d137e280c0198309047a00b405684f3101200144b5400d825600341008041002a034c0018201059601e4a544015807208041b6800304fe026c7a1817d013a))) (q (q (ReplayFast.packedGroup 6 0x6c0b289b513660e4c7f790608017002c95c80350d0600cc0b28067000627ec03186450c4e3f4c01c81ed244a0a3c505804702d60792031c00b13da00d401689b7004e00bc80885730092439c40840398016009c4f6838d095618fa01ac02f0072167c01a800b004e1d944b189051db601f440489b71d862534a32899713f653aca888a088073009c0058a13006a2444017849712de43c44048f9300be00bc24b896f21e220247c9947f140e20443bf838f030227e42418235076211ac0728947067644ec84c862705c900d601a80390016284c013802f092e270c056896f0c3e15cc34b88091f26017e4e180eb298627e201cc035001600bc2b9803912c626dc025d1b710123b0c1074039805e1d94013403580221a1c0058027005e00d43c880391426189c025826300ee4b9c503404b806a00e450e84d90022009c0058a13005e25bc3c889a304b6012c0318a06809719e42008643210251fa01dc47301a62e2a01cc035005e004417f86870016009c2b986790eca258c50486270c3e00e41318b93255201dc1ff81ef1be627ec92394650c7643ec556881f103a2d64549826f09de0e941d3817313d900e6017861f0c4e002c0138765141219e44cb949904b618f44a692d9103e20745ac874d152601a423983ff13f6107c9c1833b04e213ba01ac0110c4a0bfc01a826317264aa40e5812702ae00ea01ac0110a4a149c2c8862505fe071c2398095081a025c076810a8017009c01782f300b21a24005896f13f20f740cf400b803a002c26084c5004e0bcc0188059093600e42398627215a0cec06a802f006a089c02580e501de03f402f8c5f021a09641a38db71dae26e202fc01d0936016492b83290cde31441d68e708097089c0b48718806b007400584c50062009c1798059093600e406a84090d0a00bc07f928902d210bc2ab855f073a00d4184832905c23614907861f12ce25844af80df29bd002e018802705e6016400e849b007211cc06a800b020a03fc26b9289206e36fa01cc689005e15cc024881110121e1c761803907562c8c049835100960b940c88eb9128d012e2b99445254a280a01cc9f9288a27aa017c03900da09041798277050e00bc142804b03b246cc02dc2890606097429d908a80730a1c01782850096076401380b3071a00e48e98296807301b412080b3005e0a1402581d90c760a1c013838d02e60a9c13b80390c8e016c15b814f051203c411381972709016e0368241016600bc142804b03b218ec1438027071a05cc15385b90072191c179827700be167c12b805b0512532c12e881f103a422c3c3874d01ca2c8c7f48351055a1abc286406d80960764200802f050a017c31d859f0cf609dc0d9828900da141c013838f00f2098c1568efb103a050c2838027071e15d40a64079a0ee44b407283090236482a036c02f050a012c0ec805f04ee0adc0178285009607640d98289080218ec2cf867b00720a1c0d782a700da0ab40f38efb103a1e5c0a184370a220b7a036c1d90c962c04131831f1d7e043c14b404b805e0a140258031094e0902025c04b00da0a240188241005e0a141778ef480db00e45fe806c80eb03940b7406d80720ab401782850b3e3bec40f80310482012c15b881b1dba3a7414486870f822d642bb8277168e063c34d911d2852130413382c3079202ca025c04b0062090202dc30926460c0a025c277007200bc031828904ba03ac142805b094e167c025881f10361f0476e8ef505ea2ce4829911b054e15042f58d2d0b8208bc9cc80b280c7189c23786490a0e066c03485110ced016e1818bfd060d012e01782850b3e00e477d9483055a2ff4181402f82ca00b402c824100721a94017804b01ea0bd409d82d90586136413b862103b20a2402d80bd0559012e016828904ee097402c8241056e09f41778577035a001c14385a1072203ac925403980721a94016802f03ba08f405782770276186c16182d900960ab497a880306660a1a025c0390d4a00b401781dd015e04ec16c805a807300e411e8277050a18c42cf81dd0062090425386a7103a1ee40258011025e018697482ac809708f414286310b3e077401c80310482129c353881b1dba11ac2108277057a0abc14481fb015e0c0c12e8ef502f2443c17a82c3054e18b42c89099011a0d2c04b823f00fe443201cc23d04ee186c14286310b3e19ec0ee81d90072207c40e87c10f72197c025812f00220a2412e8423052e017c0d9824105e60a1c3f98ad5054e3c5c013405f8936127c00e8240809b51bc14340399eca0a1a017c2850066059402680270aea016c156801b0612016400181d903ce0904321803909420e3c017823d0c2a127202dc03300b20c94166404d80b2009c2ba82ce804f0ac401389e9009a26c4056895d04ba016c4ee81650066276c18484a100c6120202dc02713d20166259801c809b009c02d89e8804f01b402f804d13b60e6402c881b0dca009a02cc06100ea01647e587c713c22c044c8404d809a018403a806d00be0164095802710123b0ca0887c701ca44ec4c8404d80be016402682b080eb018403a404d809a277203ac93500da0ac447f92f712b901b602f802900b1009e158854b0562009c1b288fe80d3189c32480e880bf0ac402f878f0ae6167c02c86a500d24db417989db00da52c2034c05f0562016435289df13ba) (ReplayFast.packedGroup 6 0x26dc1e0800b0cbe0174a62917a809f000c76d861f121a242432f8339120e3fc470b91ee802b00dc9f087c71f9600544d940478006009417e8ed703d6008a01dc4ad00ad005600a893680431604481400f800600ac18a8277048200ec0238005056e0134210849f00420a5c00782c309b215f402782ad16020a9c0d58062809f127c200929b103a1f1a010c0030056127c18a823d0c363fe42fc881f1036096c5ac8f73055a447416181eb004e0e3c010807524150136143802b047a18c4a37881d0f72207c5ac81d904ee0184a75911d0585011e001802b062a08f43188277008e0a2412e804d03b211ac32b8407094e3bd407582f505de06fc13c82a70536090c0d8910d07664ef48b8804f00a2058c2818296809b000c144825d062a00ac11e86310c3610042fc8297009a2a4c00782c2809b000c0158315047a18c440e804c80c70a1c2d583911d9600da02fc5ab0b4a293202cc2a505424f7c12a400d801a017a02bc00d14250156006819080a300340bf404f801a021a025c00d0625011e00681fa808b003491f4043801a0b92020c00d056500ee00682c6807300345124035801a28ba019c00d097100be00689c2805b0034503402b801a0a12014c00d12dd009600689108047003450e4019801a24044af828725ee27e200bc00d13f100564c98b0113e10036001800c801f000c19c40078482001c8088011136d002e851838502a60f02003d049048100160148003800e00140168003005e15cc00a800b142624144b1859f1db6204440487c11d8651944fd8017061237cc0c4800e802f000c005802f000a00b45098007120a258c76d88091d86516c4f6400b800a46cc0054015800a002c8d9802f0006001c002802d0026284c4b1899729323b7a009c2f32091003e5058639279a27b2003c0050a0e002a002c00b005e001400780070026070c8c880410936020a003c0070027004c0574007801e001c344800b005e433c1ec82f3033e25ba009c00f000e0014005802f0062007434484c1219e004c10689f91222005440888090e6e1f3477893c3128e005c87589a2802f281c00b8fe90322289491f84fe802f0394866896e802b001c0098005005e15cc8db896e8027002c0078007003a1304867849b0d120014017807d010623ba007c007000a000c5098003005e15cc0258962800f00bc2b9800500b2000c4b191b7102227b4032802f0006258c30f800b0ae604ec1998a08800b002c00189b72322126c1798035005e15cc0188059136a270c34494b08007002c01785730cf211d40038005006a003c4e18003136616841c8816500ce255c4da8401002600540578635011604ec4dc84d900861f9440786f50b860b5c0d4822f05ea07ca009c165136a100401983091366000c7e983b9056a0fd439686c1137600ac2888163051e26e44c484d90c86061a007c007000a00644da8017005e167c00580350ae6417c235895713721a8c4df86270772426419d800f0bda004c47b82ef02a1004e0028007005e15cc00580350b3e005c00c89b520be26e423589570d4626fc1dc862721320cec0078639137618f44c4834908ea125400982f505ae36144088309100a1c02009c08b00ae43b48b3819d0026069a007d2050d4e0bd4177881f011612545ac800f21d9006600b802f0b3e002c0038005006a15cc31d9015240a207c177813b13660ccc4dc4017800e5254002c025094e00bc00c854b03ba002c28380250b3e00142b9801729d6008c9529205038a18e40f4402383ba002c283802f05ea4aa412480a700a2015418e900f04624bb44834017805e00642a581dd0016141c012859f005a15cc99c805d0596481417a801701120cb4011804e8033002c283802f000a1a1c324869b080e11b45fe862720be0ee48e1806b0032063c19d834901da02040e0807100762d1c06984c50cee042c384919f05ea0b8476b830b21e64822012c02d12de002c2838911000a00bca88905f14390016016800b005e19e4344800513f20e44283891112de187c17e8025128e53fc0d585d3143a075c7704025805a00140178475056627e40058507122225bc5038401072219e476d880f10123e4c24380e52276268c1728291253628942888a1c800b00bc016847505661a242b980250c764054200881d10361e5c372800512be01041c88f77097206bc246892d01ca06ec89d8953019e10dc1ab896700720d9402485110f2100e633c82f50d16085c1784005805e00b4344901510361b9440f84010c76002c28386791db6001448082f50722123407291ad237a029448388f32792098c89040258016141c017802d08ea0acc34489eb120625841c8861f1db60bf40128811155a03942f4863d0e66057201ad021005d001e01a802f0ae6001c4af80330c3e0c2407590a6800f011c01a82d30b420e4401c81c304fa001c0198309184100e601c8041801601144774039806a00cc18480eb005e15cc0204035806a00e2012c0250bca17847b68486804b52ec55680251011011e01782d3015900e61698313001600bc4fc80390ae6011409d861f000a287419988108073002c017803513f20b4c1068911190e287417d896e806b0b4c017801b815a3bd2005c035005a00bc00d80ad0016009c24b80eb007212940658309006500e64af81651bda471200dc027005e002c24b8035005a)) (q (ReplayFast.packedGroup 5 0xb40188057005600240138f8510123e4c24b800c8013000c000800b0cb2001c021802d005609d411b93ff0012009400290b30116012c2b3855f072a0f04168833b1dae008c1988339165a13d41b5831105aa10e40ff4009800e0004016802b1db620445ac911d20be008a003c0030002002c00381d913d616ac00489fb003e0074179839f0936008495240098006076430d822b1ef2207c40d802716b21b940f58edb13fa240c2bc901b05ea0d7a003c00100161964018800704820024008804d056d002600180010016196430d8007050e16ac018824109461fec318946f10363b7440f8b59001e0a24057825d06063bd4400910f04e2150415384ed05360e2c12182c30226087a003c0310002002c318800913da16ac0038219136d001e2d580310cb2001c318861b002224142c084af24090026000800b0c62186c32c8009002a00444808edb1022203c5ac87b9223a197c4f794eb00e5005600d89b2801318c430d86590b5608ac7bc84a3103e207440d80270ff62d643c387b90dca0b0415f80150012406c82f8ef51371002630d82f905de09c4004931b137100560018edb00e63de4013867b002205d4413882911da417c0588ff10496241c23c826b1525002e001800b0cf60054501823d13ea00c430f85ab141e0e447bc84a3004e005c008890d0b020bf476d9205102217a499c8f2102ea250a00bc031141e128c11e89bf0bbe051a00ac0030732068c0ec89eb004e007c7bc89fa8017000c01683990069000600184210002007c0208033004e002c00a813d06b205ec8c98301008a3a9c30f857f20460154003805f2409005600184210002007c0208027001600540ed80170c3e15fc811805713da04ac31d85ab000e481200bc003003e05ec180401580661352000c00b084200540578001000608dc13a9111044e03c48b881071bb5000600b8003006600041b34017800608dc01984ce802b000c11b800b084242cc86780330079002e0058003062a1084013801f001e187c2bf80170c7650bc00a89b7015a010454b89ec802f000c00f800f004e0c54210803500ae01048204015802215fc210942f20920124404803b1d8600dc4f6400b80060ae4210800b0056003c182863b073e0bcc1b1805306061aac40d8edd00b60162005c00305d20c54210800b006a18d400b80150066015c200872d00720c8c1908339081a008c26884d90af21174815803f005e141c012401580060e7c1b9833b008d002e00184ad010618ec18a8421002a207c40e881b16b21f343dc86e51db6002c27e8f49180a141c480400b8006187c18882e905720c540278507219e07f404589bb137e) (q (ReplayFast.packedGroup 3 0x2c00380050262255c014801f0011002e0018001000e00140988957005208dc86780099dea258a003c003000200a413b88ef0b02001c00481a312d6012431888091d864f344af400980060004013800704ee00a400f8963092e1a4c4af4007800223bc014827705ea04c40098007004e002449692a91e320cfa004c00104ee125c01484a7063a0302003c001000600a413b8013094e23bc0f5896509b2001c496806f0031001e000800304ee00a400984a7034625ac2a5813105ea4aa402e80d112bd0006000800b0cb2001c015802d008600c402b8009004e125c0068011004a2a6ca758022801b0004005861b000e) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29388 : (runProg 6 (evenMask 217) (s29388,get4 s29388 0) p29388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h79 h96 h103 h106 h110 h112 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s29388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,(R (R Z5621 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6677,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z7522,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4388,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1363,Z5894,Z1363,Z1363⟩,⟨Z2318,Z6920,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7754,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,Z6210,Z1535,Z1535⟩,⟨(R Z2635 u52 52),(R Z7184 u110 110),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3378⟩,⟨⟨Z967,(R Z5393 u90 90),Z967,Z967⟩,⟨(R u68 Z1857 68),Z6405,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7303 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z1175,(R (R Z5644 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7642 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4456 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1384,Z5982,Z1384,Z1384⟩,⟨(R u15 Z2414 15),Z6943,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3208 u110 110),(R Z7822 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z716 15),Z5161,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1592,Z6261,Z1592,Z1592⟩,⟨(R u116 Z2704 116),Z7218,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3491⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5441 u32 32) u96 96),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7364,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4204 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1211,Z5696,Z1211,Z1211⟩,⟨Z2221,(R Z6825 u110 110),Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z7692,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4544 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1410,Z6041,Z1410,Z1410⟩,⟨(R u112 Z2488 112),(R Z6988 u110 110),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z5243 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z6310,Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R Z7247 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3550⟩,⟨⟨(R u117 Z1069 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),Z6521,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7431,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4312 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5752 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z6878 u110 110),Z2252,Z2252⟩,⟨(R Z3075 u64 64),(R Z7717 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4704,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1474,(R Z6100 u64 64),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7023 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3317⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R (R Z5343 u32 32) u90 90) u96 96),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R Z1813 u103 103),Z6354,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2745 117),Z7269,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3596⟩,⟨⟨Z1113,(R (R Z5593 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2040,Z6602,Z2040,Z2040⟩,⟨(R u57 Z2914 57),Z7463,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1155,(R (R Z5626 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6700 u64 64) u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),Z7575,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z270,(R (R Z4423 u32 32) u96 96),Z270,Z270⟩,⟨Z1368,Z5918,Z1368,Z1368⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,⟨Z3158,(R Z7762 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5122 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨(R u116 Z2649 116),Z7191,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3422⟩,⟨⟨(R u4 Z973 4),(R (R Z5418 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6417,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2782 117),Z7334,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4139 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1179,(R (R Z5648 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2196,Z6787,Z2196,Z2196⟩,⟨(R u121 Z2977 121),(R Z7659 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4464 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1388,Z5993,Z1388,Z1388⟩,⟨Z2418,Z6959,Z2418,Z2418⟩,⟨(R Z3233 u64 64),Z7834,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z5183,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6270,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u116 Z2709 116),Z7230,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3501⟩,⟨⟨Z1023,Z5485,Z1023,Z1023⟩,⟨Z1937,Z6481,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7382 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4224,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1221,(R Z5723 u103 103),Z1221,Z1221⟩,⟨Z2228,Z6833,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z7698,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z384,Z4604,Z384,Z384⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6054,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2498 112),Z6998,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3261⟩,⟨⟨(R u65 Z851 65),(R Z5264 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),Z6326,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),Z7252,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3570⟩,⟨⟨Z1081,(R Z5538 u103 103),Z1081,Z1081⟩,⟨Z1981,Z6534,Z1981,Z1981⟩,⟨(R (R Z2885 u52 52) u64 64),Z7438,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4328 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5807,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6904,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u116 Z3083 116),Z7724,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u15 Z614 15),Z4728,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1487,Z6178,Z1487,Z1487⟩,⟨Z2560,(R Z7030 u64 64),Z2560,Z2560⟩,Z3339⟩,⟨⟨Z940,(R (R (R Z5348 u32 32) u90 90) u96 96),Z940,Z940⟩,⟨(R Z1817 u103 103),Z6362,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2750 117),(R Z7279 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3633⟩,⟨⟨Z1119,(R (R Z5597 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2053,(R Z6626 u64 64),Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z7474,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R (R Z5630 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u106 Z2164 106),Z6753,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R Z7596 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4435 u32 32) u96 96),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1373,Z5965,Z1373,Z1373⟩,⟨(R Z2345 u110 110),Z6934,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3180 u64 64),Z7784,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5126 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1567 15),Z6234,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u116 Z2694 116),Z7196,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3465⟩,⟨⟨(R u4 Z984 4),(R (R Z5431 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z6430,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),Z7344,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4148 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,(R (R Z5652 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2210,Z6795,Z2210,Z2210⟩,⟨(R u57 Z3000 57),(R Z7666 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4472 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1392,Z6002,Z1392,Z1392⟩,⟨(R u112 Z2428 112),Z6971,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3242,(R Z7841 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5209 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2715 116),Z7238,(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3531⟩,⟨⟨(R u117 Z1053 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R Z6492 u64 64),Z1945,Z1945⟩,⟨(R u117 Z2833 117),(R Z7392 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4252,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1231,(R Z5730 u103 103),Z1231,Z1231⟩,⟨Z2235,Z6839,Z2235,Z2235⟩,⟨(R u121 Z3038 121),Z7702,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z517,Z4620,Z517,Z517⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6065,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7003,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3295⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨Z1765,Z6338,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7258,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3579⟩,⟨⟨Z1090,Z5557,Z1090,Z1090⟩,⟨Z1995,Z6549,Z1995,Z1995⟩,⟨(R u116 Z2897 116),(R Z7443 u64 64),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3792⟩⟩,⟨⟨⟨Z225,Z4352,Z225,Z225⟩,⟨Z1299,Z5828,Z1299,Z1299⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6908,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u116 Z3096 116),Z7735,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5084 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1498,Z6189,Z1498,Z1498⟩,⟨(R u116 Z2598 116),Z7173,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3353⟩,⟨⟨Z944,(R Z5357 u90 90),Z944,Z944⟩,⟨(R u4 Z1827 4),Z6373,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),(R (R Z7289 u64 64) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3641⟩,⟨⟨Z1125,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1125,Z1125⟩,⟨Z2068,Z6642,Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z7480,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3881,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1167,(R (R Z5640 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6760 u110 110),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2948 57),(R Z7617 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4440 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1377,Z5973,Z1377,Z1377⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6938,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3199,(R Z7812 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z712 15),Z5133,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1571,Z6249,Z1571,Z1571⟩,⟨(R u116 Z2698 116),(R Z7201 u64 64),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3471⟩,⟨⟨(R u68 Z1004 68),(R (R Z5437 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6453,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2805,(R Z7352 u64 64),Z2805,Z2805⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4188,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1203 u32 32),Z5683,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z6818,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z7681 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4520 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1398,(R Z6026 u64 64),Z1398,Z1398⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6981 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3246⟩,⟨⟨Z758,(R (R Z5238 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z7242,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3543⟩,⟨⟨(R u117 Z1062 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z6501,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z7400,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4272 u90 90) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R Z5746 u103 103),Z1235,Z1235⟩,⟨Z2239,Z6860,Z2239,Z2239⟩,⟨Z3052,(R Z7711 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),Z4684,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z6081,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u112 Z3302 112)⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5334 u90 90),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1787,(R Z6348 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z7262,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3591⟩,⟨⟨Z1099,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1099,Z1099⟩,⟨Z2030,(R Z6568 u64 64),Z2030,Z2030⟩,⟨(R u116 Z2902 116),Z7455,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3806⟩⟩,⟨⟨⟨Z251,(R (R Z4369 u32 32) u96 96),Z251,Z251⟩,⟨(R Z1313 u10 10),Z5865,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2302,(R Z6913 u110 110),Z2302,Z2302⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7747 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z5107,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1507,Z6197,Z1507,Z1507⟩,⟨(R u116 Z2602 116),Z7179,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3372⟩,⟨⟨Z958,(R (R Z5369 u90 90) u103 103),Z958,Z958⟩,⟨(R u68 Z1848 68),Z6390,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z7297,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3649⟩,⟨⟨Z1129,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1129,Z1129⟩,⟨(R u112 Z2073 112),(R Z6658 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2931 121),Z7501,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,(R (R Z5622 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u57 Z2097 57),(R Z6686 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),(R Z7530 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z264,Z4416,Z264,Z264⟩,⟨Z1364,Z5898,Z1364,Z1364⟩,⟨Z2319,Z6921,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7758 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5118 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u78 Z1536 78),Z6213,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,Z7185,Z2639,Z2639⟩,Z3380⟩,⟨⟨Z968,(R Z5395 u90 90),Z968,Z968⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6409,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2763 53),Z7304,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1176,(R (R Z5645 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2191,Z6776,Z2191,Z2191⟩,⟨(R u121 Z2973 121),Z7643,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4460 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1385,Z5985,Z1385,Z1385⟩,⟨Z2415,(R Z6945 u64 64),Z2415,Z2415⟩,⟨(R Z3209 u110 110),Z7824,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z717 15),Z5168,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1594,Z6262,Z1594,Z1594⟩,⟨(R u116 Z2705 116),Z7224,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3495⟩,⟨⟨(R u68 Z1013 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z6470,Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z7366 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4208,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1212,Z5703,Z1212,Z1212⟩,⟨Z2222,(R Z6828 u64 64),Z2222,Z2222⟩,⟨(R u57 Z3015 57),(R Z7693 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4548 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),Z6042,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2489 112),Z6989,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3258⟩,⟨⟨(R u65 Z843 65),(R (R Z5244 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),Z6317,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),Z7248,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3563⟩,⟨⟨Z1076,(R (R Z5520 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z6522,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7433 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4319 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),Z5792,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6880 u64 64) u110 110),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3076 u52 52),(R Z7719 u110 110),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u4 Z566 4),Z4716,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,Z6169,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7024,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3325⟩,⟨⟨Z917,(R (R (R Z5344 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨(R Z1814 u103 103),Z6357,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2747 117),Z7275,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3613⟩,⟨⟨Z1114,(R (R Z5594 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2042,Z6606,Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z7469,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1157,(R (R Z5627 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6728,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),(R Z7577 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4424 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1369,Z5934,Z1369,Z1369⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨Z3177,(R (R Z7765 u64 64) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5123 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1564,Z6224,Z1564,Z1564⟩,⟨Z2658,Z7192,Z2658,Z2658⟩,Z3424⟩,⟨⟨(R u4 Z976 4),Z5422,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z7335,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4140 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1180,(R (R Z5649 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2198,Z6788,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7661,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4465 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1389,Z5997,Z1389,Z1389⟩,⟨(R u15 Z2419 15),Z6962,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3234 u64 64),(R Z7836 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z5191,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6273,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u116 Z2710 116),(R Z7234 u110 110),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3505⟩,⟨⟨(R u53 Z1027 53),Z5486,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1938,(R Z6489 u64 64),Z1938,Z1938⟩,⟨(R u53 Z2820 53),(R Z7384 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4236,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1224,(R Z5724 u103 103),Z1224,Z1224⟩,⟨Z2230,(R Z6835 u110 110),Z2230,Z2230⟩,⟨(R u121 Z3029 121),Z7699,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4608,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6057,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2499 112),(R Z7000 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3263⟩,⟨⟨Z859,(R Z5266 u103 103),Z859,Z859⟩,⟨(R u106 Z1752 106),Z6329,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R Z7253 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3574⟩,⟨⟨Z1082,(R Z5540 u103 103),Z1082,Z1082⟩,⟨Z1982,Z6537,Z1982,Z1982⟩,⟨(R u116 Z2890 116),Z7439,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4336,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1289,Z5812,Z1289,Z1289⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6905,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u116 Z3087 116),(R Z7727 u110 110),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u15 Z615 15),Z4732,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1495,Z6181,Z1495,Z1495⟩,⟨(R Z2581 u52 52),(R Z7031 u110 110),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3341⟩,⟨⟨Z941,(R (R (R Z5349 u32 32) u90 90) u96 96),Z941,Z941⟩,⟨Z1818,Z6365,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7280,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3635⟩,⟨⟨Z1120,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1120,Z1120⟩,⟨(R Z2055 u48 48),Z6630,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2921 57),Z7476,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R (R Z5631 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6754,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2945 121),Z7598,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4436 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1374,Z5966,Z1374,Z1374⟩,⟨(R Z2346 u110 110),Z6935,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3181 u64 64),(R Z7786 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5127 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1568,Z6237,Z1568,Z1568⟩,⟨(R u116 Z2695 116),Z7197,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3467⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),(R Z6434 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),Z7345,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4156,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1192,(R Z5655 u103 103),Z1192,Z1192⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨(R u57 Z3001 57),(R Z7672 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4484,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1393,Z6006,Z1393,Z1393⟩,⟨(R u112 Z2430 112),Z6973,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3243,(R Z7847 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5222 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1689 65),Z6297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2716 116),Z7239,(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3534⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,Z6493,Z1947,Z1947⟩,⟨(R u117 Z2834 117),(R (R Z7394 u64 64) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3743⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R Z1232 u96 96),(R Z5731 u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2236,Z6843,Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R Z7704 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z4632,(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1447,Z6069,Z1447,Z1447⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z7005 u110 110),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,(R u112 Z3296 112)⟩,⟨⟨Z887,(R (R (R Z5314 u32 32) u90 90) u96 96),Z887,Z887⟩,⟨Z1771,Z6340,Z1771,Z1771⟩,⟨(R u117 Z2738 117),Z7259,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3585⟩,⟨⟨Z1093,Z5562,Z1093,Z1093⟩,⟨Z1998,(R Z6553 u110 110),Z1998,Z1998⟩,⟨(R u116 Z2898 116),Z7444,(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3801⟩⟩,⟨⟨⟨Z228,Z4356,Z228,Z228⟩,⟨Z1301,Z5834,Z1301,Z1301⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6909,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3097,Z7738,Z3097,Z3097⟩⟩,⟨⟨Z645,(R (R Z5089 u32 32) u96 96),Z645,Z645⟩,⟨Z1499,Z6190,Z1499,Z1499⟩,⟨(R u116 Z2599 116),Z7176,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3355⟩,⟨⟨Z945,(R Z5359 u90 90),Z945,Z945⟩,⟨(R u4 Z1831 4),Z6374,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z7291 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3642⟩,⟨⟨Z1126,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1126,Z1126⟩,⟨(R u112 Z2070 112),(R Z6649 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2928 57),(R Z7483 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1169,(R (R Z5641 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6761,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u57 Z2950 57),(R Z7622 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4445 u32 32) u96 96),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1378,Z5974,Z1378,Z1378⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,⟨(R Z3205 u110 110),(R (R Z7814 u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z713 15),Z5134,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1572 15),Z6253,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u116 Z2699 116),Z7204,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3472⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5438 u32 32) u96 96),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u117 Z1914 117),Z6454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z7353,Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4196,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1207 u32 32),Z5684,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,Z6820,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R (R Z7684 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4524 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1403,(R Z6028 u64 64),Z1403,Z1403⟩,⟨(R u112 Z2485 112),Z6983,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3247⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5239 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1712,Z6305,Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z7243,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3546⟩,⟨⟨(R u117 Z1064 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨(R u117 Z2847 117),Z7423,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4280 u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1239 57),(R Z5748 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R Z6862 u64 64),Z2240,Z2240⟩,⟨Z3068,Z7712,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z554 4),Z4688,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z6082,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7018 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u112 Z3304 112)⟩,⟨⟨(R Z913 u66 66),(R Z5336 u90 90),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1789,Z6349,Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z7264 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3593⟩,⟨⟨Z1101,(R (R Z5589 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2031,Z6573,Z2031,Z2031⟩,⟨(R u116 Z2903 116),(R Z7457 u110 110),(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z3808⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z4371 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1341,Z5874,Z1341,Z1341⟩,⟨Z2308,Z6914,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7749,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z5111,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1509,Z6202,Z1509,Z1509⟩,⟨Z2611,Z7180,Z2611,Z2611⟩,Z3373⟩,⟨⟨Z961,(R (R Z5371 u90 90) u103 103),Z961,Z961⟩,⟨(R u68 Z1851 68),(R Z6398 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z7298,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3651⟩,⟨⟨Z1132,(R (R Z5617 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u112 Z2076 112),Z6661,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2932 121),Z7503,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,(R (R Z5623 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u57 Z2100 57),(R Z6688 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),(R Z7551 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4420,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1365,Z5906,Z1365,Z1365⟩,⟨Z2320,Z6923,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7759 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5119 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u78 Z1546 78),Z6214,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u116 Z2645 116),(R Z7187 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3382⟩,⟨⟨Z969,(R Z5396 u90 90),Z969,Z969⟩,⟨(R u68 Z1862 68),Z6410,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z7306 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3914,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1177,(R (R Z5646 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2193,Z6781,Z2193,Z2193⟩,⟨(R u121 Z2974 121),(R Z7651 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4461 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1386,Z5989,Z1386,Z1386⟩,⟨(R u15 Z2416 15),Z6947,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3211,(R Z7827 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z718 15),Z5170,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1597,Z6266,Z1597,Z1597⟩,⟨(R u116 Z2706 116),Z7227,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3498⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z5451,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1929,Z6473,Z1929,Z1929⟩,⟨(R u53 Z2817 53),Z7367,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4212 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1215,Z5705,Z1215,Z1215⟩,⟨Z2223,Z6830,Z2223,Z2223⟩,⟨(R u121 Z3026 121),Z7694,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4552 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1419 u32 32),Z6045,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2490 112),(R Z6991 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3259⟩,⟨⟨(R u65 Z845 65),(R (R Z5245 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),Z6318,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2728 53),Z7250,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3566⟩,⟨⟨Z1077,Z5530,Z1077,Z1077⟩,⟨(R Z1975 u110 110),(R Z6532 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),Z7435,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4320 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),Z5794,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u42 42),Z6901,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3077 u52 52) u64 64),Z7720,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4720,Z599,Z599⟩,⟨Z1479,Z6173,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3331⟩,⟨⟨Z935,(R (R (R Z5346 u32 32) u90 90) u96 96),Z935,Z935⟩,⟨Z1815,Z6358,Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z7277 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3620⟩,⟨⟨Z1116,(R (R Z5595 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2046,(R Z6614 u110 110),Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z7471,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5628 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u121 Z2121 121),(R Z6730 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z7585,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z277 u66 66),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1370,Z5953,Z1370,Z1370⟩,⟨(R Z2342 u110 110),Z6929,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3178,(R Z7767 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5124 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1565 15),(R Z6232 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2665,Z7193,Z2665,Z2665⟩,Z3430⟩,⟨⟨(R u4 Z978 4),Z5423,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6426,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z7339 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4143,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,(R (R Z5650 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2204,Z6790,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7663 u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4467 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1390,Z5998,Z1390,Z1390⟩,⟨(R u15 Z2420 15),Z6968,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3235 u64 64),(R Z7837 u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6274,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u116 Z2713 116),Z7235,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3527⟩,⟨⟨(R u53 Z1032 53),Z5498,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z6490 u64 64),Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7385,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4244,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1229 u96 96),(R Z5727 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2233,Z6836,Z2233,Z2233⟩,⟨(R u121 Z3036 121),Z7700,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,Z4612,Z493,Z493⟩,⟨(R (R Z1444 u76 76) u90 90),Z6061,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2500 112),Z7001,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3291⟩,⟨⟨Z864,Z5282,Z864,Z864⟩,⟨(R u106 Z1755 106),Z6330,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),Z7254,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3575⟩,⟨⟨Z1087,Z5555,Z1087,Z1087⟩,⟨Z1984,Z6541,Z1984,Z1984⟩,⟨(R u116 Z2892 116),(R Z7440 u110 110),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4340,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1290,Z5813,Z1290,Z1290⟩,⟨(R u106 Z2271 106),Z6906,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u116 Z3089 116),(R (R Z7729 u64 64) u110 110),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5060 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,Z6185,Z1496,Z1496⟩,⟨(R Z2582 u52 52),(R (R Z7033 u64 64) u110 110),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3351⟩,⟨⟨Z942,(R (R (R Z5350 u32 32) u90 90) u96 96),Z942,Z942⟩,⟨(R u4 Z1822 4),Z6369,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z7282 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3637⟩,⟨⟨Z1123,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1123,Z1123⟩,⟨(R Z2056 u48 48),Z6634,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7478 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,(R (R Z5638 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6756,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩,⟨⟨Z304,(R (R Z4437 u32 32) u96 96),Z304,Z304⟩,⟨Z1375,Z5969,Z1375,Z1375⟩,⟨Z2347,Z6936,Z2347,Z2347⟩,⟨(R Z3182 u64 64),Z7805,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z5129,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),Z6241,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u116 Z2696 116),(R Z7198 u110 110),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3469⟩,⟨⟨(R u68 Z999 68),(R (R Z5434 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6448 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z7349 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4160,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1195,(R Z5660 u103 103),Z1195,Z1195⟩,⟨Z2214,Z6798,Z2214,Z2214⟩,⟨(R u57 Z3002 57),(R Z7674 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4496,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z6009,Z1394,Z1394⟩,⟨(R u112 Z2433 112),(R Z6978 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3244,(R (R Z7850 u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5235 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u65 Z1692 65),Z6298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2717 116),Z7240,(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3538⟩,⟨⟨(R u117 Z1058 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z6494,Z1948,Z1948⟩,⟨(R u117 Z2836 117),(R Z7396 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3745⟩⟩,⟨⟨⟨Z175,(R (R (R Z4263 u32 32) u90 90) u96 96),Z175,Z175⟩,⟨(R Z1233 u96 96),(R Z5742 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2237,(R Z6847 u64 64),Z2237,Z2237⟩,⟨(R u121 Z3040 121),Z7706,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z4644,(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1452,Z6070,Z1452,Z1452⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7006,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,(R u112 Z3298 112)⟩,⟨⟨Z888,(R Z5326 u90 90),Z888,Z888⟩,⟨Z1779,(R Z6345 u64 64),Z1779,Z1779⟩,⟨(R u117 Z2739 117),Z7260,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3586⟩,⟨⟨Z1095,Z5564,Z1095,Z1095⟩,⟨Z2001,Z6557,Z2001,Z2001⟩,⟨Z2900,Z7450,Z2900,Z2900⟩,Z3803⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4364,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1310,Z5835,Z1310,Z1310⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨(R u116 Z3098 116),(R Z7740 u64 64),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z5101,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1500,Z6193,Z1500,Z1500⟩,⟨(R u116 Z2600 116),Z7177,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3357⟩,⟨⟨Z954,(R Z5361 u90 90),Z954,Z954⟩,⟨(R u4 Z1833 4),Z6381,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z7295,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3644⟩,⟨⟨Z1127,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1127,Z1127⟩,⟨(R u112 Z2071 112),(R Z6652 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2929 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,(R (R Z5642 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6763 u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z2951 57),Z7634,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4448 u32 32) u96 96),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1379,Z5977,Z1379,Z1379⟩,⟨Z2412,Z6941,Z2412,Z2412⟩,⟨Z3206,(R Z7819 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z714 15),(R Z5144 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1573 15),Z6254,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u116 Z2701 116),Z7206,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3488⟩,⟨⟨(R u68 Z1008 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6461,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z7358 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4201 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),Z5685,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2219,Z6821,Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R Z7686 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4532 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,Z6033,Z1404,Z1404⟩,⟨(R u112 Z2486 112),Z6985,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3255⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5241 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1724,Z6306,Z1724,Z1724⟩,⟨(R u53 Z2723 53),(R Z7244 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3547⟩,⟨⟨(R u117 Z1065 117),(R (R Z5517 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z6514,Z1963,Z1963⟩,⟨(R Z2857 u103 103),Z7425,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4300 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1242 57),(R Z5749 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6871,Z2242,Z2242⟩,⟨(R (R Z3073 u52 52) u64 64),Z7713,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4696,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z6089,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7019,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R u112 Z3307 112)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1799,Z6350,Z1799,Z1799⟩,⟨(R u117 Z2743 117),Z7266,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3594⟩,⟨⟨Z1104,(R (R Z5590 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2033,Z6581,Z2033,Z2033⟩,⟨(R u116 Z2904 116),Z7458,(R u116 Z2904 116),(R u116 Z2904 116)⟩,Z3809⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4372 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1347,Z5878,Z1347,Z1347⟩,⟨Z2313,(R Z6916 u64 64),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7751,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5114,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1518,Z6205,Z1518,Z1518⟩,⟨Z2613,Z7181,Z2613,Z2613⟩,Z3375⟩,⟨⟨Z964,(R (R Z5372 u90 90) u103 103),Z964,Z964⟩,⟨(R u68 Z1853 68),Z6401,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7299,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3671⟩,⟨⟨Z1134,(R (R Z5619 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2079 u103 103),Z6662,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2933 121),(R Z7511 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1153,(R (R Z5624 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6690 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7556 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4421 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1367,Z5914,Z1367,Z1367⟩,⟨Z2321,Z6924,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7760,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5121 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6221,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u116 Z2646 116),Z7190,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3384⟩,⟨⟨Z970,(R Z5408 u90 90),Z970,Z970⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6414,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2781 117),Z7332,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4137 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1178,(R (R Z5647 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2194,Z6782,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7657,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4463 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1387,Z5990,Z1387,Z1387⟩,⟨(R u15 Z2417 15),(R Z6958 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3232 u64 64),(R Z7831 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z5179,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6269,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u116 Z2707 116),Z7229,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3500⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z5478,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1935,Z6474,Z1935,Z1935⟩,⟨(R u53 Z2818 53),(R Z7369 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4220,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1218,(R Z5721 u103 103),Z1218,Z1218⟩,⟨Z2224,Z6831,Z2224,Z2224⟩,⟨(R u121 Z3027 121),(R Z7696 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4592,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1429,Z6053,Z1429,Z1429⟩,⟨(R u112 Z2497 112),(R Z6997 u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3260⟩,⟨⟨(R u65 Z849 65),(R (R Z5246 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),Z6322,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),Z7251,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3568⟩,⟨⟨Z1079,(R Z5534 u103 103),Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z6533,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7437,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4324,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z5795,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u48 48),Z6902,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z7722 u64 64),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4724,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1485,Z6174,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7028,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3337⟩,⟨⟨Z938,(R (R (R Z5347 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R Z1816 u103 103),Z6361,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2749 117),Z7278,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3632⟩,⟨⟨Z1117,(R (R Z5596 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2052 u48 48),Z6618,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7473 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R (R Z5629 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u121 Z2126 121),Z6752,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z7587 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,(R (R Z4433 u32 32) u96 96),Z281,Z281⟩,⟨Z1372,Z5961,Z1372,Z1372⟩,⟨(R Z2344 u110 110),(R Z6931 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3179 u64 64),(R Z7781 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5125 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1566,Z6233,Z1566,Z1566⟩,⟨(R u116 Z2693 116),Z7194,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3462⟩,⟨⟨(R u4 Z982 4),Z5428,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6429,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7342 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4144,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R (R Z5651 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,⟨Z2999,Z7664,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4468 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1391,Z6001,Z1391,Z1391⟩,⟨(R u15 Z2421 15),(R Z6970 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3237,(R (R Z7839 u64 64) u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z723 15),(R Z5202 u90 90),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1659,Z6293,Z1659,Z1659⟩,⟨(R u116 Z2714 116),(R Z7237 u64 64),(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3530⟩,⟨⟨(R u53 Z1038 53),Z5506,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z6491 u64 64),Z1942,Z1942⟩,⟨(R u53 Z2822 53),(R Z7387 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4248,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1230 u96 96),(R Z5728 u103 103),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2234,(R Z6838 u64 64),Z2234,Z2234⟩,⟨(R u121 Z3037 121),(R Z7701 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4616,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6062,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7002,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z879,Z5283,Z879,Z879⟩,⟨(R Z1761 u66 66),(R Z6334 u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2736 53),(R Z7256 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3577⟩,⟨⟨Z1088,Z5556,Z1088,Z1088⟩,⟨Z1986,Z6545,Z1986,Z1986⟩,⟨Z2895,Z7441,Z2895,Z2895⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4348,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1293,Z5816,Z1293,Z1293⟩,⟨(R u112 Z2274 112),Z6907,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3095 116),(R Z7731 u64 64),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1497,Z6186,Z1497,Z1497⟩,⟨Z2585,(R Z7035 u64 64),Z2585,Z2585⟩,Z3352⟩,⟨⟨Z943,(R (R (R Z5351 u32 32) u90 90) u96 96),Z943,Z943⟩,⟨(R u4 Z1825 4),Z6370,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z7287 u110 110),Z2753,Z2753⟩,Z3639⟩,⟨⟨Z1124,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1124,Z1124⟩,⟨(R u112 Z2067 112),Z6641,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2926 57),(R Z7479 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R (R Z5639 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u106 Z2176 106),Z6758,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2947 57),(R Z7604 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4439 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1376,Z5970,Z1376,Z1376⟩,⟨Z2356,Z6937,Z2356,Z2356⟩,⟨Z3183,(R Z7807 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z711 15),Z5130,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1570 15),Z6245,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u116 Z2697 116),Z7199,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3470⟩,⟨⟨(R u68 Z1002 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6449,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z7350,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4176,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1198,(R Z5662 u103 103),Z1198,Z1198⟩,⟨Z2215,(R Z6805 u64 64),Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R Z7677 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4512,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1396,Z6010,Z1396,Z1396⟩,⟨Z2439,Z6979,Z2439,Z2439⟩,Z3245⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1698 65),Z6301,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2718 116),Z7241,(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3540⟩,⟨⟨(R u117 Z1059 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1951,Z6497,Z1951,Z1951⟩,⟨(R u117 Z2843 117),Z7399,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1234 u96 96),(R Z5743 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2238,Z6853,Z2238,Z2238⟩,⟨(R u121 Z3041 121),(R Z7708 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4680,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1469,Z6078,Z1469,Z1469⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7008 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3301⟩,⟨⟨Z897,(R (R (R Z5327 u32 32) u90 90) u96 96),Z897,Z897⟩,⟨Z1782,(R Z6346 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z7261 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3589⟩,⟨⟨Z1098,Z5583,Z1098,Z1098⟩,⟨Z2003,Z6558,Z2003,Z2003⟩,⟨Z2901,(R Z7452 u64 64),Z2901,Z2901⟩,Z3805⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1311 u10 10),Z5837,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2299,Z6911,Z2299,Z2299⟩,⟨Z3101,Z7745,Z3101,Z3101⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5102 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1505,Z6194,Z1505,Z1505⟩,⟨(R u116 Z2601 116),Z7178,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3359⟩,⟨⟨Z956,(R (R Z5365 u90 90) u103 103),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6382,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z7296,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3645⟩,⟨⟨Z1128,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1128,Z1128⟩,⟨Z2072,Z6654,Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R Z7487 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1174,(R (R Z5643 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R u106 Z2183 106) u110 110),Z6767,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2953 57),Z7640,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,(R (R Z4452 u32 32) u96 96),Z334,Z334⟩,⟨Z1381,Z5981,Z1381,Z1381⟩,⟨Z2413,(R Z6942 u110 110),Z2413,Z2413⟩,⟨(R Z3207 u110 110),Z7820,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5146 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1590,Z6257,Z1590,Z1590⟩,⟨(R u116 Z2703 116),Z7212,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3489⟩,⟨⟨(R u68 Z1010 68),(R (R Z5440 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),Z6465,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7361 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4203 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1209,Z5686,Z1209,Z1209⟩,⟨Z2220,Z6823,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z7690,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4536 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1409,Z6037,Z1409,Z1409⟩,⟨(R u112 Z2487 112),Z6986,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3256⟩,⟨⟨(R u1 Z814 1),(R (R Z5242 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),Z6309,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2724 53),Z7245,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3548⟩,⟨⟨(R u117 Z1067 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),(R Z6518 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2859,Z7428,Z2859,Z2859⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4308 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),(R Z5750 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R Z6873 u64 64),Z2250,Z2250⟩,⟨(R (R Z3074 u52 52) u64 64),Z7715,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4700,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z6098 u64 64),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R Z3312 u96 96)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1805,Z6353,Z1805,Z1805⟩,⟨(R u117 Z2744 117),(R Z7268 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3595⟩,⟨⟨Z1107,(R (R Z5592 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2034,(R Z6600 u64 64),Z2034,Z2034⟩,⟨Z2909,(R Z7460 u64 64),Z2909,Z2909⟩,Z3823⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z4380 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1349,Z5886,Z1349,Z1349⟩,⟨Z2316,Z6917,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7753 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5115 u32 32) u96 96),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u78 Z1534 78),Z6206,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2634 u52 52),Z7182,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3376⟩,⟨⟨Z966,(R Z5386 u90 90),Z966,Z966⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6402,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2761 53),Z7301,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3675⟩,⟨⟨Z1135,(R (R Z5620 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2083,(R Z6672 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z7513,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29388 ok29388)
